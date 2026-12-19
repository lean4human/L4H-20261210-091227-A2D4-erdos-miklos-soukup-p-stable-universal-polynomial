import Target

private def a2d4Rank (r m : ℕ) (v : Fin (2 * r * m)) : ℕ :=
  let b := v.val / m
  if b < r then 2 * b else 2 * (2 * r - 1 - b) + 1

private lemma a2d4Rank_lt (r m : ℕ) (_hr : 0 < r) (hm : 0 < m) (v : Fin (2 * r * m)) :
    a2d4Rank r m v < 2 * r := by
  have hdiv : v.val / m < 2 * r := (Nat.div_lt_iff_lt_mul hm).mpr v.isLt
  unfold a2d4Rank
  dsimp only
  split_ifs with h <;> omega

private def a2d4Vtx (r m : ℕ) (_hr : 0 < r) (_hm : 0 < m) (rk : Fin (2 * r)) (j : Fin m) :
    Fin (2 * r * m) :=
  let b : ℕ := if rk.val % 2 = 0 then rk.val / 2 else 2 * r - 1 - rk.val / 2
  ⟨b * m + j.val, by
    have hb : b < 2 * r := by
      dsimp only [b]
      split_ifs <;> omega
    have h1 : (b + 1) * m ≤ 2 * r * m := Nat.mul_le_mul_right m hb
    have h2 : b * m + j.val < (b + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt (b * m)
    exact lt_of_lt_of_le h2 h1⟩

private lemma a2d4Rank_vtx (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (rk : Fin (2 * r)) (j : Fin m) :
    a2d4Rank r m (a2d4Vtx r m hr hm rk j) = rk.val := by
  have hdiv : ∀ b : ℕ, (b * m + j.val) / m = b := by
    intro b
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  unfold a2d4Rank a2d4Vtx
  dsimp only
  rw [hdiv]
  split_ifs with h1 h2 h3 <;> omega

private lemma a2d4Vtx_inj_j (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (rk : Fin (2 * r))
    (j₁ j₂ : Fin m) (h : a2d4Vtx r m hr hm rk j₁ = a2d4Vtx r m hr hm rk j₂) : j₁ = j₂ := by
  have hval : (a2d4Vtx r m hr hm rk j₁).val = (a2d4Vtx r m hr hm rk j₂).val :=
    congrArg Fin.val h
  unfold a2d4Vtx at hval
  dsimp only at hval
  exact Fin.ext (Nat.add_left_cancel hval)

private def a2d4BaseGraph (r m : ℕ) : SimpleGraph (Fin (2 * r * m)) where
  Adj u v := u ≠ v ∧ Even (min (a2d4Rank r m u) (a2d4Rank r m v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable def a2d4BaseDeg (r m : ℕ) (v : Fin (2 * r * m)) : ℤ :=
  (Nat.card {w : Fin (2 * r * m) // (a2d4BaseGraph r m).Adj v w} : ℤ)

private lemma a2d4_card_adj_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    Nat.card {w : Fin n // G.Adj v w} = (Finset.univ.filter (fun w => G.Adj v w)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma a2d4_base_deg_formula (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (v : Fin (2 * r * m)) :
    Nat.card {w : Fin (2 * r * m) // (a2d4BaseGraph r m).Adj v w} =
      if v.val / m < r then (2 * r - v.val / m) * m - 1 else (2 * r - v.val / m) * m := by
  classical
  rw [a2d4_card_adj_eq_filter]
  have hbij : ∀ rk : Fin (2 * r),
      (Finset.univ.filter (fun w : Fin (2 * r * m) => a2d4Rank r m w = rk.val)).card = m := by
    intro rk
    have hcard :
        (Finset.univ.filter (fun w : Fin (2 * r * m) => a2d4Rank r m w = rk.val)) =
          Finset.univ.image (fun j : Fin m => a2d4Vtx r m hr hm rk j) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        refine ⟨⟨w.val % m, Nat.mod_lt _ hm⟩, ?_⟩
        apply Fin.ext
        have hdiv : w.val / m < 2 * r := (Nat.div_lt_iff_lt_mul hm).mpr w.isLt
        have hdm : (w.val / m) * m + w.val % m = w.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod w.val m
        unfold a2d4Rank at hw
        dsimp only at hw
        unfold a2d4Vtx
        dsimp only
        have hb_eq : (if rk.val % 2 = 0 then rk.val / 2 else 2 * r - 1 - rk.val / 2) = w.val / m := by
          split_ifs at hw ⊢ <;> omega
        rw [hb_eq, hdm]
      · rintro ⟨j, rfl⟩
        exact a2d4Rank_vtx r m hr hm rk j
    rw [hcard, Finset.card_image_of_injective _ (fun j₁ j₂ h => a2d4Vtx_inj_j r m hr hm rk j₁ j₂ h),
      Finset.card_fin]
  have hpart : ∀ P : ℕ → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun w : Fin (2 * r * m) => P (a2d4Rank r m w))).card =
        ((Finset.univ : Finset (Fin (2 * r))).filter (fun rk => P rk.val)).card * m := by
    intro P _
    have hEq :
        (Finset.univ.filter (fun w : Fin (2 * r * m) => P (a2d4Rank r m w))) =
          ((Finset.univ : Finset (Fin (2 * r))).filter (fun rk => P rk.val)).biUnion
            (fun rk => Finset.univ.filter (fun w : Fin (2 * r * m) => a2d4Rank r m w = rk.val)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hw
        exact ⟨⟨a2d4Rank r m w, a2d4Rank_lt r m hr hm w⟩, hw, rfl⟩
      · rintro ⟨rk, hrk, hEq⟩
        rwa [hEq]
    rw [hEq, Finset.card_biUnion]
    · simp only [hbij, Finset.sum_const, smul_eq_mul]
    · intro rk₁ _ rk₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hne (Fin.ext (hw₁.symm.trans hw₂))
  have hdiv : v.val / m < 2 * r := (Nat.div_lt_iff_lt_mul hm).mpr v.isLt
  set b := v.val / m
  by_cases hb : b < r
  · rw [if_pos hb]
    have hrv : a2d4Rank r m v = 2 * b := by
      unfold a2d4Rank; dsimp only; simp [b, hb]
    have hfilt :
        (Finset.univ.filter (fun w : Fin (2 * r * m) => (a2d4BaseGraph r m).Adj v w)) =
          (Finset.univ.filter (fun w : Fin (2 * r * m) =>
            Even (min (a2d4Rank r m v) (a2d4Rank r m w)))).erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; dsimp only [a2d4BaseGraph]
      exact ⟨fun ⟨hne, hev⟩ => ⟨hne.symm, hev⟩, fun ⟨hne, hev⟩ => ⟨hne.symm, hev⟩⟩
    have hvmem : v ∈ Finset.univ.filter (fun w : Fin (2 * r * m) =>
        Even (min (a2d4Rank r m v) (a2d4Rank r m w))) := by
      simp [hrv]
    rw [hfilt, Finset.card_erase_of_mem hvmem,
      hpart (fun x => Even (min (a2d4Rank r m v) x))]
    have hcnt :
        ((Finset.univ : Finset (Fin (2 * r))).filter
          (fun rk => Even (min (a2d4Rank r m v) rk.val))).card = 2 * r - b := by
      have hcompl :
          ((Finset.univ : Finset (Fin (2 * r))).filter
            (fun rk => ¬ Even (min (a2d4Rank r m v) rk.val))).card = b := by
        have hEq :
            (Finset.univ : Finset (Fin (2 * r))).filter
              (fun rk => ¬ Even (min (a2d4Rank r m v) rk.val)) =
            (Finset.univ : Finset (Fin b)).image (fun t => ⟨2 * t.val + 1, by have := t.isLt; omega⟩) := by
          ext rk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rw [hrv]
          constructor
          · intro hnot
            have hlt : rk.val < 2 * b := by
              by_contra hge
              push_neg at hge
              rw [Nat.min_eq_left hge] at hnot
              exact hnot ⟨b, by omega⟩
            rw [Nat.min_eq_right (le_of_lt hlt)] at hnot
            have hodd : rk.val % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one rk.val with h0 | h1
              · exfalso; exact hnot ⟨rk.val / 2, by omega⟩
              · exact h1
            exact ⟨⟨rk.val / 2, by omega⟩, by apply Fin.ext; dsimp; omega⟩
          · rintro ⟨t, rfl⟩
            have ht := t.isLt
            dsimp only
            have hlt : 2 * t.val + 1 ≤ 2 * b := by omega
            rw [Nat.min_eq_right hlt]
            intro ⟨c, hc⟩; omega
        rw [hEq, Finset.card_image_of_injective]
        · exact Finset.card_fin b
        · intro t₁ t₂ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * r))))
        (p := fun rk : Fin (2 * r) => Even (min (a2d4Rank r m v) rk.val))
      rw [Finset.card_fin, hcompl] at hsum
      omega
    rw [hcnt]
  · rw [if_neg hb]
    have hrv : a2d4Rank r m v = 2 * (2 * r - 1 - b) + 1 := by
      unfold a2d4Rank; dsimp only; simp [b, hb]
    have hfilt :
        (Finset.univ.filter (fun w : Fin (2 * r * m) => (a2d4BaseGraph r m).Adj v w)) =
          Finset.univ.filter (fun w : Fin (2 * r * m) =>
            Even (min (a2d4Rank r m v) (a2d4Rank r m w))) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [a2d4BaseGraph]
      constructor
      · exact fun h => h.2
      · intro hev
        refine ⟨?_, hev⟩
        rintro rfl
        rw [min_self, hrv] at hev
        rcases hev with ⟨c, hc⟩; omega
    rw [hfilt, hpart (fun x => Even (min (a2d4Rank r m v) x))]
    have hcnt :
        ((Finset.univ : Finset (Fin (2 * r))).filter
          (fun rk => Even (min (a2d4Rank r m v) rk.val))).card = 2 * r - b := by
      have hEq :
          (Finset.univ : Finset (Fin (2 * r))).filter
            (fun rk => Even (min (a2d4Rank r m v) rk.val)) =
          (Finset.univ : Finset (Fin (2 * r - b))).image (fun t => ⟨2 * t.val, by have := t.isLt; omega⟩) := by
        ext rk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rw [hrv]
        constructor
        · intro hev
          have hlt : rk.val < 2 * (2 * r - 1 - b) + 1 := by
            by_contra hge
            push_neg at hge
            rw [Nat.min_eq_left hge] at hev
            rcases hev with ⟨c, hc⟩; omega
          rw [Nat.min_eq_right (le_of_lt hlt)] at hev
          rcases hev with ⟨c, hc⟩
          exact ⟨⟨c, by omega⟩, by apply Fin.ext; dsimp; omega⟩
        · rintro ⟨t, rfl⟩
          have ht := t.isLt
          dsimp only
          have hle : 2 * t.val ≤ 2 * (2 * r - 1 - b) + 1 := by omega
          rw [Nat.min_eq_right hle]
          exact ⟨t.val, by omega⟩
      rw [hEq, Finset.card_image_of_injective]
      · exact Finset.card_fin (2 * r - b)
      · intro t₁ t₂ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    rw [hcnt]

private noncomputable def a2d4BaseSeq (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    PStableDegreeSequence :=
  ⟨⟨2 * r * m, a2d4BaseDeg r m⟩, by
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · intro u v huv
      dsimp only [a2d4BaseDeg]
      rw [a2d4_base_deg_formula r m hr hm u, a2d4_base_deg_formula r m hr hm v]
      have hdiv : u.val / m ≤ v.val / m := Nat.div_le_div_right huv
      have hu : u.val / m < 2 * r := (Nat.div_lt_iff_lt_mul hm).mpr u.isLt
      have hv : v.val / m < 2 * r := (Nat.div_lt_iff_lt_mul hm).mpr v.isLt
      by_cases h1 : u.val / m < r <;> by_cases h2 : v.val / m < r <;> simp only [h1, h2, ↓reduceIte]
      · have hle : (2 * r - v.val / m) * m ≤ (2 * r - u.val / m) * m :=
          Nat.mul_le_mul_right m (by omega)
        exact_mod_cast Nat.sub_le_sub_right hle 1
      · have hle : (2 * r - v.val / m) * m ≤ (2 * r - u.val / m) * m - 1 := by
          have hlt : 2 * r - v.val / m + 1 ≤ 2 * r - u.val / m := by omega
          have hmul : (2 * r - v.val / m + 1) * m ≤ (2 * r - u.val / m) * m :=
            Nat.mul_le_mul_right m hlt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        exact_mod_cast hle
      · omega
      · have hle : (2 * r - v.val / m) * m ≤ (2 * r - u.val / m) * m :=
          Nat.mul_le_mul_right m (by omega)
        exact_mod_cast hle
    · intro v
      dsimp only [a2d4BaseDeg]
      constructor
      · exact Nat.cast_nonneg _
      · rw [a2d4_base_deg_formula r m hr hm v]
        have hv : v.val / m < 2 * r := (Nat.div_lt_iff_lt_mul hm).mpr v.isLt
        split_ifs with h
        · have hle : (2 * r - v.val / m) * m ≤ 2 * r * m :=
            Nat.mul_le_mul_right m (Nat.sub_le _ _)
          have hpos : 0 < (2 * r - v.val / m) * m := Nat.mul_pos (Nat.sub_pos_of_lt hv) hm
          have hlt : (2 * r - v.val / m) * m - 1 < 2 * r * m := lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) hle
          exact_mod_cast hlt
        · have hlt : 2 * r - v.val / m < 2 * r := Nat.sub_lt (by omega) (by omega)
          have hmul : (2 * r - v.val / m) * m < 2 * r * m := Nat.mul_lt_mul_of_pos_right hlt hm
          exact_mod_cast hmul
    · classical
      have hsum : (∑ v : Fin (2 * r * m),
          Nat.card {w : Fin (2 * r * m) // (a2d4BaseGraph r m).Adj v w}) =
          2 * (a2d4BaseGraph r m).edgeFinset.card := by
        have hdeg : ∀ v : Fin (2 * r * m),
            Nat.card {w : Fin (2 * r * m) // (a2d4BaseGraph r m).Adj v w} =
              (a2d4BaseGraph r m).degree v := by
          intro v
          rw [a2d4_card_adj_eq_filter]
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
        simp_rw [hdeg]
        exact (a2d4BaseGraph r m).sum_degrees_eq_twice_card_edges
      refine ⟨((a2d4BaseGraph r m).edgeFinset.card : ℤ), ?_⟩
      dsimp only [a2d4BaseDeg]
      rw [← Nat.cast_sum, hsum]
      push_cast
      ring⟩

private lemma a2d4_base_isGraphic (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    pStableIsGraphic (a2d4BaseSeq r m hr hm) :=
  ⟨⟨a2d4BaseGraph r m, fun _ => rfl⟩⟩

private def a2d4DegIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (v : Fin n) : ℕ :=
  (A.filter (fun w => G.Adj v w)).card

private def a2d4Suffix (r m : ℕ) (k : ℕ) : Finset (Fin (2 * r * m)) :=
  Finset.univ.filter (fun v => k ≤ a2d4Rank r m v)

private def a2d4Layer (r m : ℕ) (k : ℕ) : Finset (Fin (2 * r * m)) :=
  Finset.univ.filter (fun v => a2d4Rank r m v = k)

private def a2d4Disc (r m : ℕ) (H : SimpleGraph (Fin (2 * r * m))) [DecidableRel H.Adj]
    [DecidableRel (a2d4BaseGraph r m).Adj] (k : ℕ) : ℕ :=
  ∑ v ∈ a2d4Suffix r m k,
    Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) v : ℤ) -
      (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) v : ℤ))

private def a2d4DiffIn (r m : ℕ) (H : SimpleGraph (Fin (2 * r * m))) [DecidableRel H.Adj]
    [DecidableRel (a2d4BaseGraph r m).Adj] (k : ℕ) : Finset (Fin (2 * r * m) × Fin (2 * r * m)) :=
  (a2d4Suffix r m k ×ˢ a2d4Suffix r m k).filter
    (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)

private lemma a2d4_layer_diff_eq (r m : ℕ) (H : SimpleGraph (Fin (2 * r * m))) [DecidableRel H.Adj]
    [DecidableRel (a2d4BaseGraph r m).Adj] (k : ℕ) (v : Fin (2 * r * m))
    (hv : a2d4Rank r m v = k) :
    ((a2d4Suffix r m k).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card =
      Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) v : ℤ) -
        (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) v : ℤ)) := by
  by_cases hev : Even k
  · have hBase : ∀ w ∈ a2d4Suffix r m k, (a2d4BaseGraph r m).Adj v w ↔ v ≠ w := by
      intro w hw
      simp only [a2d4Suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [a2d4BaseGraph, hv, Nat.min_eq_left hw, hev, and_true]
    have hSub : (a2d4Suffix r m k).filter (fun w => H.Adj v w) ⊆
        (a2d4Suffix r m k).filter (fun w => (a2d4BaseGraph r m).Adj v w) := by
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, (hBase w hw.1).mpr (H.ne_of_adj hw.2)⟩
    have hDiff : (a2d4Suffix r m k).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w) =
        ((a2d4Suffix r m k).filter (fun w => (a2d4BaseGraph r m).Adj v w)) \
          ((a2d4Suffix r m k).filter (fun w => H.Adj v w)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro ⟨hw, hne⟩
        have hvw : v ≠ w := by
          rintro rfl
          exact hne (propext ⟨fun h => False.elim (H.ne_of_adj h rfl),
            fun h => False.elim ((a2d4BaseGraph r m).ne_of_adj h rfl)⟩)
        have hbg : (a2d4BaseGraph r m).Adj v w := (hBase w hw).mpr hvw
        refine ⟨⟨hw, hbg⟩, fun h => hne (propext ⟨fun _ => hbg, fun _ => h.2⟩)⟩
      · intro ⟨⟨hw, hbg⟩, hnot⟩
        refine ⟨hw, fun heq => hnot ⟨hw, heq.symm ▸ hbg⟩⟩
    rw [hDiff, Finset.card_sdiff_of_subset hSub]
    have hle : a2d4DegIn H (a2d4Suffix r m k) v ≤
        a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) v :=
      Finset.card_le_card hSub
    unfold a2d4DegIn at hle ⊢
    omega
  · have hBase : ∀ w ∈ a2d4Suffix r m k, ¬ (a2d4BaseGraph r m).Adj v w := by
      intro w hw ⟨_, hmin⟩
      simp only [a2d4Suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hv, Nat.min_eq_left hw] at hmin
      exact hev hmin
    have hDeg0 : a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) v = 0 := by
      unfold a2d4DegIn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hBase
    have hDiff : (a2d4Suffix r m k).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w) =
        (a2d4Suffix r m k).filter (fun w => H.Adj v w) := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hw, hne⟩
        refine ⟨hw, ?_⟩
        by_contra hnot
        exact hne (propext ⟨fun h => False.elim (hnot h), fun h => False.elim (hBase w hw h)⟩)
      · intro ⟨hw, hadj⟩
        exact ⟨hw, fun heq => hBase w hw (heq ▸ hadj)⟩
    rw [hDiff, hDeg0]
    unfold a2d4DegIn
    omega

private lemma a2d4_peel_step (r m : ℕ) (H : SimpleGraph (Fin (2 * r * m))) [DecidableRel H.Adj]
    [DecidableRel (a2d4BaseGraph r m).Adj] (k : ℕ) :
    a2d4Disc r m H (k + 1) ≤ 2 * a2d4Disc r m H k ∧
      (a2d4DiffIn r m H k).card ≤ (a2d4DiffIn r m H (k + 1)).card + 2 * a2d4Disc r m H k := by
  have hSplit : a2d4Suffix r m k = a2d4Layer r m k ∪ a2d4Suffix r m (k + 1) := by
    ext v
    simp only [a2d4Suffix, a2d4Layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hDisj : Disjoint (a2d4Layer r m k) (a2d4Suffix r m (k + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [a2d4Layer, a2d4Suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    omega
  have hLayerSum :
      (∑ v ∈ a2d4Layer r m k,
        ((a2d4Suffix r m k).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card) ≤
        a2d4Disc r m H k := by
    have hEq :
        (∑ v ∈ a2d4Layer r m k,
          ((a2d4Suffix r m k).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card) =
        ∑ v ∈ a2d4Layer r m k,
          Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) v : ℤ) -
            (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) v : ℤ)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [a2d4Layer, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact a2d4_layer_diff_eq r m H k v hv
    rw [hEq]
    unfold a2d4Disc
    have hsub : a2d4Layer r m k ⊆ a2d4Suffix r m k := by
      rw [hSplit]; exact Finset.subset_union_left
    exact Finset.sum_le_sum_of_subset hsub
  constructor
  · have hstep : ∀ w ∈ a2d4Suffix r m (k + 1),
        Int.natAbs ((a2d4DegIn H (a2d4Suffix r m (k + 1)) w : ℤ) -
          (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m (k + 1)) w : ℤ)) ≤
        Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) w : ℤ) -
          (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) w : ℤ)) +
        ((a2d4Layer r m k).filter (fun v => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card := by
      intro w _
      have hdegH : a2d4DegIn H (a2d4Suffix r m k) w =
          a2d4DegIn H (a2d4Layer r m k) w + a2d4DegIn H (a2d4Suffix r m (k + 1)) w := by
        unfold a2d4DegIn
        rw [hSplit, Finset.filter_union, Finset.card_union_of_disjoint]
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hDisj
      have hdegB : a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) w =
          a2d4DegIn (a2d4BaseGraph r m) (a2d4Layer r m k) w +
            a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m (k + 1)) w := by
        unfold a2d4DegIn
        rw [hSplit, Finset.filter_union, Finset.card_union_of_disjoint]
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hDisj
      have hdiff_le :
          Int.natAbs ((a2d4DegIn H (a2d4Layer r m k) w : ℤ) -
            (a2d4DegIn (a2d4BaseGraph r m) (a2d4Layer r m k) w : ℤ)) ≤
          ((a2d4Layer r m k).filter (fun v => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card := by
        have hsum_eq : ∀ G : SimpleGraph (Fin (2 * r * m)), [DecidableRel G.Adj] →
            (a2d4DegIn G (a2d4Layer r m k) w : ℤ) =
              ∑ v ∈ a2d4Layer r m k, if G.Adj v w then (1 : ℤ) else 0 := by
          intro G _
          unfold a2d4DegIn
          have hsym : (a2d4Layer r m k).filter (fun v => G.Adj w v) =
              (a2d4Layer r m k).filter (fun v => G.Adj v w) := by
            ext v; simp [G.adj_comm]
          rw [hsym, Finset.sum_boole]
        rw [hsum_eq H, hsum_eq (a2d4BaseGraph r m), ← Finset.sum_sub_distrib]
        have habs_int :
            ((Int.natAbs (∑ v ∈ a2d4Layer r m k,
                ((if H.Adj v w then (1 : ℤ) else 0) -
                  (if (a2d4BaseGraph r m).Adj v w then (1 : ℤ) else 0))) : ℕ) : ℤ) ≤
            ((∑ v ∈ a2d4Layer r m k,
                Int.natAbs ((if H.Adj v w then (1 : ℤ) else 0) -
                  (if (a2d4BaseGraph r m).Adj v w then (1 : ℤ) else 0)) : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs, Nat.cast_sum]
          simp_rw [Int.natCast_natAbs]
          exact Finset.abs_sum_le_sum_abs _ _
        have habs_nat :
            Int.natAbs (∑ v ∈ a2d4Layer r m k,
                ((if H.Adj v w then (1 : ℤ) else 0) -
                  (if (a2d4BaseGraph r m).Adj v w then (1 : ℤ) else 0))) ≤
            ∑ v ∈ a2d4Layer r m k,
                Int.natAbs ((if H.Adj v w then (1 : ℤ) else 0) -
                  (if (a2d4BaseGraph r m).Adj v w then (1 : ℤ) else 0)) :=
          Int.ofNat_le.mp habs_int
        refine le_trans habs_nat (le_of_eq ?_)
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : H.Adj v w <;> by_cases h2 : (a2d4BaseGraph r m).Adj v w <;> simp [h1, h2]
      have htri :
          Int.natAbs ((a2d4DegIn H (a2d4Suffix r m (k + 1)) w : ℤ) -
            (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m (k + 1)) w : ℤ)) ≤
          Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) w : ℤ) -
            (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) w : ℤ)) +
          Int.natAbs ((a2d4DegIn H (a2d4Layer r m k) w : ℤ) -
            (a2d4DegIn (a2d4BaseGraph r m) (a2d4Layer r m k) w : ℤ)) := by
        omega
      exact le_trans htri (Nat.add_le_add_left hdiff_le _)
    have hsum1 :
        a2d4Disc r m H (k + 1) ≤
          (∑ w ∈ a2d4Suffix r m (k + 1),
            Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) w : ℤ) -
              (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) w : ℤ))) +
          (∑ w ∈ a2d4Suffix r m (k + 1),
            ((a2d4Layer r m k).filter (fun v => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card) := by
      unfold a2d4Disc
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hstep
    have hpart1 :
        (∑ w ∈ a2d4Suffix r m (k + 1),
          Int.natAbs ((a2d4DegIn H (a2d4Suffix r m k) w : ℤ) -
            (a2d4DegIn (a2d4BaseGraph r m) (a2d4Suffix r m k) w : ℤ))) ≤
          a2d4Disc r m H k := by
      unfold a2d4Disc
      exact Finset.sum_le_sum_of_subset (by rw [hSplit]; exact Finset.subset_union_right)
    have hpart2 :
        (∑ w ∈ a2d4Suffix r m (k + 1),
          ((a2d4Layer r m k).filter (fun v => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card) ≤
          a2d4Disc r m H k := by
      have hswap :
          (∑ w ∈ a2d4Suffix r m (k + 1),
            ((a2d4Layer r m k).filter (fun v => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card) =
          ∑ v ∈ a2d4Layer r m k,
            ((a2d4Suffix r m (k + 1)).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      refine le_trans (Finset.sum_le_sum fun v _ => ?_) hLayerSum
      exact Finset.card_le_card (Finset.filter_subset_filter _ (by rw [hSplit]; exact Finset.subset_union_right))
    omega
  · have hSub : a2d4DiffIn r m H k ⊆
        a2d4DiffIn r m H (k + 1) ∪
          ((a2d4Layer r m k ×ˢ a2d4Suffix r m k).filter
            (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)) ∪
          ((a2d4Suffix r m k ×ˢ a2d4Layer r m k).filter
            (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)) := by
      intro p hp
      simp only [a2d4DiffIn, Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2⟩, hne⟩
      rw [hSplit, Finset.mem_union] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · left; right; exact ⟨⟨h1, by rw [hSplit]; exact Finset.mem_union_left _ h2⟩, hne⟩
      · left; right; exact ⟨⟨h1, by rw [hSplit]; exact Finset.mem_union_right _ h2⟩, hne⟩
      · right; exact ⟨⟨by rw [hSplit]; exact Finset.mem_union_right _ h1, h2⟩, hne⟩
      · left; left; exact ⟨⟨h1, h2⟩, hne⟩
    have hcard1 :
        ((a2d4Layer r m k ×ˢ a2d4Suffix r m k).filter
          (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)).card ≤
          a2d4Disc r m H k := by
      have hEq :
          ((a2d4Layer r m k ×ˢ a2d4Suffix r m k).filter
            (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)).card =
          ∑ v ∈ a2d4Layer r m k,
            ((a2d4Suffix r m k).filter (fun w => H.Adj v w ≠ (a2d4BaseGraph r m).Adj v w)).card := by
        simp_rw [Finset.card_filter, Finset.sum_product]
      rw [hEq]
      exact hLayerSum
    have hcard2 :
        ((a2d4Suffix r m k ×ˢ a2d4Layer r m k).filter
          (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)).card =
        ((a2d4Layer r m k ×ˢ a2d4Suffix r m k).filter
          (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
        rw [H.adj_comm, (a2d4BaseGraph r m).adj_comm]
        exact hp.2
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
        rw [H.adj_comm, (a2d4BaseGraph r m).adj_comm]
        exact hp.2
    have hle := Finset.card_le_card hSub
    have hu1 := Finset.card_union_le
      (a2d4DiffIn r m H (k + 1) ∪
        ((a2d4Layer r m k ×ˢ a2d4Suffix r m k).filter
          (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2)))
      ((a2d4Suffix r m k ×ˢ a2d4Layer r m k).filter
        (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2))
    have hu2 := Finset.card_union_le
      (a2d4DiffIn r m H (k + 1))
      ((a2d4Layer r m k ×ˢ a2d4Suffix r m k).filter
        (fun p => H.Adj p.1 p.2 ≠ (a2d4BaseGraph r m).Adj p.1 p.2))
    omega

private lemma a2d4_diff_bound (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (H : SimpleGraph (Fin (2 * r * m))) [DecidableRel H.Adj]
    [DecidableRel (a2d4BaseGraph r m).Adj] :
    (a2d4DiffIn r m H 0).card ≤ 2 ^ (2 * r + 1) * a2d4Disc r m H 0 := by
  have haux : ∀ d : ℕ, ∀ k : ℕ, k + d = 2 * r →
      (a2d4DiffIn r m H k).card ≤ (2 ^ (d + 1) - 2) * a2d4Disc r m H k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hempty : a2d4Suffix r m k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [a2d4Suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have := a2d4Rank_lt r m hr hm v
        omega
      have hdempty : a2d4DiffIn r m H k = ∅ := by
        unfold a2d4DiffIn; simp [hempty]
      rw [hdempty, Finset.card_empty]
      exact Nat.zero_le _
    | succ d ih =>
      intro k hk
      have hstep := a2d4_peel_step r m H k
      have hnext := ih (k + 1) (by omega)
      have h2ge : 2 ≤ 2 ^ (d + 1) := by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
        rw [pow_succ]; omega
      have hpow : 2 ^ (d + 2) - 2 = (2 ^ (d + 1) - 2) * 2 + 2 := by
        have : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := pow_succ 2 (d + 1)
        omega
      calc
        (a2d4DiffIn r m H k).card
          ≤ (a2d4DiffIn r m H (k + 1)).card + 2 * a2d4Disc r m H k := hstep.2
        _ ≤ (2 ^ (d + 1) - 2) * a2d4Disc r m H (k + 1) + 2 * a2d4Disc r m H k := by omega
        _ ≤ (2 ^ (d + 1) - 2) * (2 * a2d4Disc r m H k) + 2 * a2d4Disc r m H k := by
            have := Nat.mul_le_mul_left (2 ^ (d + 1) - 2) hstep.1
            omega
        _ = (2 ^ (d + 2) - 2) * a2d4Disc r m H k := by
            rw [hpow]; ring
  have h1 := haux (2 * r) 0 (by omega)
  exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private lemma a2d4_disc0_eq (r m : ℕ) (H : SimpleGraph (Fin (2 * r * m))) [DecidableRel H.Adj]
    [DecidableRel (a2d4BaseGraph r m).Adj] :
    a2d4Disc r m H 0 =
      ∑ v : Fin (2 * r * m),
        Int.natAbs ((Nat.card {w : Fin (2 * r * m) // H.Adj v w} : ℤ) - a2d4BaseDeg r m v) := by
  have hs0 : a2d4Suffix r m 0 = Finset.univ := by
    ext v; simp [a2d4Suffix]
  unfold a2d4Disc a2d4DegIn a2d4BaseDeg
  rw [hs0]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [a2d4_card_adj_eq_filter H v, a2d4_card_adj_eq_filter (a2d4BaseGraph r m) v]

private lemma a2d4_base_unique_deg (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    Nat.card (pStableRealizations (a2d4BaseDeg r m)) = 1 := by
  classical
  have huniq : Unique (pStableRealizations (a2d4BaseDeg r m)) :=
    { default := ⟨a2d4BaseGraph r m, fun _ => rfl⟩
      uniq := fun ⟨H, hH⟩ => by
        apply Subtype.ext
        have hd0 : a2d4Disc r m H 0 = 0 := by
          rw [a2d4_disc0_eq]
          refine Finset.sum_eq_zero fun v _ => ?_
          rw [hH v, sub_self, Int.natAbs_zero]
        have hdiff0 : (a2d4DiffIn r m H 0).card = 0 := by
          have := a2d4_diff_bound r m hr hm H
          rw [hd0, Nat.mul_zero] at this
          exact Nat.le_zero.mp this
        rw [Finset.card_eq_zero] at hdiff0
        ext u v
        have hnotmem : (u, v) ∉ a2d4DiffIn r m H 0 := by rw [hdiff0]; exact Finset.notMem_empty _
        simp only [a2d4DiffIn, a2d4Suffix, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          Nat.zero_le, true_and, not_not] at hnotmem
        exact eq_iff_iff.mp hnotmem }
  rw [Nat.card_eq_fintype_card, Fintype.card_unique]

private lemma a2d4_card_subsets_le {α : Type*} [Fintype α] [DecidableEq α] (B : ℕ) :
    Fintype.card {S : Finset α // S.card ≤ B} ≤ (Fintype.card α + 1) ^ B := by
  have hfn : ∀ S : {S : Finset α // S.card ≤ B},
      ∃ f : Fin B → Option α, ∀ x : α, x ∈ S.val ↔ ∃ i : Fin B, f i = some x := by
    intro ⟨S, hS⟩
    let l := S.toList
    have hlen : l.length ≤ B := by simpa [l] using hS
    refine ⟨fun i => if h : i.val < l.length then some (l.get ⟨i.val, h⟩) else none, ?_⟩
    intro x
    constructor
    · intro hx
      have hxl : x ∈ l := Finset.mem_toList.mpr hx
      rcases List.mem_iff_get.mp hxl with ⟨idx, rfl⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hlen⟩, ?_⟩
      simp [idx.isLt]
    · rintro ⟨i, hi⟩
      dsimp only at hi
      split_ifs at hi with h
      · have heq := Option.some.inj hi
        rw [← heq]
        exact Finset.mem_toList.mp (List.get_mem l ⟨i.val, h⟩)
  choose fn hfn using hfn
  have hinj : Function.Injective fn := by
    intro S₁ S₂ h
    apply Subtype.ext
    ext x
    rw [hfn S₁ x, hfn S₂ x, h]
  calc
    Fintype.card {S : Finset α // S.card ≤ B}
      ≤ Fintype.card (Fin B → Option α) := Fintype.card_le_of_injective fn hinj
    _ = (Fintype.card α + 1) ^ B := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

private lemma a2d4_lower_pair_upper_deg (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (i j : Fin (2 * r * m)) :
    Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j)) ≤
      ((2 * r * m) ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)) := by
  classical
  let B := 2 * 2 ^ (2 * r + 1)
  let φ : pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j) →
      {S : Finset (Fin (2 * r * m) × Fin (2 * r * m)) // S.card ≤ B} :=
    fun ⟨H, hH⟩ => ⟨a2d4DiffIn r m H 0, by
      have hd0 : a2d4Disc r m H 0 ≤ 2 := by
        rw [a2d4_disc0_eq]
        have hterm : ∀ v : Fin (2 * r * m),
            Int.natAbs ((Nat.card {w : Fin (2 * r * m) // H.Adj v w} : ℤ) - a2d4BaseDeg r m v) ≤
              (if v = i then 1 else 0) + (if v = j then 1 else 0) := by
          intro v
          have hv := hH v
          dsimp [pStableLowerPair] at hv
          rw [hv]
          by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp [h1, h2]
        calc
          ∑ v : Fin (2 * r * m),
              Int.natAbs ((Nat.card {w : Fin (2 * r * m) // H.Adj v w} : ℤ) - a2d4BaseDeg r m v)
            ≤ ∑ v : Fin (2 * r * m), ((if v = i then 1 else 0) + (if v = j then 1 else 0)) :=
              Finset.sum_le_sum fun v _ => hterm v
          _ = 2 := by
              rw [Finset.sum_add_distrib]
              simp
      have hbd := a2d4_diff_bound r m hr hm H
      dsimp only [B]
      have hmul : 2 ^ (2 * r + 1) * a2d4Disc r m H 0 ≤ 2 ^ (2 * r + 1) * 2 :=
        Nat.mul_le_mul_left _ hd0
      linarith⟩
  have hinj : Function.Injective φ := by
    intro ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ heq
    have hs : a2d4DiffIn r m H₁ 0 = a2d4DiffIn r m H₂ 0 := congrArg Subtype.val heq
    apply Subtype.ext
    ext u v
    have hmem : (u, v) ∈ a2d4DiffIn r m H₁ 0 ↔ (u, v) ∈ a2d4DiffIn r m H₂ 0 := by rw [hs]
    simp only [a2d4DiffIn, a2d4Suffix, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Nat.zero_le, true_and] at hmem
    by_cases hB : (a2d4BaseGraph r m).Adj u v
    · constructor <;> intro h <;> by_contra h'
      · have h2 : H₂.Adj u v ≠ (a2d4BaseGraph r m).Adj u v := fun he => h' (he.symm ▸ hB)
        exact (hmem.mpr h2) (propext ⟨fun _ => hB, fun _ => h⟩)
      · have h1 : H₁.Adj u v ≠ (a2d4BaseGraph r m).Adj u v := fun he => h' (he.symm ▸ hB)
        exact (hmem.mp h1) (propext ⟨fun _ => hB, fun _ => h⟩)
    · constructor <;> intro h <;> by_contra h'
      · have h1 : H₁.Adj u v ≠ (a2d4BaseGraph r m).Adj u v := fun he => hB (he ▸ h)
        exact (hmem.mp h1) (propext ⟨fun hx => False.elim (h' hx), fun hx => False.elim (hB hx)⟩)
      · have h2 : H₂.Adj u v ≠ (a2d4BaseGraph r m).Adj u v := fun he => hB (he ▸ h)
        exact (hmem.mpr h2) (propext ⟨fun hx => False.elim (h' hx), fun hx => False.elim (hB hx)⟩)
  haveI : Fintype (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j)) :=
    Subtype.fintype _
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
      ≤ Fintype.card {S : Finset (Fin (2 * r * m) × Fin (2 * r * m)) // S.card ≤ B} :=
        Fintype.card_le_of_injective φ hinj
    _ ≤ (Fintype.card (Fin (2 * r * m) × Fin (2 * r * m)) + 1) ^ B := a2d4_card_subsets_le B
    _ = ((2 * r * m) ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)) := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]

private lemma a2d4_ratio_upper (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    pStableDownwardRatio (a2d4BaseSeq r m hr hm) ≤
      (Polynomial.X ^ 2 * (Polynomial.X ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1))).eval
        ((a2d4BaseSeq r m hr hm).val.1 : ℝ) := by
  unfold pStableDownwardRatio
  change ((∑ i : Fin (2 * r * m), ∑ j : Fin (2 * r * m),
      if i < j then Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
      else 0 : ℕ) : ℝ) / (Nat.card (pStableRealizations (a2d4BaseDeg r m)) : ℝ) ≤ _
  rw [a2d4_base_unique_deg r m hr hm, Nat.cast_one, div_one]
  set n := 2 * r * m
  have hcount :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
        else 0) ≤ n ^ 2 * (n ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          if i < j then
            Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
          else 0)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact a2d4_lower_pair_upper_deg r m hr hm i j
          · exact Nat.zero_le _
      _ = n ^ 2 * (n ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)) := by
          simp [sq, mul_assoc]
  have hreal : ((∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
      else 0 : ℕ) : ℝ) ≤ ((n ^ 2 * (n ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  refine le_trans hreal ?_
  dsimp [a2d4BaseSeq, n]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]

private def a2d4Path (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (w : Fin (2 * r - 2) → Fin m)
    (k : Fin (2 * r)) : Fin (2 * r * m) :=
  if h0 : k.val = 0 then
    a2d4Vtx r m hr hm ⟨0, by omega⟩ ⟨0, hm⟩
  else if h1 : k.val = 2 * r - 1 then
    a2d4Vtx r m hr hm ⟨2 * r - 1, by omega⟩ ⟨0, hm⟩
  else
    a2d4Vtx r m hr hm k (w ⟨k.val - 1, by omega⟩)

private lemma a2d4Rank_path (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (w : Fin (2 * r - 2) → Fin m)
    (k : Fin (2 * r)) : a2d4Rank r m (a2d4Path r m hr hm w k) = k.val := by
  unfold a2d4Path
  split_ifs with h0 h1
  · rw [a2d4Rank_vtx]; exact h0.symm
  · rw [a2d4Rank_vtx]; exact h1.symm
  · rw [a2d4Rank_vtx]

private lemma a2d4Path_inj (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (w : Fin (2 * r - 2) → Fin m) :
    Function.Injective (a2d4Path r m hr hm w) := by
  intro k₁ k₂ h
  have := congrArg (a2d4Rank r m) h
  rw [a2d4Rank_path, a2d4Rank_path] at this
  exact Fin.ext this

private def a2d4PathEdge (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (w : Fin (2 * r - 2) → Fin m)
    (x y : Fin (2 * r * m)) : Prop :=
  ∃ k : Fin (2 * r - 1),
    (x = a2d4Path r m hr hm w ⟨k.val, by omega⟩ ∧
      y = a2d4Path r m hr hm w ⟨k.val + 1, by omega⟩) ∨
    (y = a2d4Path r m hr hm w ⟨k.val, by omega⟩ ∧
      x = a2d4Path r m hr hm w ⟨k.val + 1, by omega⟩)

private def a2d4ToggledGraph (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (w : Fin (2 * r - 2) → Fin m) :
    SimpleGraph (Fin (2 * r * m)) where
  Adj x y := (a2d4BaseGraph r m).Adj x y ≠ a2d4PathEdge r m hr hm w x y
  symm := ⟨fun x y h heq => by
    apply h
    have h1 : (a2d4BaseGraph r m).Adj x y = (a2d4BaseGraph r m).Adj y x :=
      propext ((a2d4BaseGraph r m).adj_comm x y)
    have h2 : a2d4PathEdge r m hr hm w x y = a2d4PathEdge r m hr hm w y x := by
      apply propext
      unfold a2d4PathEdge
      constructor
      · rintro ⟨k, h' | h'⟩
        · exact ⟨k, Or.inr h'⟩
        · exact ⟨k, Or.inl h'⟩
      · rintro ⟨k, h' | h'⟩
        · exact ⟨k, Or.inr h'⟩
        · exact ⟨k, Or.inl h'⟩
    rw [h1, h2]
    exact heq⟩
  loopless := ⟨fun x h => by
    apply h
    apply propext
    constructor
    · exact fun hx => False.elim ((a2d4BaseGraph r m).ne_of_adj hx rfl)
    · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have := congrArg Fin.val (a2d4Path_inj r m hr hm w (h1.symm.trans h2))
        dsimp at this; omega
      · have := congrArg Fin.val (a2d4Path_inj r m hr hm w (h1.symm.trans h2))
        dsimp at this; omega⟩

private lemma a2d4_toggled_deg (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (w : Fin (2 * r - 2) → Fin m) :
    ∀ x : Fin (2 * r * m),
      (Nat.card {y : Fin (2 * r * m) // (a2d4ToggledGraph r m hr hm w).Adj x y} : ℤ) =
        pStableLowerPair (a2d4BaseDeg r m)
          (a2d4Vtx r m hr hm ⟨0, by omega⟩ ⟨0, hm⟩)
          (a2d4Vtx r m hr hm ⟨2 * r - 1, by omega⟩ ⟨0, hm⟩) x := by
  classical
  intro x
  rw [a2d4_card_adj_eq_filter]
  dsimp [pStableLowerPair, a2d4BaseDeg]
  rw [a2d4_card_adj_eq_filter]
  set u := a2d4Vtx r m hr hm ⟨0, by omega⟩ ⟨0, hm⟩
  set v := a2d4Vtx r m hr hm ⟨2 * r - 1, by omega⟩ ⟨0, hm⟩
  have hBaseAdj : ∀ k : Fin (2 * r - 1),
      (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w ⟨k.val, by omega⟩)
        (a2d4Path r m hr hm w ⟨k.val + 1, by omega⟩) ↔ Even k.val := by
    intro k
    simp only [a2d4BaseGraph, a2d4Rank_path]
    have hne : a2d4Path r m hr hm w ⟨k.val, by omega⟩ ≠
        a2d4Path r m hr hm w ⟨k.val + 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val (a2d4Path_inj r m hr hm w h)
      dsimp at this; omega
    rw [Nat.min_eq_left (Nat.le_succ k.val)]
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  by_cases hmem : ∃ k : Fin (2 * r), x = a2d4Path r m hr hm w k
  · rcases hmem with ⟨k, rfl⟩
    have hklt : k.val < 2 * r := k.isLt
    by_cases hk0 : k.val = 0
    · have hxu : a2d4Path r m hr hm w k = u := by
        unfold a2d4Path; simp [hk0, u]
      rw [if_pos (Or.inl hxu)]
      set y1 := a2d4Path r m hr hm w ⟨1, by omega⟩
      have hEdge : ∀ y : Fin (2 * r * m),
          a2d4PathEdge r m hr hm w (a2d4Path r m hr hm w k) y ↔ y = y1 := by
        intro y
        unfold a2d4PathEdge
        constructor
        · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h1)
            simp only at hj
            rw [h2]; congr 1; exact Fin.ext (by dsimp; omega)
          · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h2)
            simp only at hj; omega
        · rintro rfl
          exact ⟨⟨0, by omega⟩, Or.inl ⟨by congr 1; exact Fin.ext hk0, rfl⟩⟩
      have hy1_base : (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y1 := by
        have hkEq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkEq]
        exact (hBaseAdj ⟨0, by omega⟩).mpr ⟨0, rfl⟩
      have hFilt :
          Finset.univ.filter (fun y => (a2d4ToggledGraph r m hr hm w).Adj (a2d4Path r m hr hm w k) y) =
            (Finset.univ.filter (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y)).erase y1 := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; dsimp only [a2d4ToggledGraph]
        rw [hEdge y]
        by_cases hy : y = y1
        · subst hy
          simp [hy1_base]
        · constructor
          · intro hne
            refine ⟨hy, ?_⟩
            by_contra hnot
            exact hne (propext ⟨fun h => False.elim (hnot h), fun h => False.elim (hy h)⟩)
          · intro ⟨_, hadj⟩ heq
            exact hy (heq ▸ hadj)
      have hy1_mem : y1 ∈ Finset.univ.filter (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y) := by
        simp [hy1_base]
      rw [hFilt, Finset.card_erase_of_mem hy1_mem]
      have hpos : 1 ≤ (Finset.univ.filter (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y)).card :=
        Finset.one_le_card.mpr ⟨y1, hy1_mem⟩
      omega
    · by_cases hkl : k.val = 2 * r - 1
      · have hxv : a2d4Path r m hr hm w k = v := by
          unfold a2d4Path; rw [dif_neg hk0, dif_pos hkl]
        rw [if_pos (Or.inr hxv)]
        set yprev := a2d4Path r m hr hm w ⟨2 * r - 2, by omega⟩
        have hEdge : ∀ y : Fin (2 * r * m),
            a2d4PathEdge r m hr hm w (a2d4Path r m hr hm w k) y ↔ y = yprev := by
          intro y
          unfold a2d4PathEdge
          constructor
          · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hjlt := j.isLt
              have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h1)
              simp only at hj; omega
            · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h2)
              simp only at hj
              rw [h1]; congr 1; exact Fin.ext (by dsimp; omega)
          · rintro rfl
            exact ⟨⟨2 * r - 2, by omega⟩, Or.inr ⟨rfl, by congr 1; exact Fin.ext (by dsimp; omega)⟩⟩
        have hyprev_base : (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) yprev := by
          rw [(a2d4BaseGraph r m).adj_comm]
          have hkEq : k = ⟨(2 * r - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hkEq]
          exact (hBaseAdj ⟨2 * r - 2, by omega⟩).mpr ⟨r - 1, by dsimp; omega⟩
        have hFilt :
            Finset.univ.filter (fun y => (a2d4ToggledGraph r m hr hm w).Adj (a2d4Path r m hr hm w k) y) =
              (Finset.univ.filter (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y)).erase yprev := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; dsimp only [a2d4ToggledGraph]
          rw [hEdge y]
          by_cases hy : y = yprev
          · subst hy; simp [hyprev_base]
          · constructor
            · intro hne
              refine ⟨hy, ?_⟩
              by_contra hnot
              exact hne (propext ⟨fun h => False.elim (hnot h), fun h => False.elim (hy h)⟩)
            · intro ⟨_, hadj⟩ heq
              exact hy (heq ▸ hadj)
        have hyprev_mem : yprev ∈ Finset.univ.filter
            (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y) := by
          simp [hyprev_base]
        rw [hFilt, Finset.card_erase_of_mem hyprev_mem]
        have hpos : 1 ≤ (Finset.univ.filter
            (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y)).card :=
          Finset.one_le_card.mpr ⟨yprev, hyprev_mem⟩
        omega
      · have hne_uv : ¬ (a2d4Path r m hr hm w k = u ∨ a2d4Path r m hr hm w k = v) := by
          rintro (h | h)
          · have := congrArg (a2d4Rank r m) h
            rw [a2d4Rank_path, a2d4Rank_vtx] at this; dsimp at this; omega
          · have := congrArg (a2d4Rank r m) h
            rw [a2d4Rank_path, a2d4Rank_vtx] at this; dsimp at this; omega
        rw [if_neg hne_uv, sub_zero]
        set yprev := a2d4Path r m hr hm w ⟨k.val - 1, by omega⟩
        set ynext := a2d4Path r m hr hm w ⟨k.val + 1, by omega⟩
        have hne_pn : yprev ≠ ynext := by
          intro h
          have := congrArg Fin.val (a2d4Path_inj r m hr hm w h)
          dsimp at this; omega
        have hEdge : ∀ y : Fin (2 * r * m),
            a2d4PathEdge r m hr hm w (a2d4Path r m hr hm w k) y ↔ y = yprev ∨ y = ynext := by
          intro y
          unfold a2d4PathEdge
          constructor
          · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h1)
              simp only at hj
              right; rw [h2]; congr 1; exact Fin.ext (by dsimp; omega)
            · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h2)
              simp only at hj
              left; rw [h1]; congr 1; exact Fin.ext (by dsimp; omega)
          · rintro (rfl | rfl)
            · exact ⟨⟨k.val - 1, by omega⟩, Or.inr ⟨rfl, by congr 1; exact Fin.ext (by dsimp; omega)⟩⟩
            · exact ⟨⟨k.val, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hBasePrev : (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) yprev ↔ Even (k.val - 1) := by
          rw [(a2d4BaseGraph r m).adj_comm]
          have hkEq : k = ⟨(k.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hkEq]
          exact hBaseAdj ⟨k.val - 1, by omega⟩
        have hBaseNext : (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) ynext ↔ Even k.val :=
          hBaseAdj ⟨k.val, by omega⟩
        set S := Finset.univ.filter (fun y => (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w k) y)
        by_cases hev : Even k.val
        · have hnotPrev : ¬ Even (k.val - 1) := by
            rcases hev with ⟨c, hc⟩; rintro ⟨d, hd⟩; omega
          have hmemNext : ynext ∈ S := by simp [S, hBaseNext, hev]
          have hnotMemPrev : yprev ∉ S := by simp [S, hBasePrev, hnotPrev]
          have hFilt :
              Finset.univ.filter (fun y => (a2d4ToggledGraph r m hr hm w).Adj (a2d4Path r m hr hm w k) y) =
                insert yprev (S.erase ynext) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, S]; dsimp only [a2d4ToggledGraph]
            rw [hEdge y]
            by_cases hy1 : y = yprev
            · subst hy1
              simp [hBasePrev, hnotPrev]
            · by_cases hy2 : y = ynext
              · subst hy2
                simp [hBaseNext, hev, hne_pn.symm]
              · simp only [hy1, hy2, or_self, false_or, ne_eq, not_false_eq_true, true_and]
                constructor
                · intro hne
                  by_contra hnot
                  exact hne (propext ⟨fun h => False.elim (hnot h), False.elim⟩)
                · intro hadj heq; exact heq ▸ hadj
          rw [hFilt, Finset.card_insert_of_notMem (fun h => hnotMemPrev (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hmemNext]
          have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨ynext, hmemNext⟩
          omega
        · have hevPrev : Even (k.val - 1) := by
            rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h1
            · exfalso; exact hev ⟨k.val / 2, by omega⟩
            · exact ⟨(k.val - 1) / 2, by omega⟩
          have hmemPrev : yprev ∈ S := by simp [S, hBasePrev, hevPrev]
          have hnotMemNext : ynext ∉ S := by simp [S, hBaseNext, hev]
          have hFilt :
              Finset.univ.filter (fun y => (a2d4ToggledGraph r m hr hm w).Adj (a2d4Path r m hr hm w k) y) =
                insert ynext (S.erase yprev) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, S]; dsimp only [a2d4ToggledGraph]
            rw [hEdge y]
            by_cases hy2 : y = ynext
            · subst hy2
              simp [hBaseNext, hev]
            · by_cases hy1 : y = yprev
              · subst hy1
                simp [hBasePrev, hevPrev, hne_pn]
              · simp only [hy1, hy2, or_self, false_or, ne_eq, not_false_eq_true, true_and]
                constructor
                · intro hne
                  by_contra hnot
                  exact hne (propext ⟨fun h => False.elim (hnot h), False.elim⟩)
                · intro hadj heq; exact heq ▸ hadj
          rw [hFilt, Finset.card_insert_of_notMem (fun h => hnotMemNext (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hmemPrev]
          have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨yprev, hmemPrev⟩
          omega
  · have hne_uv : ¬ (x = u ∨ x = v) := by
      rintro (rfl | rfl)
      · exact hmem ⟨⟨0, by omega⟩, by unfold a2d4Path; simp [u]⟩
      · refine hmem ⟨⟨2 * r - 1, by omega⟩, ?_⟩
        unfold a2d4Path; dsimp only
        have hne0 : 2 * r - 1 ≠ 0 := by omega
        rw [dif_neg hne0, dif_pos rfl]
    rw [if_neg hne_uv, sub_zero]
    have hNoEdge : ∀ y : Fin (2 * r * m), ¬ a2d4PathEdge r m hr hm w x y := by
      rintro y ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact hmem ⟨⟨j.val, by omega⟩, h1⟩
      · exact hmem ⟨⟨j.val + 1, by omega⟩, h2⟩
    have hFilt :
        Finset.univ.filter (fun y => (a2d4ToggledGraph r m hr hm w).Adj x y) =
          Finset.univ.filter (fun y => (a2d4BaseGraph r m).Adj x y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [a2d4ToggledGraph]
      constructor
      · intro hne
        by_contra hnot
        exact hne (propext ⟨fun h => False.elim (hnot h), fun h => False.elim (hNoEdge y h)⟩)
      · intro hadj heq
        exact hNoEdge y (heq ▸ hadj)
    rw [hFilt]

private lemma a2d4_toggled_inj (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    Function.Injective (a2d4ToggledGraph r m hr hm) := by
  intro w₁ w₂ heq
  have hpath : ∀ k : ℕ, ∀ hk : k < 2 * r - 1,
      a2d4Path r m hr hm w₁ ⟨k, by omega⟩ = a2d4Path r m hr hm w₂ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      unfold a2d4Path; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hDiff : ∀ w : Fin (2 * r - 2) → Fin m, ∀ y : Fin (2 * r * m),
          a2d4Rank r m y = k + 1 →
          (((a2d4ToggledGraph r m hr hm w).Adj (a2d4Path r m hr hm w ⟨k, by omega⟩) y ≠
            (a2d4BaseGraph r m).Adj (a2d4Path r m hr hm w ⟨k, by omega⟩) y) ↔
          y = a2d4Path r m hr hm w ⟨k + 1, by omega⟩) := by
        intro w y hy
        dsimp only [a2d4ToggledGraph]
        have hxor : ∀ P Q : Prop, ((P ≠ Q) ≠ P) ↔ Q := by
          intro P Q
          by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        rw [hxor]
        unfold a2d4PathEdge
        constructor
        · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h1)
            simp only at hj
            rw [h2]; congr 1; exact Fin.ext (by dsimp; omega)
          · have hj := congrArg Fin.val (a2d4Path_inj r m hr hm w h2)
            simp only at hj
            have hry := congrArg (a2d4Rank r m) h1
            rw [hy, a2d4Rank_path] at hry; dsimp at hry; omega
        · rintro rfl
          exact ⟨⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
      have h1 := (hDiff w₁ (a2d4Path r m hr hm w₁ ⟨k + 1, by omega⟩)
        (a2d4Rank_path r m hr hm w₁ ⟨k + 1, by omega⟩)).mpr rfl
      rw [heq, hprev] at h1
      exact (hDiff w₂ (a2d4Path r m hr hm w₁ ⟨k + 1, by omega⟩)
        (a2d4Rank_path r m hr hm w₁ ⟨k + 1, by omega⟩)).mp h1
  funext idx
  have hidx := idx.isLt
  have hp := hpath (idx.val + 1) (by omega)
  unfold a2d4Path at hp
  have h1 : idx.val + 1 ≠ 0 := by omega
  have h2 : idx.val + 1 ≠ 2 * r - 1 := by omega
  simp only [h1, h2, ↓reduceDIte] at hp
  have := a2d4Vtx_inj_j r m hr hm ⟨idx.val + 1, by omega⟩ _ _ hp
  simpa using this

private lemma a2d4_ratio_lower (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    ((m : ℝ) ^ (2 * r - 2)) ≤ pStableDownwardRatio (a2d4BaseSeq r m hr hm) := by
  classical
  unfold pStableDownwardRatio
  change ((m : ℝ) ^ (2 * r - 2)) ≤
    ((∑ i : Fin (2 * r * m), ∑ j : Fin (2 * r * m),
      if i < j then Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
      else 0 : ℕ) : ℝ) / (Nat.card (pStableRealizations (a2d4BaseDeg r m)) : ℝ)
  rw [a2d4_base_unique_deg r m hr hm, Nat.cast_one, div_one]
  set u := a2d4Vtx r m hr hm ⟨0, by omega⟩ ⟨0, hm⟩
  set v := a2d4Vtx r m hr hm ⟨2 * r - 1, by omega⟩ ⟨0, hm⟩
  have huv : u < v := by
    change u.val < v.val
    unfold u v a2d4Vtx
    dsimp only
    have hmod0 : (0 : ℕ) % 2 = 0 := rfl
    have hmod1 : (2 * r - 1) % 2 ≠ 0 := by omega
    rw [if_pos hmod0, if_neg hmod1]
    have h1 : 2 * r - 1 - (2 * r - 1) / 2 = r := by omega
    rw [h1]
    have : 0 < r * m := Nat.mul_pos hr hm
    omega
  have hcard :
      m ^ (2 * r - 2) ≤
        Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u v)) := by
    let ψ : (Fin (2 * r - 2) → Fin m) →
        pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u v) :=
      fun w => ⟨a2d4ToggledGraph r m hr hm w, a2d4_toggled_deg r m hr hm w⟩
    have hinj : Function.Injective ψ := fun w₁ w₂ h =>
      a2d4_toggled_inj r m hr hm (congrArg Subtype.val h)
    haveI : Fintype (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u v)) :=
      Subtype.fintype _
    rw [Nat.card_eq_fintype_card]
    calc
      m ^ (2 * r - 2) = Fintype.card (Fin (2 * r - 2) → Fin m) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ Fintype.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u v)) :=
        Fintype.card_le_of_injective ψ hinj
  have hterm :
      Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u v)) ≤
        ∑ i : Fin (2 * r * m), ∑ j : Fin (2 * r * m),
          if i < j then
            Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
          else 0 := by
    have h1 :
        (if u < v then
          Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u v))
        else 0) ≤
        ∑ j : Fin (2 * r * m),
          if u < j then
            Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u j))
          else 0 :=
      Finset.single_le_sum (f := fun j =>
        if u < j then
          Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u j))
        else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have h2 :
        (∑ j : Fin (2 * r * m),
          if u < j then
            Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) u j))
          else 0) ≤
        ∑ i : Fin (2 * r * m), ∑ j : Fin (2 * r * m),
          if i < j then
            Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
          else 0 :=
      Finset.single_le_sum (f := fun i =>
        ∑ j : Fin (2 * r * m),
          if i < j then
            Nat.card (pStableRealizations (pStableLowerPair (a2d4BaseDeg r m) i j))
          else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    rw [if_pos huv] at h1
    exact le_trans h1 h2
  have hle := le_trans hcard hterm
  exact_mod_cast hle

private lemma a2d4_poly_lt_pow (p : Polynomial ℝ) (r : ℕ) (hr : p.natDegree < 2 * r - 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → p.eval ((2 * r * m : ℕ) : ℝ) < (m : ℝ) ^ (2 * r - 2) := by
  let d := p.natDegree
  let C : ℝ := ∑ k ∈ Finset.range (d + 1), |p.coeff k| * ((2 * (r : ℝ)) ^ k)
  refine ⟨Nat.ceil (max C 1) + 2, ?_⟩
  intro m hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hm_gt : max C 1 < (m : ℝ) := by
    have hceil : max C 1 ≤ (Nat.ceil (max C 1) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (max C 1) : ℝ) < (m : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max C 1) < m)
    exact lt_of_le_of_lt hceil hlt
  have hC_lt : C < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have heval : p.eval ((2 * r * m : ℕ) : ℝ) ≤ C * (m : ℝ) ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    have hle : (∑ k ∈ Finset.range (d + 1), p.coeff k * (((2 * r * m : ℕ) : ℝ) ^ k)) ≤
        ∑ k ∈ Finset.range (d + 1), (|p.coeff k| * ((2 * (r : ℝ)) ^ k)) * (m : ℝ) ^ d := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (m : ℝ) ^ k ≤ (m : ℝ) ^ d := pow_le_pow_right₀ hm1 hkd
      have hcast : ((2 * r * m : ℕ) : ℝ) = (2 * (r : ℝ)) * (m : ℝ) := by push_cast; ring
      rw [hcast, mul_pow]
      have hnonneg : (0 : ℝ) ≤ ((2 * (r : ℝ)) ^ k) * ((m : ℝ) ^ k) := by positivity
      calc
        p.coeff k * (((2 * (r : ℝ)) ^ k) * ((m : ℝ) ^ k))
          ≤ |p.coeff k| * (((2 * (r : ℝ)) ^ k) * ((m : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hnonneg
        _ = (|p.coeff k| * ((2 * (r : ℝ)) ^ k)) * ((m : ℝ) ^ k) := by ring
        _ ≤ (|p.coeff k| * ((2 * (r : ℝ)) ^ k)) * ((m : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (((2 * r * m : ℕ) : ℝ) ^ k))
        ≤ ∑ k ∈ Finset.range (d + 1), (|p.coeff k| * ((2 * (r : ℝ)) ^ k)) * (m : ℝ) ^ d := hle
      _ = C * (m : ℝ) ^ d := by dsimp only [C]; rw [← Finset.sum_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  calc
    p.eval ((2 * r * m : ℕ) : ℝ) ≤ C * (m : ℝ) ^ d := heval
    _ < (m : ℝ) * (m : ℝ) ^ d := mul_lt_mul_of_pos_right hC_lt hpow_pos
    _ = (m : ℝ) ^ (d + 1) := by rw [pow_succ']
    _ ≤ (m : ℝ) ^ (2 * r - 2) := pow_le_pow_right₀ hm1 (by omega)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨p, hp⟩
  let r := p.natDegree + 2
  have hr : 0 < r := by omega
  have hdeg : p.natDegree < 2 * r - 2 := by omega
  let F : Set PStableDegreeSequence :=
    Set.range (fun m : ℕ => a2d4BaseSeq r (m + 1) hr (Nat.succ_pos m))
  have hF : pStableFamily F := by
    refine ⟨Polynomial.X ^ 2 * (Polynomial.X ^ 2 + 1) ^ (2 * 2 ^ (2 * r + 1)), ?_⟩
    rintro _ ⟨m, rfl⟩ _
    exact a2d4_ratio_upper r (m + 1) hr (Nat.succ_pos m)
  have hfin := hp F hF
  rcases a2d4_poly_lt_pow p r hdeg with ⟨M, hM⟩
  have hinf : Set.Infinite
      {D : PStableDegreeSequence | D ∈ F ∧ pStableIsGraphic D ∧
        p.eval (D.val.1 : ℝ) < pStableDownwardRatio D} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => a2d4BaseSeq r (M + k + 1) hr (Nat.succ_pos _)) ?_ ?_
    · intro k₁ k₂ h
      have h1 := congrArg (fun D : PStableDegreeSequence => D.val.1) h
      dsimp [a2d4BaseSeq] at h1
      have : M + k₁ + 1 = M + k₂ + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r) h1
      omega
    · intro k
      refine ⟨⟨M + k, rfl⟩, a2d4_base_isGraphic r (M + k + 1) hr (Nat.succ_pos _), ?_⟩
      exact lt_of_lt_of_le (hM (M + k + 1) (by omega))
        (a2d4_ratio_lower r (M + k + 1) hr (Nat.succ_pos _))
  exact hinf hfin
