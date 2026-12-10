import Mathlib

open scoped BigOperators

/-- A positive length and a nonincreasing degree vector with even sum. -/
abbrev PStableDegreeSequence :=
  {D : (Σ n : ℕ, Fin n → ℤ) //
    0 < D.1 ∧ Antitone D.2 ∧
    (∀ i, 0 ≤ D.2 i ∧ D.2 i < (D.1 : ℤ)) ∧
    Even (∑ i : Fin D.1, D.2 i)}

/-- Labeled simple graphs with the prescribed degree at each vertex. -/
def pStableRealizations {n : ℕ} (D : Fin n → ℤ) : Type :=
  {G : SimpleGraph (Fin n) // ∀ i,
    (Nat.card {j : Fin n // G.Adj i j} : ℤ) = D i}

def pStableIsGraphic (D : PStableDegreeSequence) : Prop :=
  Nonempty (pStableRealizations D.val.2)

/-- Lower the two coordinates indexed by a distinct pair of labels. -/
def pStableLowerPair {n : ℕ} (D : Fin n → ℤ) (i j : Fin n) : Fin n → ℤ :=
  fun k => D k - (if k = i ∨ k = j then 1 else 0)

/-- The ratio in Eq. (1), used on graphic degree sequences. -/
noncomputable def pStableDownwardRatio (D : PStableDegreeSequence) : ℝ :=
  let count : ℕ := ∑ i : Fin D.val.1, ∑ j : Fin D.val.1,
    if i < j then Nat.card (pStableRealizations (pStableLowerPair D.val.2 i j))
    else 0
  (count : ℝ) / (Nat.card (pStableRealizations D.val.2) : ℝ)

def pStableFamily (F : Set PStableDegreeSequence) : Prop :=
  ∃ q : Polynomial ℝ, ∀ D ∈ F, pStableIsGraphic D →
    pStableDownwardRatio D ≤ q.eval (D.val.1 : ℝ)

/-- Conjecture 6.1 for arbitrary P-stable families. -/
def wishpool_target_prop : Prop :=
  ∃ p : Polynomial ℝ, ∀ F : Set PStableDegreeSequence, pStableFamily F →
    Set.Finite {D : PStableDegreeSequence | D ∈ F ∧ pStableIsGraphic D ∧
      p.eval (D.val.1 : ℝ) < pStableDownwardRatio D}
