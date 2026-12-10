# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Miklós–Soukup Conjecture 6.1 on a universal polynomial for arbitrary P-stable families

## Original statement

    Let $D=(d_1,\ldots,d_n)$ be a nonincreasing sequence of integers in $[0,n-1]$ with even sum, where $n\ge 1$. For an integer vector $E$ of length $n$, let $G(E)$ be the set of simple graphs on the fixed vertex set $[n]=\{1,\ldots,n\}$ whose degree at label $i$ is $E_i$. Call $D$ graphic if $G(D)$ is nonempty. For graphic $D$, set
    
    $$
    \partial(D)=\frac{\sum_{1\le i<j\le n}|G(D-e_i-e_j)|}{|G(D)|},
    $$
    
    where $e_i$ is the $i$th unit vector. A family $\mathcal F$ is P-stable if there exists a real polynomial $q_{\mathcal F}$ with $\partial(D)\le q_{\mathcal F}(|D|)$ for every graphic $D\in\mathcal F$.
    
    Does there exist a single real polynomial $p_\ast$ such that for every P-stable family $\mathcal F$, the inequality $\partial(D)\le p_\ast(|D|)$ holds for all but finitely many graphic $D\in\mathcal F$?

## Source or original work

    Péter L. Erdős, István Miklós, and Lajos Soukup. Fully graphic degree sequences and P-stable degree sequences. arXiv:2405.12013v2, 21 August 2024. Advances in Applied Mathematics 163 (2025), 102805. DOI 10.1016/j.aam.2024.102805. arXiv:2405.12013v2, §6, Conjecture 6.1, unrestricted family clause, printed and PDF p. 19. Degree sequences are defined in §1 (p. 1). The downward ratio and P-stability are defined after Eq. (1) (p. 2).

## Definitions and assumptions

    A family may contain nongraphic sequences. The two labels in each summand are distinct, and each unordered pair is counted once. A degree prescription with no realization contributes zero. The finite set of exceptional graphic sequences may depend on $\mathcal F$.
