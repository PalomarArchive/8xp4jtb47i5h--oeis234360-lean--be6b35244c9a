module

public import Mathlib.Data.Nat.Totient

@[expose] public section

/-!
# OEIS A234360, conjecture (ii)

The statement below is copied from Formal Conjectures (`FormalConjectures/OEIS/234360.lean` at
commit `f606af160664c5a10952e9a957b100a1cd45bbeb`) under the Apache License 2.0. It is already phrased as
the negation of the conjecture.
-/

namespace OeisA234360

/--
Conjecture (i): For any $n > 5$ there is a positive integer $k < n$ with
$(k + 1)^{\phi(n - k) / 2} - k$ prime.
Disproved for $n = 1408$ in the OEIS Open project, see T. Adamczewski, OEIS Open: How many
conjectures can language models turn into theorems?,
[arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_2 :
    ¬ ∀ n : ℕ, 5 < n →
      ∃ k, 0 < k ∧ k < n ∧
        ∃ p : ℕ, p.Prime ∧ (p + k) ^ 2 = (k + 1) ^ (n - k).totient := by
  sorry

end OeisA234360
