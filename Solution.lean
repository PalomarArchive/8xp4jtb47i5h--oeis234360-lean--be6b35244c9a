module

public import A234360

public section

/-!
# Proved solution

The statement of `Challenge.lean`, proved at `n = 1408` by kernel-checked compositeness
certificates (`OeisA234360Proof.all_ok`).
-/

namespace OeisA234360

/-- Conjecture (ii) of OEIS A234360 fails at `n = 1408`. -/
theorem conjecture_2 :
    ¬ ∀ n : ℕ, 5 < n →
      ∃ k, 0 < k ∧ k < n ∧
        ∃ p : ℕ, p.Prime ∧ (p + k) ^ 2 = (k + 1) ^ (n - k).totient :=
  OeisA234360Proof.disproof

end OeisA234360
