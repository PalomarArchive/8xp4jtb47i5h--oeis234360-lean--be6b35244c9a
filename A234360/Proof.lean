module

public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# OEIS A234360, conjecture (ii), fails at `n = 1408`

For every `0 < k < 1408` there is no prime `p` with `(p + k)^2 = (k + 1)^φ(1408 - k)`.
When `e = φ(1408 - k)` is even this forces `p = (k + 1)^(e/2) - k`, and each of these numbers is
shown composite: by a small factor from `certs`, or by the Fermat test with base `2`.
When `e` is odd, `e = 1` and `k + 1 < k^2 ≤ (p + k)^2`.
-/

namespace OeisA234360Proof

/-- Modular exponentiation by repeated squaring, with fuel bounding the number of bits of `e`. -/
def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    let r := powModF f (b * b % m) (e / 2) m
    if e % 2 = 1 then r * b % m else r

theorem powModF_eq (f : ℕ) : ∀ b e m : ℕ, e < 2 ^ f → powModF f b e m = b ^ e % m := by
  induction f with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this; simp [powModF]
  | succ f ih =>
    intro b e m he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he; omega
    simp only [powModF]
    rw [ih _ _ _ he2]
    have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    split_ifs with h
    · rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
      congr 2; omega
    · rw [hsq]; congr 2; omega

/-- Small factors of the numbers `(k + 1)^(φ(1408 - k)/2) - k`; `0` where none is recorded. -/
def certs : List ℕ := [0, 3, 31, 13, 3, 8819, 43, 3, 7, 5867, 3, 0, 47, 3, 47, 7, 3, 0, 191, 3, 13679, 5, 3, 29, 601, 3, 23, 347, 3, 7, 0, 3, 881, 97, 3, 13, 7, 3, 1483, 19, 3, 0, 17, 3, 269, 19, 3, 37, 107, 3, 7, 7, 3, 13, 2971, 3, 5, 7, 3, 67, 11, 3, 199, 37, 3, 164357, 5, 3, 67, 743, 3, 7, 7, 3, 7, 0, 3, 61357, 7, 3, 101, 11, 3, 41, 0, 3, 8719, 101, 3, 19, 313, 3, 7, 7, 3, 0, 5, 3, 17, 7, 3, 1129, 7, 3, 9161, 3307, 3, 7, 23, 3, 487, 5, 3, 7, 11, 3, 5, 23, 3, 19, 7, 3, 13, 7, 3, 0, 5, 3, 89, 41, 3, 17293, 4987, 3, 7, 11, 3, 17, 0, 3, 17, 5, 3, 547, 13, 3, 0, 73, 3, 83, 43, 3, 29, 23563, 3, 7, 5, 3, 67, 79, 3, 5, 7, 3, 0, 7, 3, 397, 0, 3, 0, 31, 3, 23, 31, 3, 5, 5, 3, 7, 2381, 3, 101, 7, 3, 19, 5, 3, 11, 41, 3, 5, 0, 3, 4363, 587, 3, 7, 449, 3, 0, 5, 3, 99689, 7, 3, 5, 1063, 3, 13, 145687, 3, 11, 19, 3, 1531, 5, 3, 7, 7, 3, 0, 17, 3, 11, 7, 3, 73, 67057, 3, 27011, 73, 3, 0, 0, 3, 5, 41, 3, 7, 103, 3, 7, 13, 3, 47, 7, 3, 37, 31, 3, 5, 103, 3, 0, 0, 3, 5, 4339, 3, 7, 5, 3, 167, 0, 3, 0, 7, 3, 67, 7, 3, 2423, 19, 3, 0, 137, 3, 11, 5839, 3, 7, 0, 3, 23, 149, 3, 0, 7, 3, 67, 17, 3, 17, 23, 3, 5, 67, 3, 271, 13, 3, 7, 2753, 3, 21419, 5, 3, 13, 7, 3, 5, 7, 3, 59, 59, 3, 116243, 31, 3, 19, 14281, 3, 7, 19, 3, 4027, 283, 3, 0, 7, 3, 283, 229, 3, 0, 5, 3, 7, 251, 3, 5, 11, 3, 7, 0, 3, 7, 83, 3, 31, 7, 3, 11, 0, 3, 47, 0, 3, 7, 13, 3, 1613, 181, 3, 7, 5, 3, 79, 0, 3, 5, 7, 3, 139, 293, 3, 5, 13, 3, 23, 5, 3, 0, 29, 3, 5, 53, 3, 809, 31, 3, 41, 7, 3, 331, 5, 3, 158803, 11, 3, 5, 5, 3, 23, 1949, 3, 7, 7, 3, 11, 11, 3, 29, 7, 3, 5, 5, 3, 223, 41, 3, 7, 19, 3, 137, 23, 3, 7, 7, 3, 5, 109, 3, 431, 7, 3, 4363, 0, 3, 157, 269, 3, 11, 0, 3, 5, 13, 3, 7, 47, 3, 13, 149, 3, 23, 5, 3, 20071, 0, 3, 19, 0, 3, 0, 337, 3, 19, 1901, 3, 7, 5, 3, 7, 102161, 3, 5, 7, 3, 43, 7, 3, 5, 241, 3, 11, 19, 3, 127, 647, 3, 7, 7307, 3, 26417, 23, 3, 5, 7, 3, 11, 17, 3, 2083, 199, 3, 5, 37, 3, 67, 13, 3, 7, 7, 3, 23, 5507, 3, 19, 7, 3, 11, 197, 3, 0, 13, 3, 7, 17, 3, 29761, 577, 3, 7, 0, 3, 5, 67, 3, 0, 7, 3, 149, 7, 3, 107, 19, 3, 0, 503, 3, 5, 31, 3, 7, 11, 3, 881, 113, 3, 19, 7, 3, 359, 4231, 3, 55487, 0, 3, 117133, 31, 3, 2473, 67, 3, 7, 5, 3, 7, 157, 3, 983, 7, 3, 0, 23, 3, 23, 37, 3, 0, 509, 3, 37, 233, 3, 5, 11731, 3, 7, 19, 3, 23, 7, 3, 151, 5, 3, 37, 11, 3, 7, 5527, 3, 0, 197, 3, 7, 269, 3, 139, 0, 3, 0, 7, 3, 5, 7, 3, 1213, 11, 3, 0, 17, 3, 103, 5, 3, 7, 127, 3, 5, 5, 3, 0, 7, 3, 211, 1249, 3, 20231, 173, 3, 59, 641, 3, 5, 5, 3, 7, 967, 3, 29, 37, 3, 0, 5, 3, 65003, 2633, 3, 67, 13, 3, 61, 83, 3, 13, 49633, 3739, 7, 1657, 3, 11, 353, 3, 0, 7, 3, 11, 127, 3, 31, 0, 3, 0, 5, 3, 13, 71, 3, 5, 7, 3, 0, 1699, 3, 19, 7, 3, 521, 5, 3, 367, 0, 3, 5, 0, 3, 0, 109, 3, 5, 7, 3, 1321, 97, 3, 89, 7, 3, 13, 67, 3, 0, 0, 3, 0, 67, 3, 17, 5, 3, 7, 7, 3, 13, 43, 3, 41, 7, 3, 0, 7, 3, 379, 0, 3, 53, 53, 3, 1187, 11, 3, 7, 56009, 3, 7, 23, 3, 13, 5, 3, 0, 7, 3, 5, 5, 3, 0, 70373, 3, 0, 3089, 3, 7, 0, 3, 0, 21599, 3, 5, 7, 3, 173, 401, 3, 11, 97, 3, 17, 29, 3, 17, 11, 3, 7, 13, 3, 0, 0, 3, 17, 7, 3, 13, 5, 3, 18869, 0, 3, 59, 13, 3, 14831, 0, 3, 7, 317, 3, 11, 5, 3, 19, 7, 3, 5, 13, 3, 11, 37, 3, 23, 19, 3, 769, 5, 3, 7, 0, 3, 7, 0, 3, 0, 7, 3, 199, 283, 3, 47, 389, 3, 11, 3767, 3, 0, 0, 3, 7, 7, 3, 13, 31, 3, 313, 5, 3, 7933, 10711, 3, 5, 5, 3, 35027, 0, 3, 13, 0, 3, 7, 7, 3, 0, 0, 3, 5, 7, 3, 67943, 1163, 3, 199, 11, 3, 3793, 0, 3, 5477, 11, 3, 7, 0, 3, 0, 0, 3, 1667, 7, 3, 107, 6047, 10039, 569, 31, 3, 5, 3413, 3, 887, 59, 3, 7, 1579, 3, 293, 5, 3, 19, 7, 3, 271, 7, 3, 47917, 29, 3, 7, 2437, 3, 1753, 5, 3, 7, 10847, 3, 5, 19, 3, 37, 7, 3, 5, 7, 3, 0, 5, 3, 7, 89, 3, 0, 11, 3, 7, 23, 3, 5, 0, 3, 45181, 5, 3, 179, 7, 3, 0, 191, 3, 271, 47, 3, 2917, 11, 3, 7, 107, 3, 7, 1801, 3, 5, 7, 3, 3359, 10501, 3, 0, 727, 3, 349, 47, 3, 0, 19, 3, 5, 7, 3, 7, 67, 3, 439, 7, 3, 6361, 0, 3, 13, 59, 3, 5, 571, 3, 67, 5059, 3, 7, 17, 3, 0, 0, 3, 41, 7, 3, 11, 5, 3, 19, 163, 3, 37, 547, 3, 17, 5, 3, 7, 11, 3, 239, 13, 3, 101, 7, 3, 23, 157, 3, 31, 5, 3, 67, 19009, 3, 13, 11681, 3, 7, 7, 3, 101, 0, 3, 359, 7, 3, 67, 7, 3, 3559, 0, 3, 4127, 61, 3, 5, 1223, 3, 7, 61, 3, 3373, 53, 3, 71, 7, 3, 0, 7, 3, 107, 19, 3, 7, 5, 3, 0, 6131, 3, 5, 223, 3, 631, 0, 3, 13, 7, 3, 17, 2693, 3, 0, 13, 3, 5, 5, 3, 43, 67, 3, 7, 7, 3, 19, 61, 3, 11, 7, 3, 5, 0, 3, 67, 1069, 3, 0, 733, 3, 17, 5, 3, 7, 937, 0, 941, 11, 3, 11, 7, 3, 257, 7, 3, 151, 5, 3, 7, 34589, 3, 11, 11, 3, 7, 0, 3, 281, 149, 3, 12641, 7, 3, 79, 21841, 3, 5, 110933, 3, 14771, 23, 3, 5, 31, 3, 7, 7, 3, 17, 97, 3, 541, 7, 3, 11, 11, 3, 5, 0, 3, 2711, 5, 3, 13, 11, 3, 5, 21017, 3, 1097, 953, 3, 19, 7, 3, 23, 1229, 3, 13, 47, 3, 29, 197, 3, 11, 23, 17, 7, 7, 3, 11, 0, 3, 0, 7, 3, 5, 5, 3, 937, 23, 3, 13, 389, 3, 53, 43499, 3, 7, 53, 3, 5, 569, 3, 0, 7, 3, 80761, 0, 3, 19, 863, 3, 7, 0, 3, 0, 5, 3, 7, 11, 3, 101, 139, 3, 0, 5, 3, 73, 0, 3, 241, 67, 3, 31, 107, 3, 31, 877, 3, 7, 5, 3, 131, 37, 3, 0, 7, 3, 47, 7, 3, 0, 61, 3, 557, 5, 5, 37, 29, 3, 7, 1033, 3, 0, 0, 3, 5, 7, 3, 23, 0, 3, 89, 17, 3, 97, 23, 3, 11, 313, 3, 7, 7, 67, 7, 5, 3, 19, 7, 3, 8243, 5, 3, 0, 0, 3, 7, 11, 3, 13, 0, 3, 7, 7, 3, 5, 5, 3, 17, 7, 127, 2351, 3413, 3, 1597, 0, 3, 223, 11, 11, 5, 83, 3, 7, 2417, 3, 53, 19, 19, 13, 7, 0, 373, 0, 0, 0, 0]

/-- The certificate check for a single `k`. -/
def ok (k : ℕ) : Bool :=
  let e := Nat.totient (1408 - k)
  if e % 2 = 1 then e == 1 && decide (k + 1 < k * k)
  else
    let w := (k + 1) ^ (e / 2)
    let v := w - k
    decide (k ≤ w) &&
      (decide (v ≤ 1) ||
        (let d := certs.getD k 0
         if d ≠ 0 then decide (1 < d) && decide (d < v) && v % d == 0
         else decide (2 < v) && decide (v - 1 < 2 ^ 5000) && powModF 5000 2 (v - 1) v != 1))

theorem not_prime_of_fermat {v : ℕ} (hv : 2 < v) (hf : 2 ^ (v - 1) % v ≠ 1) : ¬ v.Prime := by
  intro hp
  have hcop : Nat.Coprime 2 v :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at h
  exact hf (by rw [h]; exact Nat.mod_eq_of_lt (by omega))

theorem sound (k : ℕ) (h : ok k = true) (p : ℕ) (hp : p.Prime)
    (heq : (p + k) ^ 2 = (k + 1) ^ (1408 - k).totient) : False := by
  unfold ok at h
  dsimp only at h
  set e := Nat.totient (1408 - k) with he
  have heven : ¬ e % 2 = 1 → p = (k + 1) ^ (e / 2) - k := by
    intro hodd
    have : (k + 1) ^ e = ((k + 1) ^ (e / 2)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [this] at heq
    have := Nat.pow_left_injective two_ne_zero heq
    omega
  split_ifs at h with hodd hd
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, pow_one] at heq
    have : k * k ≤ (p + k) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hpv := heven hodd
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨-, h⟩ := h
    rw [← hpv] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exact (Nat.Prime.two_le hp).not_gt (by omega)
    · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h3) with h4 | h4 <;> omega
  · have hpv := heven hodd
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨-, h⟩ := h
    rw [← hpv] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exact (Nat.Prime.two_le hp).not_gt (by omega)
    · rw [powModF_eq _ _ _ _ h2] at h3
      exact not_prime_of_fermat h1 h3 hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_0 : ∀ k, 0 ≤ k → k < 50 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_50 : ∀ k, 50 ≤ k → k < 100 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_100 : ∀ k, 100 ≤ k → k < 150 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_150 : ∀ k, 150 ≤ k → k < 200 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_200 : ∀ k, 200 ≤ k → k < 250 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_250 : ∀ k, 250 ≤ k → k < 300 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_300 : ∀ k, 300 ≤ k → k < 350 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_350 : ∀ k, 350 ≤ k → k < 400 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_400 : ∀ k, 400 ≤ k → k < 450 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_450 : ∀ k, 450 ≤ k → k < 500 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_500 : ∀ k, 500 ≤ k → k < 550 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_550 : ∀ k, 550 ≤ k → k < 600 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_600 : ∀ k, 600 ≤ k → k < 650 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_650 : ∀ k, 650 ≤ k → k < 700 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_700 : ∀ k, 700 ≤ k → k < 750 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_750 : ∀ k, 750 ≤ k → k < 800 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_800 : ∀ k, 800 ≤ k → k < 850 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_850 : ∀ k, 850 ≤ k → k < 900 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_900 : ∀ k, 900 ≤ k → k < 950 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_950 : ∀ k, 950 ≤ k → k < 1000 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1000 : ∀ k, 1000 ≤ k → k < 1050 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1050 : ∀ k, 1050 ≤ k → k < 1100 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1100 : ∀ k, 1100 ≤ k → k < 1150 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1150 : ∀ k, 1150 ≤ k → k < 1200 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1200 : ∀ k, 1200 ≤ k → k < 1250 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1250 : ∀ k, 1250 ≤ k → k < 1300 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1300 : ∀ k, 1300 ≤ k → k < 1350 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1350 : ∀ k, 1350 ≤ k → k < 1400 → ok k = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_1400 : ∀ k, 1400 ≤ k → k < 1408 → ok k = true := by
  decide +kernel

/-- Every certificate checks: the ranges above cover `0 ≤ k < 1408`. -/
theorem all_ok : ∀ k < 1408, 0 < k → ok k = true := by
  intro k hk _
  if h0 : k < 50 then exact ok_0 k (by omega) h0 else
  if h50 : k < 100 then exact ok_50 k (by omega) h50 else
  if h100 : k < 150 then exact ok_100 k (by omega) h100 else
  if h150 : k < 200 then exact ok_150 k (by omega) h150 else
  if h200 : k < 250 then exact ok_200 k (by omega) h200 else
  if h250 : k < 300 then exact ok_250 k (by omega) h250 else
  if h300 : k < 350 then exact ok_300 k (by omega) h300 else
  if h350 : k < 400 then exact ok_350 k (by omega) h350 else
  if h400 : k < 450 then exact ok_400 k (by omega) h400 else
  if h450 : k < 500 then exact ok_450 k (by omega) h450 else
  if h500 : k < 550 then exact ok_500 k (by omega) h500 else
  if h550 : k < 600 then exact ok_550 k (by omega) h550 else
  if h600 : k < 650 then exact ok_600 k (by omega) h600 else
  if h650 : k < 700 then exact ok_650 k (by omega) h650 else
  if h700 : k < 750 then exact ok_700 k (by omega) h700 else
  if h750 : k < 800 then exact ok_750 k (by omega) h750 else
  if h800 : k < 850 then exact ok_800 k (by omega) h800 else
  if h850 : k < 900 then exact ok_850 k (by omega) h850 else
  if h900 : k < 950 then exact ok_900 k (by omega) h900 else
  if h950 : k < 1000 then exact ok_950 k (by omega) h950 else
  if h1000 : k < 1050 then exact ok_1000 k (by omega) h1000 else
  if h1050 : k < 1100 then exact ok_1050 k (by omega) h1050 else
  if h1100 : k < 1150 then exact ok_1100 k (by omega) h1100 else
  if h1150 : k < 1200 then exact ok_1150 k (by omega) h1150 else
  if h1200 : k < 1250 then exact ok_1200 k (by omega) h1200 else
  if h1250 : k < 1300 then exact ok_1250 k (by omega) h1250 else
  if h1300 : k < 1350 then exact ok_1300 k (by omega) h1300 else
  if h1350 : k < 1400 then exact ok_1350 k (by omega) h1350 else
  if h1400 : k < 1408 then exact ok_1400 k (by omega) h1400 else
  omega

theorem disproof :
    ¬ ∀ n : ℕ, 5 < n →
      ∃ k, 0 < k ∧ k < n ∧
        ∃ p : ℕ, p.Prime ∧ (p + k) ^ 2 = (k + 1) ^ (n - k).totient := by
  intro H
  obtain ⟨k, hk0, hk, p, hp, heq⟩ := H 1408 (by decide)
  exact sound k (all_ok k hk hk0) p hp heq

end OeisA234360Proof
