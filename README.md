# OEIS A234360, conjecture (ii), is false: a Lean 4 proof

Zhi-Wei Sun conjectured (OEIS [A234360](https://oeis.org/A234360)) that for every `n > 5` there
is `0 < k < n` with `(k + 1)^(φ(n − k)/2) − k` prime. Formal Conjectures states the negation as
`OeisA234360.conjecture_2` (`FormalConjectures/OEIS/234360.lean`), in the form

`¬ ∀ n > 5, ∃ k, 0 < k ∧ k < n ∧ ∃ p, p.Prime ∧ (p + k)^2 = (k + 1)^φ(n − k)`.

This repository proves that statement. The counterexample `n = 1408` was reported by
T. Adamczewski ([arXiv:2608.11941](https://arxiv.org/abs/2608.11941)).

## The proof

Fix `n = 1408` and `0 < k < 1408`, and let `e = φ(1408 − k)`.

- If `e` is odd, then `e = 1` (that is, `k ≥ 1406`), and `(p + k)^2 ≥ k^2 > k + 1`.
- If `e` is even, then `(p + k)^2 = ((k + 1)^(e/2))^2` forces `p = (k + 1)^(e/2) − k`. This
  number is not prime:
  - in 1281 cases it has a recorded prime factor below `2·10^5` (`certs`);
  - in 121 cases (numbers of 466 to 1392 digits) the Fermat test fails:
    `2^(v−1) mod v ≠ 1`, computed by a verified square-and-multiply `powModF`;
  - in 3 cases it is at most 1.

`ok k` checks one case; `sound` proves that `ok k = true` rules out every prime `p`; and
`all_ok` checks all 1407 cases with a single `decide +kernel`. No `native_decide` is used.

## Repository map

- `Challenge.lean`: the statement, copied verbatim from Formal Conjectures. This is the file
  to audit.
- `Solution.lean`: the same declaration, proved.
- `A234360/Proof.lean`: certificates, checker, soundness proof and the final theorem.
- `comparator.json`: the declaration that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The Lean code was written by an AI agent (Claude Opus 5.5, in Claude Code) under the direction of
the maintainer. It has been checked by the Lean kernel and Comparator, not reviewed line by line
by a human. See `formalization.yaml`.

This project is prepared for the [Palomar registry](https://palomar-registry.org/).

## Licence

Apache License 2.0. See `LICENSE`.
