import Pingo.Ramp.Statement.Written

/-! # Pingo: dealt keys on a ramp and on a covering

The dealer of a ramp key, Lemma 2 on the hidden sum and the first claims on forgery are in `Pingo/Statement/Ramp` and
`Statement/Continuous`. This folder adds four files.
* `Embeds`: claim K7 on a ramp for each game, from MLWE with continuous errors.
* `Table`: the printed columns, rests in integers, and the key check as a program.
* `Cover`: the two rows on a covering.
* `Written`: the figures with the tilted draw as a loop. The claims on forgery in `Table` and `Cover` take this draw as one step
  and count forgery at approval.

**Limits.** Those of `Pingo/Statement` apply.
* Key generation, with its seeds, commitments and samplers (claims K1 to K3, K6, K8 and K9), is not modelled. The claims on forgery have
  a dealer, so none has a key with a shift or offsets from corrupt parties, and K4 is stated for a dealer alone.
* MLWE with continuous errors (`mlweC`, `A x + e` against `u + e`) is taken at the widths 7.2 and 1.475. It is the only end of `Embeds` and of the claims
  on forgery on a ramp in this folder. Up to the chance of an invertible matrix it is MLWE with a rounded secret (`Witness/Reader`). No claim relates it to
  ML-DSA-65's instance or to integer errors.
* `R` is one over the chance that one deal passes. The `R` of proofs/pingo-keys.md counts the runs of key generation. On a ramp with the test of Shape it is
  at most 1.131 (`CheckedRated`). On a covering no claim or witness sizes it, so no figure is shown to be below one there. The claims on
  any covering hold on all rows, where most rests are too long to pass.
* Nothing is claimed above `f` corrupt parties. By the specification any 12 stores at 13 of 19 and any 15 at 17 of 25 give a key on a
  ramp, and a key on a covering gives way at once. The specification builds keys on a ramp alone.
* The term `2^-91.6` belongs to the caps and does not shrink for a smaller adversary.
* The reductions draw and add all pieces and estimates of a deal, and no count holds this work. By hand, on the largest row a deal has
  about `2^32` values and takes `2^39` additions, and each new active set takes `2^35` more. -/
