import Ml87.Glaze.Groups.Statement.Vectors
import Ml87.Glaze.Groups.Statement.Parts
import Ml87.Glaze.Groups.Statement.Draws
import Ml87.Glaze.Groups.Statement.Ripple
import Ml87.Glaze.Groups.Statement.Refused
import Ml87.Glaze.Groups.Statement.Driven
import Ml87.Glaze.Groups.Statement.Programmed
import Ml87.Glaze.Groups.Statement.Wired
import Ml87.Glaze.Groups.Statement.DriverWire
/-! # Glaze, joined, on small groups: the map of the statements

Theorem H of proofs/glaze-groups.md for the dealer of specs/glaze-groups.md, on the rows 140 to 149 and, with a check ahead, on the rows 151 and 153 of
proofs/glaze-finished-coins.md and the rows 161 to 167 of code/calc/variants/_groups_tail.py.

**Files to read.** A reader of `Ml87/Glaze/Joined` needs these alone.
* `Key`: classes, windows, copies, parts, weights, rests, shares modulo `p'`, the deal, and what the proof hands out.
* `Hidden`: Lemmas H1 to H3 with G2 and G3, the figures on the key, the reduction to MLWE with continuous errors, and the end.
* `Seeds`: the dealer on seeds, and its reduction. `Vectors`: the variances and weights of the crate. `Parts`: one step of Lemma G2 (a), apart.
* `Line`, `List` and `Figures` have the table, the list with its tests, and the derived numbers.

**Copies.** All other files are those of `Ml87/Glaze/Joined/Statement`, with `u₀` read as zero, no cut and one form of the dealer. `Controls` forms the key from
`T` stores, `Heavy` caps the tilt of the solver's sampler, and `Steer`, `Core` and `Pruned`
are imported from there. The short path to the game is `Dealt`, `Names`, `Extract`, `Pool`, `Protocol` and `Key`. -/
