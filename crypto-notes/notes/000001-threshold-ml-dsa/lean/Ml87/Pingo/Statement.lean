import Ml87.Pingo.Statement.Ramp
import Ml87.Pingo.Statement.LiftSize
/-! # Pingo on ML-DSA-87's verifier

These files hold the steps of proofs/pingo.md from Game 7 to the end, at the constants of ML-DSA-87, in the ideal game on attempts under one dealt key.
* `Steer`, `Rules` and `Attempts`: cells of 9 to 11 bits, steering, and the game on attempts with its simulator and the step to key-only forgery.
* `Rows`: the 28 rows, and the test on a row.
* `Design`: Pingo's draws in this game, and Games 7 to 9 on the rows (`Core`). It lists the premises and what is left out.
* `Lists` and `Stock`: teams, pairs with a triangle, seeds and turns, as in proofs/pingo-87.md, and part (a), on stock pieces and coverings.
* `Lift`, `LiftSize` and `Ramp`: the lift of a ramp key to ML-DSA-87's own MLWE, its loss in bits, and parts (b) and (c), on a ramp.
* `Base` and `Ladder`: copies of the definitions of `Pingo` and `Common/Ladder` that the claims read.

Names under `Pingo`, `Glaze`, `JointTest` and `Common` are those of the copies in `Ml87` where there is one. The claims also read `Common/Basic`, `Prog` and `Oracle`, `Ml87/Common` (the standard, distributions, the problems),
under `Ml87/Glaze` the folders `JointTest/Statement`,
`Common/KeyOnly`, `Common/Smoothing/Statement`, `Common/Lattice`, `Gauss.delta` in `Common/Tools/GaussTheta`, `ind` in `Common/Tools/Mean`, `Game/Statement/Continuous` and `Rotation`, then `Glaze/Statement` (Latent, KeyCheck, Forced), `Pingo/Coin/Statement/Rows` and
`Rime/Turns/Statement/Covers`, which read no constant of the set, and definitions in seven files named `…Spec` under `Ml87/Glaze/Pingo`: `whole`, `real`, `tail`, `Exact`, `isqrt`, `Vectors` and `KeptWords` with `vectors`. -/
