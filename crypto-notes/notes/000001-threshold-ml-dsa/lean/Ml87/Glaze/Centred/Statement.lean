import Ml87.Glaze.Centred.Statement.Runs
import Ml87.Glaze.Centred.Statement.Files
import Ml87.Glaze.Centred.Statement.Seeds
import Ml87.Glaze.Centred.Statement.Linked
import Ml87.Glaze.Centred.Statement.SeededRun
-- A copy of `Glaze.Centred.Statement` at the constants of ML-DSA-87.
/-! # Glaze with the centred row and key generation in five rounds, at ML-DSA-87

The model of specs/glaze-centred.md and specs/glaze-keygen.md on the 14 rows for ML-DSA-87 (11 of them have `T < N` and a key generation), and the claims of proofs/glaze-centred.md and proofs/glaze-keygen.md. Read in this order.

1. `Game/Statement/Row`, `Key` and `JointTest/Statement/Steer`: the rows, three widths of the nonce, cells of 11 or 10 bits, the file, Centre and SteerC.
2. `Game/Statement/Protocol`, `Pool`, `Argument` and `Extract`: the signing game of `Ml87/Glaze/Game`, where each pool has an *order*: its count of blocks, its row, its steering name and its file.
   `Game/Statement/Whole` has the bound when the adversary names the order of each pool, `Draws` and `Fixed` the programs of the signers, and `Engine` and `EngineWire` the coins.
3. `Statement/List`: the list, the key check in integers and the weights.
4. `Statement/Names`: parties that install files and find them by their names. `Statement/Dealt`: Theorem N.
5. `Statement/Rounds`: key generation on messages. `Seeds`: its values from one secret. `Offered` and `Keys`: the steps of its proof. `Joined`: the theorem and the bound in numbers.
   `Linked` joins the ends on the grid to MLWE with real errors.
6. `Statement/Runs`, `SeededRun` and `Files`: honest runs and controls.

`Main` lists the limits of all claims. No security level is claimed, and no claim reaches category 5. -/
