import Pingo.Engine.Statement.Coin
import Pingo.Engine.Statement.Lemmas
import Pingo.Engine.Statement.Quiet
import Pingo.Engine.Statement.Honest

/-! # Pingo's engine for the coins: the statements

The labels (E1) to (E5), (D1) to (D5), Lemmas C1 to C5, Theorem C and Tables 2 and 4 are those of the proof
`proofs/pingo-coin.md`. Table 7 and the tests (N1), (N3) are those of section 6 of `specs/pingo.md`.

An order of reading:
1. `Circuit`: a circuit on bits, and the three properties that the proof uses.
2. `Check`: the levels of the check on values.
3. `Pool`: the setting, the streams, and what a signer sends on a view.
4. `Game`: the two worlds, the simulator and Theorem C for a general circuit.
5. `Coin`: the circuit for the coin, Lemma C1 and Theorem C.
6. `Lemmas`, `Honest` and `Quiet`: the lemmas on one pool, an honest run, and silence after a first pass. -/
