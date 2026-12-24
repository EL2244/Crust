import Glaze.Joined.Statement.Wired
import Glaze.Joined.Statement.Refused
import Glaze.Joined.Statement.Driven
import Glaze.Joined.Statement.DriverWire
import Glaze.Joined.Statement.Ripple
import Glaze.Joined.Statement.Programmed
/-! # The joined form of Glaze on ML-DSA-65: the map of the statements

Theorem A of proofs/glaze-joined.md for the protocol of specs/glaze-joined.md, on the rows 211 to 214, for a dealt key and exact draws, and Corollary A1. The short path to the game is `Dealt`, `Names`,
`Extract`, `Pool` and `Protocol`. The layers, from the top:

* `Dealt` and `Secure`: the protocol with files, names and seeds, over an ideal session that the engine's theorem does not realize (`OverSession`, `Closed`, `InNumbers`) and on the engine (`OnEngine.Secure`, `Closed`, `InNumbers`).
* `Refused`: the same bounds, where a command to move the key counts for nothing.
* `Programmed`, `Draws` and `Fixed`: Corollary A1, where honest parties draw by programs.
* `Wired`: the bounds on the engine with real messages (`EngineWire`), for exact draws and for the programs of the code.
* `Seeds` and `Names`: the dealer's seeds, and files under steering names.
* `Extract`, `Ahead`, `Argument` and `Relation`: the argument realizes the board with real trials (lemmas A1 to A3 and J1).
* `Early` and `Engine`: the ideal session that deals at List, and the engine at the price of its theorem, give way to the session that deals at the pass (lemmas A5 and A6).
* `Whole`: the join from the board down. `Trials` makes the trials ideal (J2 and A4), `Realize` takes the pool to the check (A7), and `Session` with `Reductions` takes the sessions to the game on blocks (A8 to A10 and V).
* `Core`: the game on blocks (A9 and A12). `Terms`, `Figures`, `Ripple`, `Heavy` and `List` give its premises, the figures (A11, W1 to W3), the heavy draws and the key check.
* `Honest`, `Controls`, `Runs` and `Played`: honest runs sign with a positive chance, over the ideal session, and some rules may not be dropped. `Driver`, `Driven` and `DriverWire` have such a run on the engine and on its real messages, at exact draws. No rate is shown.

`Line`, `Steer`, `Attempt`, `Protocol`, `Pool` and `Numbers` hold the definitions that all layers share. -/
