import HelpersCores.Wire.Statement.Game
/-! # Outside helpers on cores, on messages: the statements

This folder follows proofs/stored-value-cores.md. The game of `HelpersCores.Statement` gets helpers, points, shares, rows, pads, seeds, subkeys and locks.

* `Statement.Layer`: rows, padded messages and seeds over any finite group, and their form with no key.
* `Statement.Game`: the messages of the hand-off and of steps 1 to 4, the reduction, and Theorem 1 there less `δ_sym`. -/
