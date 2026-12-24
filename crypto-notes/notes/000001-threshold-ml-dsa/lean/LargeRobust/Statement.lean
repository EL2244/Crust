import LargeRobust.Statement.Claims
import LargeRobust.Statement.Blame
import LargeRobust.Statement.Wire.Translator

/-! # Robust Frazil for large groups: the statement

The protocol and its proof are in proofs/tables-large-robust.md. Read the files in this order, after Numbers, Vault, Signers, Simulator and Claims of
LargeTables/Statement and Points of SeedEngine/Statement.

* Steps: the secrets, the code of honest holders after the message with burns, votes and bare points, and the game.
* Claims: the claims on burns, votes and releases (Lemma 3 of that file), the key-only forger, and the bound.
* Wire/Game and Wire/Translator: the steps after the message as messages, over ideal batches and an ideal Commit, and the translator from these messages to the
  game of Steps (the simulator of Lemma 4 there, after Commit).
* Blame: the gate, complaints, the locks, decoding and figures.

Left out: batches with stand-ins, the run for u, audits and replays, Commit on messages, subkeys as such, the terms that Claims and Wire/Translator name (among
them terms that Theorem 5 there adds), the
honest coordinator and progress (Theorem 6 there) as a whole,
panels that follow the number of preparers, certificates for views, key generation, repairs, many keys, bytes and quantum calls. -/
