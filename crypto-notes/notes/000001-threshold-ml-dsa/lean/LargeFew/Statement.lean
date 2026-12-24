import LargeFew.Statement.Claims
import LargeFew.Statement.Guesses
import LargeFew.Statement.Wire.Sampled

/-! # Frazil for large groups with few signers: the statement

The setting is that of proofs/tables-large-alone.md. Read the files in this order, after Numbers, Vault, Simulator and Claims of LargeTables/Statement.

* Steps: the profile, requests, and the ideal steps with all secrets.
* Signers: the memory of helpers and signers, the gates of the ideal steps and the game.
* Claims: one use, the key-only forger, the theorem over the ideal steps and its numbers.
* Guesses: the bound on guesses at the keys of a check, as a game on values, and its figures.
* Wire/Rings, Wire/Game and Wire/Translator: the hand-off and steps 1 to 6 of Signers as messages over ideal batches, the translator to the ideal steps, and the theorem on messages.
* Wire/Sampled: the noise from a finite table, drawn at each hand-off. LargeFew/Known/Statement adds known values with a corrupt end to the messages.

Left out: Lemma 1 of proofs/tables-large-alone.md and the engine, centres from points, lists of runs, key generation and records, repairs, many keys, keys from pseudorandom
functions, bytes, panels that follow the number of helpers,
one release for each approval on messages, seeds under pads, and quantum calls. -/
