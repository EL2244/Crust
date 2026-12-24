import OutsideTables.Statement.Claims
import OutsideTables.Statement.Wire.Translator
import OutsideTables.Statement.Wire.Honest
import OutsideTables.Statement.Engine.Deployed
import OutsideTables.Statement.Lattices

/-! # Frazil for outside signers

The protocol and its proof stand in proofs/outside-tables.md. The files are read in this order, after those of `MoulinTables` on three rounds.

* `Steps`: the profile, and the ideal steps with all secrets.
* `Signers`: marks, lists, the gates of the ideal steps and the game.
* `Claims`: one use, the key-only forger, the theorem over the ideal steps and its numbers.
* `Wire/Rings`, `Wire/Game` and `Wire/Translator`: enrolment, the hand-off and signing as messages, over ideal batches.
* `Honest` and `Wire/Honest`: a coordinator that serves two lists, on the ideal steps and on messages.
* `Engine/Frame`, `Program`, `Game` and `Translator`: a batch as a program of the engine on seeds, and the bound from the messages of batches.
* `Sampled` and `Engine/Joined`: noise from chains and the masked values of key generation, on messages and on the engine.
* `Engine/Deployed`: layouts and readers in types that name no corrupt set.
* `Lattices`: from the end term to MLWE and SelfTargetMSIS.

Two folders beside this one have statements of their own. `Known` puts the streams with a corrupt end into the messages. `Work` counts the forger's calls by requests, gives the whole bound in one
count of work, and ends it at the published problems. -/
