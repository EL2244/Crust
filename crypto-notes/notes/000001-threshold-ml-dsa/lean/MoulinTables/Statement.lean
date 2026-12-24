import MoulinTables.Statement.Claims
import MoulinTables.Statement.Honest
import MoulinTables.Statement.Two.Claims
import MoulinTables.Statement.Rate
import MoulinTables.Statement.Two.Honest
import MoulinTables.Statement.Two.Rate
import MoulinTables.Statement.Keys
import MoulinTables.Statement.Lattices
import MoulinTables.Statement.Wire.Translator
import MoulinTables.Statement.Wire.Honest
import MoulinTables.Statement.Quantum
import MoulinTables.Statement.Sampled
import MoulinTables.Statement.Engine.Gates
import MoulinTables.Statement.Two.Wire.Translator
import MoulinTables.Statement.Two.Wire.Honest
import MoulinTables.Statement.Two.Wire.Sampled
import MoulinTables.Statement.Engine.Deployed
import MoulinTables.Statement.Engine.Joined
import MoulinTables.Statement.Two.Engine.Deployed
import MoulinTables.Statement.Engine.Solvers
import MoulinTables.Statement.Engine.Layered
import MoulinTables.Statement.Two.Engine.Layered
import MoulinTables.Statement.Engine.Digested
import MoulinTables.Statement.Two.Engine.Digested
import MoulinTables.Statement.Two.Engine.Work
import MoulinTables.Statement.Retried
import MoulinTables.Statement.Published

/-! # Frazil: Moulin's test on tables from seeds

The text is proofs/frazil.md. The files are read in this order.

* `Numbers`: rows, tables, the coin, and the kit and the verdict in three rounds.
* `Test`: the claims on these.
* `Vault`: the profile, and the ideal steps with all secrets.
* `Signers`: marks, lists, the gates of the ideal steps and the game.
* `Simulator`: the simulator and the key-only forger.
* `Claims`: one use, fresh points, the theorem and its numbers.
* `Honest`: honest runs sign, also on reclaimed items.
* `Two/Numbers`, `Two/Game` and `Two/Claims`: the form in two rounds.
* `Rate`: how often one attempt passes, beside the count of hints.
* `Two/Honest` and `Two/Rate`: honest runs in two rounds, and how often one attempt passes.
* `Keys`: many keys, each with a form and a profile of its own.
* `Lattices`: the step from key-only forgery to the lattice problems.
* `Wire/Rings`, `Wire/Game` and `Wire/Translator`: the messages in three rounds. `Wire/Honest`: honest runs on messages sign.
* `Quantum`: quantum calls of the hash, in both forms, for one key and for many.
* `KeyValues` and `Sampled`: the arithmetic of key generation, noise from chains, and the joined bounds.
* `Engine/Gates`, `Frame`, `Program`, `Game`, `Translator` and `Deployed`: a batch as a program of the engine on seeds, and the bound from the messages of
  batches. `Engine/Joined` adds the chains and the masked values of key generation.
* `Two/Wire/Rings`, `Game` and `Translator`: the messages in two rounds. `Two/Wire/Honest`: honest runs on these messages.
  `Two/Wire/Sampled` adds the chains and the masked values of key generation.
* `Two/Engine/Gates`, `Frame`, `Program`, `Game`, `Translator`, `Joined` and `Deployed`: the batch in two rounds on the engine, and the bound from its messages.
* `Engine/Opened`: known streams under `F` as an oracle. `Engine/Specified` and `Two/Engine/Specified`: both forms on the set-up and the engine as specified.
* `Engine/Layered` and `Two/Engine/Layered`: Commit and the steps after the message on keys.
* `Engine/Forest`, `Engine/Digested` and `Two/Engine/Digested`: digests, chain values and keys from the hash.
* `Engine/Solvers`: the calls of the solvers in the terms of the set-up, and its other terms in numbers.
* `Fine`, `Two/Fine` and `FineKeys`: the calls of the key-only forger, counted by signing moves. `Engine/Whole` and `Two/Engine/Whole`: the bound on digests in one claim. `Engine/Work` and `Two/Engine/Work`: the bounds for up to `2^208` calls.
* `Engine/Family`: the game with seeds on one family.
* `Published`: the step to the published form of SelfTargetMSIS. `Retried`: a key that is drawn until it passes its test.
* `Alone`: the far end on row 3s of proofs/frazil-alone.md.

The *vault* holds the secrets and the *book* the marks. A *cover* and a *face* are what the adversary knows of a nonce and of a kit, and the *lead* is `Λ'/L`. -/
