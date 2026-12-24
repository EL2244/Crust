import MoulinCores.Statement.Claims
import MoulinCores.Statement.Normal
import MoulinCores.Statement.Rate
import MoulinCores.Statement.Again
import MoulinCores.Statement.Beside
import MoulinCores.Statement.Quantum
import MoulinCores.Statement.Profiles
import MoulinCores.Statement.Sampled
import MoulinCores.Statement.KeyValues
import MoulinCores.Statement.Lift
import MoulinCores.Statement.Circuits
import MoulinCores.Statement.Wire.Translator
import MoulinCores.Statement.Wire.FirstTranslator
import MoulinCores.Statement.Joined
import MoulinCores.Statement.Engine.Numbers
import MoulinCores.Statement.Engine.Joined
import MoulinCores.Statement.Engine.Counted
import MoulinCores.Statement.Engine.Deployed
import MoulinCores.Statement.Engine.First.Translator
import MoulinCores.Statement.Wire.Built
import MoulinCores.Statement.Engine.SpecifiedSecond
import MoulinCores.Statement.Engine.SpecifiedFirst
import MoulinCores.Statement.Engine.KeyedSecond
import MoulinCores.Statement.Engine.KeyedFirst
import MoulinCores.Statement.Engine.Provided

/-! # Serac: a threshold signer with Moulin's test on cores

The text is proofs/serac.md, on section 1 of proofs/cores.md, which is best read first. The files are read in this order.

* `Numbers`: constants, the table of the nonce, the coin, the number that opens and the verdict.
* `Vault`: the profile, and the ideal steps with all secrets.
* `Signers`: the honest signers, the gates of the ideal steps and the game.
* `Rules`: the rules of use for blocks, nonces and kits, which honest signers keep.
* `Simulator`: the blind vault, the simulator and the key-only forger.
* `Test`: the claims on the table, the coin and the verdict. `Normal` gives Lemma 4 for a real normal noise, as proofs/serac.md prints it.
* `Claims`: the theorem, its numbers and many keys.
* `Honest`, `Again` and `Beside`: honest runs sign, on new items, on carried ones and beside corrupt signers that follow the steps. `Rate` says how often, at two rows.
* `Profiles`: many keys, each with a profile of its own.
* `Quantum`: quantum calls of the hash, for one key and for many.
* `Sampled` and `KeyValues`: the noise from a finite table, and the arithmetic of key generation (proofs/serac-keys.md).
* `Lift`: the engine's rule for the lift, on values (Lemma 3 of proofs/cores.md).
* `Circuits`: the gates of nonces, coins and kits, on values.
* `Wire/Rings`, `Wire/Game` and `Wire/Translator`: the messages after the message, for keys of the second kind.
* `Wire/First` and `Wire/FirstTranslator`: the same for keys of the first kind. `Wire/Built` has three forms of a build.
* `Joined`: the opened values of key generation, the chains and the messages in one bound.
* `Engine/Gates`, `Frame`, `Programs`, `Game`, `Translator` and `Numbers`: the batches as programs of the engine on seeds, and the bound from the
  messages of batches. `Engine/Joined` adds the chains and the masked values of key generation, `Engine/Counted` counts gates, and
  `Engine/Deployed` names no corrupt set in its premises.
* `Engine/First/Game` and `Engine/First/Translator`: the same for keys of the first kind.
* `Engine/Specified`, `SpecifiedSecond` and `SpecifiedFirst`: both kinds on the engine as specified, from the set-up of its keys on.
* `Engine/Keyed`, `KeyedSecond` and `KeyedFirst`: deposits and the steps after the message on keys.
* `Engine/Provided`: these four bounds for one public provision and all corrupt sets. -/
