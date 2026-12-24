import SeedEngine.Specified.Statement.Whole
import SeedEngine.Specified.Statement.Layer
import SeedEngine.Specified.Statement.Carry
import SeedEngine.Specified.Statement.Strings
import SeedEngine.Specified.Statement.Work
import SeedEngine.Specified.Statement.CipherSized

/-! # The engine on seeds as specified

The texts are `proofs/seed-engine.md` and `specs/seed-engine.md`. In all claims corruption is static, and all oracles have classical calls.

**A short path to the main claim, `Whole`.**
1. `Hashing` and `Streaming` fix the calls of the hash and the streams under keys.
2. `taking`, `step`, `salted` and `clocked` are the honest parties and the call for time.
3. `simulator` and `ideal` are the ideal world, over the functionality of `SeedEngine.Statement.Ideal`.
4. `Premises` says what is asked of setting, programs and streams, and `Keeps` and `Counted` count the calls of the environment.
5. `price` is the part of each bound that needs no solver.
6. `gate` and `above` put the engine on a set-up, and `goal` is the chance of a true result in the ideal world there.
7. `Setup.Setting.hedged` and `dealtFresh` are the two real set-ups. Their bounds are those of `Setup.FromFresh` and `DealtFresh`.
8. `Form` splits the keyed function into labels by use and a cipher in counter mode, at the cost of `Form.terms` and `Form.squares`.
9. `Whole` adds these up. The head of its file lists what is still no instance, and *Terms and work* there counts the terms of solvers.

`Witness.Size` and `Witness.Rich` hold two instances at the sizes of the specification, each with one small program. Their heads say what they hold and lack.

The files are read in this order.

* `Oracle`: the calls of `H'`, pages, and streams under keys.
* `Parties`: honest parties on keys, the call for time, the ideal world, the price and the theorem.
* `Layer`: the step from both worlds to the plain worlds of `SeedEngine.Statement`.
* `Dealer`: a dealer that derives all keys from fresh bytes.
* `Whole`: the join with the set-up, labels by use and long streams.
* `Carry`: the step from the ideal world of `Whole` to the plain ideal world.
* `Strings`: the samplers that read values from bytes.
* `Cipher` and `CipherSized`: the price of a cipher in counter mode by names and by the blocks that are read, with one rule for all programs or one for each.
  The figures for AES in `proofs/seed-engine.md` stay computed.
* `Work`: what the simulator reads and calls. -/
