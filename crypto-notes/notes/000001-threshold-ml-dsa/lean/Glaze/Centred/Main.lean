import Glaze.Centred.Tops.Core.Main
import Glaze.Centred.Tops.Pool.Main
import Glaze.Centred.Tops.Argument.Main
import Glaze.Centred.Tops.Figures.Main
import Glaze.Centred.Tops.Engine.Main
import Glaze.Centred.Tops.Seeded.Main
import Glaze.Centred.Tops.Honest.Main
import Glaze.Centred.Tops.Heavy.Main
import Glaze.Centred.Tops.Fixed.Main
import Glaze.Centred.Tops.Grid.Main
import Glaze.Centred.Tops.Whole.Main
import Glaze.Centred.Statement
import Glaze.Centred.Proof.Check.Main
import Glaze.Centred.Proof.Files.Main
import Glaze.Centred.Proof.Names.Main
import Glaze.Centred.Proof.Redrawn.Main
import Glaze.Centred.Proof.Dealt.Main
import Glaze.Centred.Proof.Service.Main
import Glaze.Centred.Proof.Shifted.Main
import Glaze.Centred.Proof.Engined.Main
import Glaze.Centred.Proof.Runs.Main
import Glaze.Centred.Proof.Runs.SignsFrom
import Glaze.Centred.Proof.Runs.SignsAfter
import Glaze.Centred.Proof.Seeds.Main
import Glaze.Centred.Proof.Check.Coined
import Glaze.Centred.Proof.Runs.Seeded
import Glaze.Centred.Proof.Joined.Main
import Glaze.Centred.Witness.NoDeal
import Glaze.Centred.Witness.Unsigned
/-! # Glaze with the centred row and key generation in five rounds, at ML-DSA-65

Theorem N of proofs/glaze-centred.md on the 36 rows for ML-DSA-65, and the theorem of proofs/glaze-keygen.md on the 27 of them with `T < N`. `Statement.lean` gives the order of reading. The folders `Game`,
`JointTest`, `Pingo` and `Tops` are copies of `Glaze/Finer` with their namespaces, so no module may import both a copy and its source. Modules there that read no row are imported as they are.
`Statement` and `Proof` are new. The theorems below, those under `Tops` and those in `Proof/Shifted/Main` are claimed.

| | `Glaze/Finer` | this folder |
|-|-|-|
| rows; rows with `T = N` | 7; none | 36; 9 |
| rows under one key | one | each list of sets and rows, with an order for each pool |
| cells; widths of the nonce; offsets | 11 bits; two; fixed | 11 or 10 bits; three; from any file, on row 0 of the opened sum |
| key check | over the reals | the integer program of the specification |
| key generation | eight signed steps | five rounds, from one secret, joined with the programs of the signers |
| `2⁷² (Z - 1)`; a failed honest proof; factor on the lattice terms | 0.243; `2⁻¹⁶⁹`; `2^0.43 R` | 0.274 (0.24 on centred rows); `2⁻¹⁶⁵`; `2^0.48 R`, and `2^0.585 R` with the programs |

**Limits.** Those of `Glaze/Finer/Main` hold where the model is the same. No security level is claimed: "at ML-DSA-65" names the verifier and the format alone.

* **The end problems.** MLWE has the deviations 7.2 and 1.475 at `T = N`, and lies on a grid near them at `T < N`. Neither is the instance of ML-DSA-65. SelfTargetMSIS calls the hash twice, and the price of the step to
  its published form is in no bound. All calls are classical, and corruption is static.
* **The win under a dealt or shifted key** is that of `Common/Threshold`: a command to move the key, which the parties refuse, makes it count as lost (one command to one honest party is enough, with no corrupt
  party), and no forgery counts after it. The games of key generation have a win of their own and are free of this.
* **No rate.** No claim bounds the chance that a key passes KeyCheck, that a file passes Rate, or that a signature passes the format. `R ≤ 2` for a dealt key is a premise, and no list is shown to meet it. No claim shows a file that centres, since none
  bounds the lengths of a reduced basis. The honest runs have a positive chance alone, at exact draws, on a constant hash and by an attempt that the shares of another key pass too, and they need no gain from the file. The one file that they let pass Rate is true for no matrix, and no true file is shown to pass it. Their primitives never
  fail, so neither ML-KEM-1024 nor ML-DSA with a cap on its passes is an instance. No run signs on a plain row with names, with the programs, or under a generated key with the coins from the engine. A true file has no bound on its rows, so one file that reads no key but in Mu can be true for each matrix.
* **The figures beside those of proofs/glaze-centred.md and proofs/glaze-keygen.md.** The loss on the lattice terms is 0.585 bit beside `log₂ R`, for all lists
  and for up to 25 honest members, where the first file has under 0.5 bit for `T - 1` corrupt parties. No bound here gives that figure at `T < N`. The terms
  that are no advantages sum to `2⁻⁶³` at `2¹²⁸` calls, or under key generation, beside the failed decapsulations of the KEM, to `R/2⁶³`, where the network can
  raise `R` to `R₀ = 2²⁰`: the bound then reads `2⁻⁴³` and 20.6 bits. The argument's term, the calls after all simulators over `2^191.8`, stands inside `R` there, so at `R = 2²⁰` it passes 1 from `2¹⁷²` such calls on, which `2¹⁴¹` moves make, under the cap of `2¹⁸⁰` (`Keys.voidPast` in `Reach/Main`). The hash terms of key generation are
  `(10 + R) Q/2²⁵⁶ + 16 Q²/2⁵¹²` for `Q = q + 2^(N + 3) (qM + 1)`. Values from one secret cost `(q + 3 qM + N + 1)²/2⁵¹²`, where the second file counts runs.
  Terms for signatures and the KEM count all honest parties, where the second file counts `N - T + 1`. A wrap has the chance `2⁻²¹²` on all rows, where the first file has `2⁻¹⁹²` on row 12.
* **Work is not counted.** A solver draws about `2³³` entries for a call of the engine's oracle `G`, a deal for a call under a seed of the dealer, and up to `2²¹` values for a call of `pad`. On a yardstick of `2¹⁹²` steps the lattice terms have content
  only under about `2¹⁵⁹`, `2¹⁵⁰` and `2¹⁶³` such calls, less `log₂ R` bits, and the `2⁷²` advantages of the engine under about `2⁸⁷`, `2⁷⁸` and `2⁹¹` such calls or `2¹²⁰` steps of the adversary. The caps of `2¹⁸⁰` are larger, and the `2¹²⁸` calls of the figures are larger than the engine's counts, so the figures rest on a higher price of the engine's problems. At 319 bits, the least estimate of security/margins.md for them (outside the estimator's fits), its linear rule puts their sum at `2⁻¹¹⁹` for `2¹²⁸` steps, at `2⁻⁸⁶`, `2⁻⁷⁷` and `2⁻⁹⁰` for `2¹²⁸` such calls, and at `2⁻³⁴` for `2¹⁸⁰` calls of `G`, where it passes `2⁻⁶³` from `2¹⁵¹` calls on. From which count on these terms
  lead the others depends on the cost of the problems, which no claim gives. It runs 4,096 steerings for an install, the cut of the dealer, and under key generation `R` deals with all their checks.
  The solvers draw exactly on real numbers. The draws inside the sampler of heavy draws are named and have no program (`Game/Statement/Heavy`), and the map to
  the grid has no cap on its trials. In `Closed` and `InNumbers` the pick loop stops after `2¹⁶ - 2` rounds and the sampler of heavy draws after `2¹⁹`, and the
  bounds pay for both caps.
* **Ideal under a dealt key.** Hashes are random oracles on typed inputs. The dealer is trusted and hands out pieces and estimates, where the specification
  hands out entries. At `T < N` each row is taken with unrounded variances and with those of the specification's deal, which are multiples of `2⁻¹⁶`. The
  engine's reference string, escrow matrices, channel keys
  and names of pools are drawn apart from the key, and a pair has a channel key for each order of a pool. Words of the programs are uniform, counts of tries stay hidden, the starting values of the Newton steps are a premise,
  and the argument is at 192 bits, with an honest proof of work that stops after `2²⁰` tries, where the code has no cap.
* **Ideal under key generation.** One description, whose class, list and sets are fixed before the honest keys are drawn. Identity signatures and the KEM call no oracle. Pieces, noises and masks are exact draws that never fail.
  A party loads a name once. One reference string serves the engine under all keys, so the theorem is a variant with the engine's terms outside `R`. Under both kinds of key: the term for the engine's hash reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them; `Game/Bytes` bounds it by a collision on bytes for a network that speaks in form, and no claim writes out the specified bytes.
* **Steps of proofs/glaze.md, proofs/glaze-centred.md and proofs/glaze-keygen.md with no claim here.** Lemma F and lemma N3 (d); the bounds on the pick in N2
  (d), for which the loop's share of 1/1,025 stands; N5 (b)
  and N5 (a) for many files; N6 (a), the margin at the roots in N6 (b) and the widths of words in N6 (c);
  lemma D, but for the size of rests; the samplers of the key and their failed draws (lemma 11 (a), under a dealt key too); lemma G′ (g) and (h); several descriptions; Corollary 2 (a) of proofs/glaze.md at `T = N`; the hedge of signing (Corollary 4 there), with the own key, the caller's bytes and the tests of pair keys; a dealer that deals again
  for a good file; orders other than 5,975, and advantages under `2⁻¹⁹²` in the printed bounds; the argument at 228 bits. So both theorems are variants of
  Theorem N of proofs/glaze-centred.md and of the theorem of proofs/glaze-keygen.md.
* **Controls.** They cover approval, the threshold and the check of the MACs under a dealt key; approval and the counts of moves under a generated key (`Keys.approvalCounts` and `Keys.approvalOnMessages` in `AllRuns/Main`); a file of another key, a late file and a missed width, as facts on offsets and draws with no forgery; and the own place in (G6), the
  openings in (G7) and the signatures. The controls on (G6) and (G7) take primitives that never fail, which the specified ones do not meet; `Runs.lastingMet` in `Reach/Main` meets the premise with ML-DSA-65 whose signer answers on the nonce 0 at its cap (which shows the key), and hashed Diffie–Hellman; their rate is shown positive only. Three controls run in the games on real messages: a dealer with no deal, signatures that always pass, and approval under a generated key, in `onMessages`, `closed` and `inNumbers` for a network that never calls the engine. None covers (G3), (G4), the masks, the steering name in toss and request, values that were tested at another row, or `T` parties under a generated key.
  None shows in a game with parties that the window or the proofs are needed: the controls in `Glaze/Game/Witness/Untested` are not copied, and the one control on the test is a toy on attempts.

`Refine.Glaze.Named.checking` shows that the `keyCheck` of this folder gives the verdict and kappa of the text tied to the crate, and `Named.besideCode` joins the parts of a signer; no bound carries to the code. -/
namespace Glaze.Centred

theorem List.checkSound : _root_.Glaze.Game.Centred.CheckSound := _root_.Glaze.Game.Centred.checkSound
theorem List.checkShort : _root_.Glaze.Game.Centred.CheckShort := _root_.Glaze.Game.Centred.checkShort
theorem List.listSound : _root_.Glaze.Game.Centred.ListSound := _root_.Glaze.Game.Centred.listSound
theorem List.weightsServe : _root_.Glaze.Game.Centred.WeightsServe := _root_.Glaze.Game.Centred.weightsServe
theorem List.tableFits : _root_.Glaze.Game.Centred.TableFits := _root_.Glaze.Game.Centred.tableFits
theorem List.rowsMeet : _root_.Glaze.Game.Centred.RowsMeet := _root_.Glaze.Game.Centred.rowsMeet
theorem List.checkDecides : _root_.Glaze.Game.Centred.CheckDecides := _root_.Glaze.Game.Centred.checkDecides
theorem Names.cost : _root_.Glaze.Game.Named.Names := _root_.Glaze.Game.Named.names
theorem Names.costShifted : _root_.Glaze.Game.Generated.NamesShifted := _root_.Glaze.Game.Generated.namesShifted
theorem Dealt.seeds : _root_.Glaze.Game.Dealt.Seeds := _root_.Glaze.Game.Dealt.Main.seeds
theorem Dealt.overCoins : _root_.Glaze.Game.Dealt.OverCoins := _root_.Glaze.Game.Dealt.Main.overCoins
theorem Dealt.onMessages : _root_.Glaze.Game.Dealt.OnMessages := _root_.Glaze.Game.Dealt.Main.onMessages
theorem Dealt.closed : _root_.Glaze.Game.Dealt.Closed := _root_.Glaze.Game.Dealt.Main.closed
theorem Dealt.inNumbers : _root_.Glaze.Game.Dealt.InNumbers := _root_.Glaze.Game.Dealt.Main.inNumbers
theorem Keys.redrawnShifted : _root_.Glaze.Game.Generated.RedrawnShifted := _root_.Glaze.Game.Generated.redrawnShifted
theorem Keys.served : _root_.Glaze.Game.Generated.Served := _root_.Glaze.Game.Generated.served_eq
theorem Keys.provides : _root_.Glaze.Game.Generated.Provides := _root_.Glaze.Game.Generated.provides
theorem Keys.solverCalls : _root_.Glaze.Game.Generated.SolverCalls := _root_.Glaze.Game.Generated.solverCalls
theorem Keys.allNames : _root_.Glaze.Game.Generated.AllNames := _root_.Glaze.Game.Generated.allNames
theorem Keys.engineToCoins : _root_.Glaze.Game.Generated.Engined.ToCoins := _root_.Glaze.Game.Generated.Engined.toCoins
theorem Keys.plants : _root_.Glaze.Game.Generated.Plants := _root_.Glaze.Game.Generated.plants
theorem Keys.unforged : _root_.Glaze.Game.Generated.Unforged := _root_.Glaze.Game.Generated.Main.unforged
theorem Keys.onMessages : _root_.Glaze.Game.Generated.Engined.OnMessages := _root_.Glaze.Game.Generated.Main.onMessages
theorem Keys.noClause : _root_.Glaze.Game.Generated.Engined.NoClause := _root_.Glaze.Game.Generated.Main.noClause
theorem Keys.closed : _root_.Glaze.Game.Generated.Engined.Closed := _root_.Glaze.Game.Generated.Main.closed
theorem Keys.inNumbers : _root_.Glaze.Game.Generated.Engined.InNumbers := _root_.Glaze.Game.Generated.Main.inNumbers
theorem Files.centres : _root_.Glaze.Game.Named.Centres := _root_.Glaze.Game.Named.centres
theorem Files.planes : _root_.Glaze.Game.Named.Planes := _root_.Glaze.Game.Named.planes
theorem Files.trueExists : _root_.Glaze.Game.Named.TrueExists := _root_.Glaze.Game.Named.trueExists
theorem Files.anotherKey : _root_.Glaze.Game.Named.AnotherKey := _root_.Glaze.Game.Named.anotherKey
theorem Files.lateFile : _root_.Glaze.Game.Named.LateFile := _root_.Glaze.Game.Named.lateFile
theorem Files.fewOffsets : _root_.Glaze.Game.Named.FewOffsets := _root_.Glaze.Game.Named.fewOffsets
theorem Files.testBounds : _root_.Glaze.Game.Named.TestBounds := _root_.Glaze.Game.Named.testBounds
theorem Runs.premisesMet : _root_.Glaze.Game.Generated.PremisesMet := _root_.Glaze.Game.Generated.premisesMet
theorem Runs.completes : _root_.Glaze.Game.Generated.Completes := _root_.Glaze.Game.Generated.completes
theorem Runs.sharesAdd : _root_.Glaze.Game.Generated.SharesAdd := _root_.Glaze.Game.Generated.sharesAdd
theorem Runs.imagesFit : _root_.Glaze.Game.Generated.ImagesFit := _root_.Glaze.Game.Generated.imagesFit
theorem Runs.needsOwnPlace : _root_.Glaze.Game.Generated.NeedsOwnPlace := _root_.Glaze.Game.Generated.needsOwnPlace
theorem Runs.needsBinding : _root_.Glaze.Game.Generated.NeedsBinding := _root_.Glaze.Game.Generated.needsBinding
theorem Runs.needsSignatures : _root_.Glaze.Game.Generated.NeedsSignatures := _root_.Glaze.Game.Generated.needsSignatures
theorem Runs.signsDealt : _root_.Glaze.Game.Generated.SignsDealt := _root_.Glaze.Game.Generated.signsDealt
theorem Runs.signsAfter : _root_.Glaze.Game.Generated.SignsAfter := _root_.Glaze.Game.Generated.signsAfter
theorem Keys.oneSecret : _root_.Glaze.Game.Generated.OneSecret := _root_.Glaze.Game.Generated.oneSecret
theorem Runs.coinedMet : _root_.Glaze.Game.Generated.CoinedMet := _root_.Glaze.Game.Generated.coinedMet
theorem Runs.signsFromSeeds : _root_.Glaze.Game.Generated.SignsFromSeeds := _root_.Glaze.Game.Generated.signsFromSeeds
theorem Dealt.noDeal : _root_.Glaze.Game.Dealt.Control.NoDeal := _root_.Glaze.Game.Dealt.Control.noDeal
theorem Keys.unsigned : _root_.Glaze.Game.Generated.Control.Unsigned := _root_.Glaze.Game.Generated.Control.unsigned

end Glaze.Centred
