import Ml87.Glaze.Centred.Tops.Core.Main
import Ml87.Glaze.Centred.Tops.Pool.Main
import Ml87.Glaze.Centred.Tops.Argument.Main
import Ml87.Glaze.Centred.Tops.Figures.Main
import Ml87.Glaze.Centred.Tops.Engine.Main
import Ml87.Glaze.Centred.Tops.Seeded.Main
import Ml87.Glaze.Centred.Tops.Honest.Main
import Ml87.Glaze.Centred.Tops.Heavy.Main
import Ml87.Glaze.Centred.Tops.Fixed.Main
import Ml87.Glaze.Centred.Tops.Grid.Main
import Ml87.Glaze.Centred.Tops.Whole.Main
import Ml87.Glaze.Centred.Statement
import Ml87.Glaze.Centred.Proof.Check.Main
import Ml87.Glaze.Centred.Proof.Files.Main
import Ml87.Glaze.Centred.Proof.Names.Main
import Ml87.Glaze.Centred.Proof.Redrawn.Main
import Ml87.Glaze.Centred.Proof.Dealt.Main
import Ml87.Glaze.Centred.Proof.Service.Main
import Ml87.Glaze.Centred.Proof.Shifted.Main
import Ml87.Glaze.Centred.Proof.Engined.Main
import Ml87.Glaze.Centred.Proof.Runs.Main
import Ml87.Glaze.Centred.Proof.Runs.SignsFrom
import Ml87.Glaze.Centred.Proof.Runs.SignsAfter
import Ml87.Glaze.Centred.Proof.Seeds.Main
import Ml87.Glaze.Centred.Proof.Check.Coined
import Ml87.Glaze.Centred.Proof.Runs.Seeded
import Ml87.Glaze.Centred.Proof.Joined.Main
import Ml87.Glaze.Centred.Witness.NoDeal
import Ml87.Glaze.Centred.Witness.Unsigned
-- A copy of `Glaze.Centred.Main` at the constants of ML-DSA-87.
/-! # Glaze with the centred row and key generation in five rounds, at ML-DSA-87

Theorem N of proofs/glaze-centred.md on the 14 rows for ML-DSA-87, and the theorem of proofs/glaze-keygen.md on the 11 of them with `T < N`. `Statement.lean` gives the order of reading. The folder is a copy of
`Glaze/Centred` with its namespaces, so no module may import both a copy and its source. Modules of `Ml87/Glaze` that read no row are imported as they are, and `Common` holds lemmas that their copies leave out.
The step to the grid is that of `Ml87/Glaze`. The theorems below, those under `Tops` and those in `Proof/Shifted/Main` are claimed.

| | `Glaze/Centred` | this folder |
|-|-|-|
| matrix; `τ`; `ω`; bytes of `c~` | 6 by 5; 49; 55; 48 | 8 by 7; 60; 75; 64 |
| rows; centred rows; rows with `T = N` | 36; 21; 9 | 14; 7; 3 |
| deviations of the part of the key that `T - 1` parties lack, given all estimates | 7.2 and 1.475 | 1 and 0.663, or 1 and 1 |
| price of the step to the grid on an advantage `x` | `(1 + 2⁻¹⁶) x` | `(e^d x)^(1 - 2⁻¹⁴)` with `d = 2^-7.5`, at most 0.02 bit |
| fresh inputs; bad matrices; term beside the bound on Rate | `2⁻⁵⁰⁰⁰`; `2⁻²¹⁹`; `2⁻³⁴⁰` | `2⁻⁷⁰⁰⁰`; `2⁻²⁹⁰`; `2⁻⁴⁶⁸` |
| divergence of the integer draw; precision of the programs | `2^-81.4`; `2^-44.2` | `2^-81.7`; `2^-44.4` |
| `2⁷² (Z - 1)`; a failed honest proof; factor on the lattice terms | 0.274; `2⁻¹⁶⁵`; `2^0.48 R`, and `2^0.585 R` with the programs | 0.23; `2⁻¹⁶⁹`; `2^0.41 R`, and `2^0.5 R` with the programs |

**Limits.** Those of `Ml87/Glaze/Main` on the end problems, the argument, the engine and the programs hold here too. No security level is claimed: "at ML-DSA-87" names the verifier and the format alone.

* **The bounds do not reach category 5.** The secret of MLWE is the part of the key that `T - 1` parties lack, given all estimates. It is narrower than a key of ML-DSA-87 (1.41 on both parts), so the instance is not
  the standard's. The argument costs `Q/2^191.8` for `Q` calls, and the check of links and the engine cost `2^-130.7` for each first step of a pool and each run. The factor on the lattice terms is read from `2⁻¹⁹²` up.
* **The end problems.** MLWE has the widths of the key at `T = N`. At `T < N` it lies on a grid near them, which is an assumption of its own, and the end at real errors adds no security. SelfTargetMSIS calls the hash twice.
  `JointTest/Statement/Published` joins its solvers to the published form, at a price that is in no bound. SampleInBall reads at most 256 bytes, and `ReadsOn` takes `Dealt.inNumbers` to code that reads on. All calls are classical, and corruption is static.
* **The win under a dealt or shifted key** is that of `Common/Threshold`: a command to move the key, which the parties refuse, makes it count as lost (one command to one honest party is enough, with no corrupt
  party), and no forgery counts after it. The games of key generation have a win of their own and are free of this.
* **No rate.** No claim bounds the chance that a key passes KeyCheck, that a file passes Rate, or that a signature passes the format. `R ≤ 2` for a dealt key is a premise, and no list is shown to meet it. No claim shows a file that centres, since none
  bounds the lengths of a reduced basis. The honest runs have a positive chance alone, at exact draws, on a constant hash and by an attempt that the shares of another key pass too, and they need no gain from the file. The one file that they let pass Rate is true for no matrix, and no true file is shown to pass it. Their primitives never
  fail, so neither ML-KEM-1024 nor ML-DSA with a cap on its passes is an instance. No run signs on a plain row with names, with the programs, or under a generated key with the coins from the engine. A true file has no bound on its rows, so one file that reads no key but in Mu can be true for each matrix.
* **The figures beside those of proofs/glaze-centred.md and proofs/glaze-keygen.md.** The loss on the lattice terms is 0.5 bit beside `log₂ R`, for all lists
  and for up to 25 honest members, and at `T < N` the step to the grid adds up to 0.02 bit. With the factor 1.0003 and the term `2⁻¹⁹⁹` this is under 0.54 bit
  in all, read at `2⁻¹⁹²` or more. Theorem N has under 0.5 bit for `T - 1` corrupt parties, and under 0.46 bit on a list of centred rows, which no printed bound
  here gives. The terms
  that are no advantages sum to `2⁻⁶³` at `2¹²⁸` calls, or under key generation, beside the failed decapsulations of the KEM, to `R/2⁶³`, where the network can
  raise `R` to `R₀ = 2²⁰`: the bound then reads `2⁻⁴³` and under 20.54 bits. At the cap of `2¹⁸⁰` calls the argument alone costs `2^-11.8` under a dealt key. Under key generation it costs `R` times as much, so at `R = 2²⁰` it passes 1 from `2¹⁷²` calls after all simulators on, which `2¹⁴¹` moves make (`Keys.voidPast` in `Reach/Main`). The hash terms of
  key generation are
  `(10 + R) Q/2²⁵⁶ + 16 Q²/2⁵¹²` for `Q = q + 2^(N + 3) (qM + 1)`. Values from one secret cost `(q + 3 qM + N + 1)²/2⁵¹²`, where proofs/glaze-keygen.md counts
  runs. Terms for signatures and the KEM count all honest parties, where that file counts `N - T + 1`. A wrap has the chance `2⁻²¹²` on all rows, where Table 3
  of proofs/glaze-centred.md has `2⁻³³⁷` or less on the centred rows. One figure lies below those of that table: 0.23 against up to 0.236. The engine refuses chains over
  22 bits, where the specification allows 23. The rows need at most 20.
* **Work is not counted.** A solver draws about `2³³` entries for a call of the engine's oracle `G`, a deal for a call under a seed of the dealer, and up to `2²¹` values for a call of `pad`. The yardstick of `2¹⁹²` steps matches the floor `2⁻¹⁹²` under the lattice advantages, as at ML-DSA-65, whose engine and argument serve here too. The printed bounds have higher floors (`Game/Statement/Whole`). It names no level. On it the lattice terms have content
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
* **Ideal under key generation.** One description, whose class, list and sets are fixed before the honest keys are drawn. Identity signatures and the KEM call no oracle. An identity key and the group key are both
  keys of ML-DSA-87, and proofs/glaze-keygen.md, with the proof of Corollary 3 in proofs/glaze.md, lets identity signatures call the verifier's hash at the same
  lengths. This step is in no claim, and no count of hash calls holds these calls. Pieces, noises and masks are exact draws that never fail.
  A party loads a name once. One reference string serves the engine under all keys, so the theorem is a variant with the engine's terms outside `R`. Under both kinds of key: the term for the engine's hash reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them; `Game/Bytes` bounds it by a collision on bytes for a network that speaks in form, and no claim writes out the specified bytes.
* **Steps of proofs/glaze.md, proofs/glaze-centred.md and proofs/glaze-keygen.md with no claim here.** Lemma F and lemma N3 (d); the bounds on the pick in N2
  (d), for which the loop's share of 1/1,025 stands; N5 (b)
  and N5 (a) for many files; N6 (a), the margin at the roots in N6 (b) and the widths of words in N6 (c);
  lemma D, but for the size of rests; the samplers of the key and their failed draws (lemma 11 (a), under a dealt key too); lemma G′ (g) and (h); several descriptions; Corollary 2 (a) of proofs/glaze.md at `T = N`; the hedge of signing (Corollary 4 there), with the own key, the caller's bytes and the tests of pair keys; a dealer that deals again
  for a good file; orders other than 5,975, and advantages under `2⁻¹⁹²` in the printed bounds; the argument at 228 bits. So both theorems are variants of those in these files.
* **Controls.** They cover approval, the threshold and the check of the MACs under a dealt key; a file of another key, a late file and a missed width, as facts on offsets and draws with no forgery; and the own place in (G6), the
  openings in (G7) and the signatures. The controls on (G6) and (G7) take primitives that never fail, which the specified ones do not meet; `Runs.lastingMet` in `Reach/Main` meets the premise with ML-DSA-87 whose signer answers on the nonce 0 at its cap (which shows the key), and hashed Diffie–Hellman; their rate is shown positive only. Two controls run in the games on real messages: a dealer with no deal, and signatures that always pass. None covers (G3), (G4), the masks, the steering name in toss and request, values that were tested at another row, or `T` parties under a generated key.
  None shows in a game with parties that the window or the proofs are needed: the controls under `Tops/Untested` of `Ml87/Glaze` are not copied, and the one control on the test is a toy on attempts.

No claim is tied to the code. -/
namespace Ml87.Glaze.Centred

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

end Ml87.Glaze.Centred
