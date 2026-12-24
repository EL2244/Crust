import Glaze.Finer.Tops.Core.Main
import Glaze.Finer.Tops.Pool.Main
import Glaze.Finer.Tops.Argument.Main
import Glaze.Finer.Tops.Figures.Main
import Glaze.Finer.Tops.Engine.Main
import Glaze.Finer.Tops.Seeded.Main
import Glaze.Finer.Tops.Honest.Main
import Glaze.Finer.Tops.Heavy.Main
import Glaze.Finer.Tops.Fixed.Main
import Glaze.Finer.Tops.Grid.Main
import Glaze.Finer.Tops.Whole.Main
import Glaze.Finer.Tops.Rate.Main
import Glaze.Finer.Tops.Refusing.Main
import Glaze.Finer.Tops.Closed.Main
import Glaze.Finer.Tops.Generated.Main
import Glaze.Finer.Tops.Streams.Main
import Glaze.Finer.Tops.Parts.Main
import Glaze.Finer.Tops.Continuous.Main
import Glaze.Finer.Tops.Integer.Main
import Glaze.Finer.Tops.Signing.Main
/-! # Glaze at ML-DSA-65 with cells of 11 bits

Corollary 3 of proofs/glaze.md on the seven rows for ML-DSA-65 in its Tables 3b and 3e, for a dealt key and for key generation. The rows are 17 of 25 with 18 and 25 signers,
13 of 19 with 13 and 19, and 5 of 7 with 5, 6 and 7. All have `T < N`, and five have more signers than `T`. The files under `Tops` restate the theorems layer by layer. Nearly all other
files of this folder are copies, and the rest are further proofs and certificates. Each copy follows the module of `Glaze/Game`, `JointTest` or `Pingo` that its first comment names, by way of its twin in `Ml87/Glaze` where it has one, keeps its namespaces,
drops what these theorems do not use, and changes constants, with proofs of its own where those of the source do not carry over. So no module may import both a copy and its source.
Only the theorems under `Tops` are claimed. What lies under `Proof` serves their proofs, but for two definitions that witnesses read: `densR` (`JointTest/Proof/CosetMass`) and
`lift` (`Game/Proof/Engine/Through`). Outside this folder the claims also read `lawH` (`Moulin/Proof/Stock/Plan`, the distribution of the parties' draws), `lazyT` (`Common/OracleGames/Proof/Law`) and seven
modules of `Glaze` that are no copies: `KeyCheck`, `Latent`, `Forced`, `CombTable` and `Chain` under `Statement`, `Game/Statement/SeriesTables` and `Witness/KeyCheck`, and `Gyre/Links/Statement/Provider`. They reach over 5,400 constants. The claims are in `Game/Statement` and `JointTest/Statement`, and those of witnesses in the `Witness` folders.
`Game/Statement.lean` gives the order of reading. Matrix, verifier and SelfTargetMSIS are those of `Common`, the engine is that of `Moulin` and `MoulinUnaided`, and the sampler of nonces is
that of `Rime`. None of these is copied.

| | `Glaze/Game` | this folder |
|-|-|-|
| rows; rows with `T = N` | 12, in Table 3; 4 | 7, in Tables 3b and 3e; none |
| most parties; most holders of a piece; signers | 20; 7; `T` | 25; 9; `T' ≥ T` |
| cells | 1,024 | 2,048 |
| `B`; attempts in a block | 0.089 to 0.157; 8 to 375 | 0.0613 to 0.1515; 5 to 372 |
| `2⁷² (Z - 1)`; a failed honest proof; factor on the lattice terms | 0.274; `2⁻¹⁶⁵`; `2^0.47 R` | 0.243; `2⁻¹⁶⁹`; `2^0.43 R` |
| calls of the argument for one attempt of one party | `2¹²` | `2¹³` |
| `R` of the named dealer; of the specification's rule | 1.06 to 1.55; 1.68 to 2.61 at `T = N` | 1.001 to 1.18; no bound |
| precision of the printed programs; factor with samplers | `2^-44.25`; `2^0.56 R` | `2^-44.2`; `2^0.54 R` |

These stay as they are: the format of ML-DSA-65, the widths 7.2 and 1.475 of the hidden part of the key, the bound 44.76 for admissible challenges with the proved share 1/5,400, the smoothing bound 1,183 with the share `2⁻²¹⁹` of
bad matrices, the factor `1 + 2⁻¹⁶` for the step to the grid, the links to real and to integer errors, the losses 0.007, 0.008 and 0.011 in the rate of an attempt, the relation, the rotation, the engine, and the argument at 192 bits.

**Limits.** Those of the sources hold, and these are the ones to keep in view. No security level is claimed: "at ML-DSA-65" names the verifier and the format alone.

* **Grid MLWE is an assumption of its own.** The secret of MLWE is the part of the key that `T - 1` parties lack, given all estimates. Its deviations are near 7.2 and 1.47, where a key
  of ML-DSA-65 has 2.58 on both parts, so the instance is not the standard's. The whole key is wider: 72 and 14.7 or more (computed). The claims of `Game/Statement/ContinuousEnds`, and each
  bound for a dealt key that rises with `hardness`, also end at MLWE with real errors on both sides (`A x + e` against `u + e`), with its absolute advantage and the further factor
  `1 + 2⁻¹⁴`. That problem is an assumption of its own too. Its hardness implies that of grid MLWE (`GridLink`, `EndsLinked`, `ShiftedLinked`), so this end changes the form of the assumption and adds no
  security. Through the reduction the two advantages bound each other up to `1 + 2⁻¹⁴` and `2⁻⁹⁹`, and below `2⁻⁹⁹` only for tests that rarely accept a uniform vector
  (`Game/Statement/Decision`). With uniform reals on the other side, a test on fractions gains about `2^-56.8` (computed). `Game/Statement/Integer` and `IntegerKeys` end the bounds at
  MLWE with integer secrets of the deviations 7.15 and 1.22, at the further factor 2.15. This is not the standard's instance either, proofs/rime-variants.md
  prices it 3.8 bits under the instance at 7.2 and 1.475 (estimated), and this end too adds no security. The claims that print the whole factor on a plain sum
  of
  advantages (`FactorOverCoins`, `FactorPrinted`, `Generated.Priced` and `FactorKeys`) have no end at real or integer errors.
* **The terms beside the advantages.** The argument costs `Q/2^191.8` for `Q ≥ 2²³` calls, so no bound in print falls under `2^-168.8`, and this only at `Qr = 0`, where nothing signs. One first step of a pool gives `2^-130.7`, and
  one signature up to `2^-127.5` with `T - 1` corrupt signers, or `2⁻¹²⁶` with none (computed). The check of links costs `Qr/2^130.7` for `Qr` first
  steps of pools, and the engine as much for each run, or `2^-66.7` at `2⁶⁴` runs. Over `r` runs the engine also costs the factor `exp(r 2^-75.77)`, which is 1.0003 at `2⁶⁴` runs and `2²⁷` at
  `2⁸⁰`, and it sums up to `2^69.8` lattice advantages at `2⁶⁴` runs, or about `2⁷²` on real messages. `Qr` has no cap in `Closed`, and its term is larger than the argument's as long as
  `Q ≤ 2^61.1 Qr`. The factor on the lattice terms is read from `2⁻¹⁹²` up, so it shows only at advantages above these terms. The caps end at `2¹⁸⁰` calls, and all calls are classical.
* **SelfTargetMSIS calls the hash twice** in all bounds, as the verifier does. `Common/Ladder/Statement/OneOracle` takes it to the published form with one oracle, at the price
  `(n + 2)²/2³⁸⁴ + (n + 3)/2⁴⁰⁰` for a solver with `n` calls. This is `2⁻¹²⁸` at `2¹²⁸` calls and `2⁻²⁴` at `2¹⁸⁰` (computed). No bound in this folder includes the price.
* **Work is not counted.** At 17 of 25, as the programs are written, a deal takes `2^33.4` draws and `2^41.5` additions, and with 18 signers the dealer's check of all sets takes
  `2^54.8` additions if zero terms are skipped and rests are kept, and `2^58.6` otherwise. On the engine a solver draws about `2³³` entries for a call of `G`, which passes `2¹⁹²` steps from about
  `2¹⁵⁹` calls on. Each round of the pick loop forms the offsets anew, at about `2^35.2` additions with zero terms skipped, so up to `2^123.2` at the caps, and else `2^126.8` (computed). With a dealer that reads seeds, a solver makes a deal for one call, which passes `2¹⁹²` steps from about `2¹⁵⁰` calls on.
  `Game/Statement/Parted` has the joined bounds, for a dealt key, for solvers that draw one part for such a call. It bounds the size of this draw, and neither time nor the draws for moves.
  At the caps of `InNumbers` the term of the key, read as the solver's work over the estimate of hardness in security/margins.md, lies above the `2⁻⁶³` of that claim.
* **One size for each key.** A key serves the listed sets of `T'` signers of one row. The proof in proofs/glaze.md lets sets of several sizes sign under one
  key. At 17 of 25 no row has 17 signers: any 17
  parties hold the key, and the protocol signs with 18 or with 25. Any `T` parties can sign on two rows alone. Three rows have `T' = N`, so one absent party stops signing there.
* **Key generation multiplies these terms by `R`**, the number of views whose coins open, which the network alone raises up to the cap on runs. A call costs `R/2^191.8`, a
  first step of a pool `R/2^130.7`, and any step `R/2^161.8` (`R/2^160.8` on signatures and a KEM, `R/2^159.8` on the engine's messages). A key needs 81 honest steps at
  17 of 25, so no bound falls under `R · 2^-155.5` there (computed), or under `R · 2^-130.7` from one pool on, and at `2¹⁸⁰` calls the bounds say nothing from `R = 2¹²` on. The whole factor on the lattice advantages is
  `(1 + 2⁻⁵³) R · 2^0.431` over ideal coins, and the factor of the engine comes on top. The engine has one reference string for all keys, and its terms stand
  outside `R`, where proofs/glaze.md has
  all but those for collisions and commitments inside. Identity signatures and the KEM call no oracle, so no count of hash calls holds their calls of SHAKE256. No claim joins key generation to samplers (Corollary 1 beside Corollary 2 (b) of the proof), here or in the sources. No claim joins the bound on the engine to its factor and its figure. No rate of signing is shown under a generated key. The solvers draw `R` deals at
  the start and run the key checks of all keys, at `2^50.2` additions for one verdict if zero terms are skipped, and else `2^53.9`.
* **Figures above those of proofs/glaze.md.** It has `2⁻¹⁷⁵` for a failed honest proof (`2⁻¹⁸⁵` at 5 of 7) beside `2^-169.9` for a rotation far from Haar,
  `exp(2^-49.4)` for the step to the grid on the larger rows, `2^-82.0` for the divergence of the sampler's draw at 5 of 7 (`2^-81.7` here),
  estimated rates of failed keys that put `R` under 1.01, and hash terms of key generation whose factors come to 683 and 1 at 25 parties (5,200 and 8 here, on
  signatures and a KEM). It loses under 0.5 bit beside `log₂ R`. Here the loss is 0.43 bit at exact draws and 0.54 bit with samplers (0.48 at the precision
  `2^-44.2` and at most nine honest members). With `R = 1.18` the whole
  factor on the lattice advantages is `2^0.67` over ideal coins and `2^0.78` with samplers. At the rates of their own rows and with samplers, 17 of 25 has 0.73
  bit with 18 signers and 0.55 bit with 25 (by arithmetic, in no claim). A margin of security/margins.md that counts 0.5 bit is an estimate beside these
  figures. One figure lies below that of proofs/glaze.md: 0.243 against up to 0.244 (`Game/Statement/Figures`).
* **SampleInBall** reads at most 256 bytes, as `Common/MLDSA` says. A verifier that reads on adds a term of about `q/2⁴²⁵` for `q` calls (computed), which no bound includes.
* **Counts of tries stay hidden.** The specification opens how often a party tried its roundings and its nonce. The proof in proofs/glaze.md prices this under
  `2⁻⁹⁸` an attempt, and no claim does.
* **Claims of the sources with no form here.** Those on rows with `T = N`. A bound on `R` for the specification's rule alone. The controls on window, proofs and single use (`Untested`, `Tested`, `Forging`).
  Heavy draws by a program (`Line`, `LineClosed`): here they are exact draws on reals, needed in up to 0.243 of the runs at the caps. The cap on their number
  (`Capped`). The honest run on real messages for each deal that passes (`Witness/WireSignsEach`). The bounds at the published form of SelfTargetMSIS
  (`Published`).
  The bounds in which the engine's matrices, channel keys, pads and names come from the key (`EngineKeys`, `AllKeys`): here matrices and keys stay ideal, openings have no pads, and the adversary names pools and the pad of the key step. The term for the engine's hash reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them; in the game of `Game/Statement/EngineWire`, `Game/Bytes` bounds it by a collision on bytes for a network that speaks in form, and no claim writes out the specified bytes. The dealer of `Closed` is not the specification's program (`Game/Statement/KeyRate`).
  The claims on adversaries that call oracles in superposition, and those on the argument at 228 bits. The streams of a pool as the code cuts them (`Spools`).
  No claim is tied to the code. -/
