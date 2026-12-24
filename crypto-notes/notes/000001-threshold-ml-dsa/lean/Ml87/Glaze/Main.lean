import Ml87.Glaze.Tops.Core.Main
import Ml87.Glaze.Tops.Pool.Main
import Ml87.Glaze.Tops.Argument.Main
import Ml87.Glaze.Tops.Figures.Main
import Ml87.Glaze.Tops.Engine.Main
import Ml87.Glaze.Tops.Seeded.Main
import Ml87.Glaze.Tops.Honest.Main
import Ml87.Glaze.Tops.Heavy.Main
import Ml87.Glaze.Tops.Fixed.Main
import Ml87.Glaze.Tops.Grid.Main
import Ml87.Glaze.Tops.Whole.Main
import Ml87.Glaze.Tops.Rate.Main
import Ml87.Glaze.Tops.Refusing.Main
import Ml87.Glaze.Tops.Closed.Main
import Ml87.Glaze.Tops.Streams.Main
import Ml87.Glaze.Tops.Parts.Main
import Ml87.Glaze.Tops.Generated.Main
import Ml87.Glaze.Tops.Continuous.Main
import Ml87.Glaze.Tops.Signing.Main
import Ml87.Glaze.Tops.Untested.Main
/-! # Glaze at ML-DSA-87

Corollary 3 of proofs/glaze.md, on the twelve rows for ML-DSA-87 in its Tables 3b and 3e for a dealt key, and on the nine rows with `T < N` for key generation.
The rows reach from 5 of 5 to 17 of 25, and four of them have more signers than `T`. The files under `Tops` restate the theorems layer by layer. Nearly all other
files of this folder are copies, and the rest are proofs and certificates of its own. Each copy follows the module that its first comment names, keeps its namespaces,
drops what these theorems do not use, and changes constants where that comment says so, with proofs of its own where those of the source do not
carry over. So no module may import both a copy and its source. The copies also add several sizes of signer set under one key, which the
sources lack and the first comments do not name: `Size`, `Dealer.size` and the size in `FullClaim` are new, `Draws` and `Routine` are families by size, and in `JointTest`
the rules of steering, the widths of nonces and the coin read the team. Only the theorems under `Tops` are claimed. What lies
under `Proof` serves their proofs, but for five groups of definitions that claims read: `densR` (`JointTest/Proof/CosetMass`) and `lift` (`Game/Proof/Engine/Through`) in witnesses, and, outside this
folder, `lawH` (`Moulin/Proof/Stock/Plan`, the distribution of the parties' draws), the layout of the sampler of nonces (`Rime/Mldsa87/Proof/SampDefs`) and `lazyT` (`Common/OracleGames/Proof/Law`). The claims are in `Game/Statement` and
`JointTest/Statement`, with one in `Common/Smoothing/Statement`, three in `Common/Ladder/Statement`, two in `Moulin/Statement`, four in `MoulinUnaided/Statement` and those of witnesses in the `Witness` folders. `Game/Statement.lean` gives the order of reading, and `check/Reach.lean` lists the definitions that a claim reads. Beside `Common` and the two modules under `Proof` above, they read definitions in ten
modules that are no copies: `KeyCheck`, `Latent`, `Forced` and `CombTable` in `Glaze/Statement`, `Glaze/Game/Statement/SeriesTables`, `Rime/Model/Sampler`, `Setup` and `Base` in `Moulin/Engine`,
and `Tosses` and `EchoTags` in `MoulinUnaided/Statement`. Some of these modules also hold claims that have no top at this set. Matrix, verifier and SelfTargetMSIS are those of `Ml87.Common`, which
`Ml87.constants` and `Ml87.agrees` hold to FIPS 204.

The figures below are those of the claims and of proofs/glaze.md. Figures marked computed, counts of work and sums of terms come from
code/calc/variants/glaze_87_lean_figures.py, and the measured shares of admissible challenges from code/calc/variants/glaze_z.py.

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| matrix; `τ`; `β`; `ω`; bytes of `c~` | 6 by 5; 49; 196; 55; 48 | 8 by 7; 60; 120; 75; 64 |
| bound of SelfTargetMSIS; deviations of the part of the key that `T - 1` parties lack, given all estimates | 724,481; 7.2 and 1.475 | 769,537; 1 and 0.663, or 1 and 1 |
| price of the published form of SelfTargetMSIS at `n` calls | `(n + 2)²/2³⁸⁴ + (n + 3)/2⁴⁰⁰` | `(n + 2)²/2⁵¹² + (n + 3)/2³³¹` |
| most parties; most holders of a piece; signers | 20; 7; `T` | 25; 9; `T' ≥ T` |
| cells; bound for admissible challenges | 1,024; 44.76 | 2,048; 54.9 |
| proved share of admissible challenges; measured share | 1/5,400; 0.196 | 1/3,400; 0.198 |
| smoothing bound; share of bad matrices | 1,183; `2⁻²¹⁹` | 941; `2⁻²⁹⁰` |
| price of the step to the grid on an advantage `x` | `(1 + 2⁻¹⁶) x` | `(e^d x)^(1 - 2⁻¹⁴)`, with `d = 2^-7.5`, and `2^-6.1` at 5 of 7 |
| deviations at the end with real errors; proved gap to the form with uniform reals | 7.2 and 1.47; `2^-55.7` | 0.999 and 0.661, or 0.999; `2^-6.9`, or `2^-22.4` |
| `2⁷² (Z - 1)`; a failed honest proof; factor on the lattice terms | 0.274; `2⁻¹⁶⁵`; `2^0.47 R` | 0.23; `2⁻¹⁶⁹`; `2^0.41 R` |
| calls of the argument for one attempt of one party | `2¹²` | `2¹³` |
| `R` of the named dealer; of the specification's rule at `T = N` | 1.06 to 1.55; 1.68 to 2.61 | 1.01 to 1.1 for one size, 1.031 to 1.1 for all sizes of a key; no bound |
| precision of the printed programs; factor with samplers | `2^-44.25`; `2^0.56 R` | `2^-44.4`; `2^0.53 R` |
| loss in the rate of an attempt, in units of `e^(-Λ)`: below; in blocks; above | 0.007; 0.008; 0.011 | 0.011; 0.011; 0.014 |

The relation, the rotation, the engine and the argument at 192 bits with its digests of 48 bytes stay as they are.

**Limits.** Those of the sources hold, and these come on top.

* **The bounds do not reach category 5.** The secret of MLWE is the part of the key that `T - 1` parties lack, given all estimates. It is narrower than a key
  of ML-DSA-87 (1.41 on both parts), so the instance is not the standard's. The whole key is wider: 2.2 and 1.5 at 5 of 5, the least, and 10 and 6.6 or more at 17 of 25.
  The argument costs `Q/2^191.8` for `Q ≥ 2²³` calls, so no bound in print falls under `2^-168.8`, and this only at `Qr = 0`, where nothing signs. One first step of a pool gives `2^-130.7`. The check of links costs `Qr/2^130.7` for `Qr` first steps of pools, and
  the engine as much for each run, or `2^-66.7` at `2⁶⁴` runs. Over `r` runs the engine also costs the factor `exp(r 2^-75.77)`, which is 1.0003 at `2⁶⁴` runs and `2²⁷` at `2⁸⁰`, and
  it sums up to `2^69.8` lattice advantages at `2⁶⁴` runs, or about `2⁷²` on real messages. `Qr` has no cap in `Closed`, and its term is larger than the argument's as long as `Q ≤ 2^61.1 Qr`. The factor on the lattice terms is read from `2⁻¹⁹²`
  up, so it shows only at advantages above these terms. The caps end at `2¹⁸⁰` calls, and all calls are classical.
* **Grid MLWE is an assumption of its own.** On the nine rows with `T < N` the bounds end there. The claims of `Game/Statement/ContinuousEnds`, and each bound for a dealt key that rises with
  `hardness`, also end at MLWE with real errors on both sides (`A x + e` against `u + e`), with its absolute advantage and the further factor `1 + 2⁻¹⁴`. At the deviations
  0.999 and 0.661 that problem is an assumption of its own too. Its hardness implies that of grid MLWE (`GridLink`, `EndsLinked`, `ShiftedLinked`), so this end changes the form of the assumption and adds no
  security. Through the reduction the two advantages bound each other up to `1 + 2⁻¹⁴` and `2⁻⁹⁹`, and below `2⁻⁹⁹` only for tests that rarely accept a uniform vector (`Game/Statement/Decision`). With uniform reals on the other side, a test on
  fractions gains about `2^-7.8`, and `2^-23.3` on the wider key. The source's link to integer secrets would cost a factor above `2¹⁴⁰⁰`, and above `2¹⁶⁰` on the wider key
  (all computed). The claims that print the whole factor on a plain sum of
  advantages (`FactorOverCoins`, `FactorPrinted`, their two published forms, `Generated.Priced` and `FactorKeys`) have no end at real errors.
* **SelfTargetMSIS calls the hash twice** in all bounds but two, as the verifier does. `Ml87/Glaze/Common/Ladder/Statement/OneOracle` takes it to the published form with one oracle, at a price of
  `2⁻²⁰³` for a solver with `2¹²⁸` calls and `2^-150.4` at `2¹⁸⁰` (computed). `JointTest/Statement/Published` joins this step to the solver of each bound, given a count of its forger's calls.
  The price adds to the advantage, under the factors on it. `Game/Statement/Published` states the two bounds of `Closed` with their whole factors at the published form. No other
  bound includes the price.
* **Work is not counted.** At 17 of 25, as the programs are written, a deal takes `2^33.8` draws and `2^41.9` additions, and with all sets of 17 listed the dealer's check takes
  `2^56.3` additions, if a rest reads the pieces and estimates that its party holds and rests are kept (`2^55.8` if groups of weight zero are skipped). On the engine a solver draws about `2³³` entries for a call of `G`, and each round of the pick loop forms the offsets anew. With a dealer that reads seeds, a solver makes a deal for one call, which passes `2¹⁹²` steps from about `2¹⁵⁰` calls on.
  `Game/Statement/Parted` has the joined bounds for solvers that draw one part for such a call. It bounds the size of this draw, and neither time nor the draws for moves.
  `Game/Statement/InNumbers` gives the sizes for one call.
* **One length of blocks for each key.** A key serves listed sets of several sizes, each at the row of its size (`Game/Statement/Key`, `FamilySizes`). All its blocks have the `K` of one row of the key,
  where specs/glaze.md (Table 3) gives each size its own. The two agree at 5 of 7, and on a key for one size with the `K` of its row. At 17 of 25 the lengths
  are 47 and 12, and at 13 of 19 they are 18 and 8, so there
  the keys of that file for two sizes are no instance. No control shows that a pool must read the row of its size.
* **Key generation multiplies these terms by `R`**, the number of views whose coins open, which the network alone raises up to the cap on runs. A call costs `R/2^191.8`, a
  first step of a pool `R/2^130.7`, and any step `R/2^161.8` (`R/2^160.8` on signatures and a KEM, `R/2^159.8` on the engine's messages). A key needs 81 honest steps at
  17 of 25, so no bound falls under `R · 2^-155.5` there (computed), and at `2¹⁸⁰` calls the bounds say nothing from `R = 2¹²` on. The whole factor on the lattice advantages is
  `(1 + 2⁻⁵³) R · 2^0.45` over ideal coins, and the factor of the engine comes on top. The engine has one reference string for all keys, and its terms stand
  outside `R`, where proofs/glaze.md has all but those of its Game 1 (collisions, fresh coins and commitments) inside. Identity signatures do not call
  the verifier's hash, so the step of the proof of Corollary 3 on such calls is in no claim. No rate of signing is shown under a generated key. The solvers draw `R` deals at
  the start and run the key checks of all keys, at `2^51.7` additions for one verdict if zero terms are skipped.
* **Figures above those of proofs/glaze.md.** It has `2⁻¹⁸⁵` for a failed honest proof, `2^-81.7` or `2^-81.59` for the divergence of the sampler's draw
  (`2^-81.5` here), a factor near 1 for the step to the grid on the wider key, and an estimate under 1.002 for `R`. It loses under 0.5 bit
  beside `log₂ R`. Here the loss is 0.41 bit at exact draws and 0.53 bit with samplers (0.46 at the precision `2^-44.4` and at most nine honest
  members), and the step to the grid adds up to 0.04 bit. With `R = 1.1` the whole factor on the lattice advantages is `2^0.55` over ideal coins and
  `2^0.67` with samplers at `T = N`, and `2^0.59` and `2^0.71` at `T < N`. One figure lies below that of proofs/glaze.md: 0.23 against up to 0.236 (`Game/Statement/Figures`).
* **The controls on window, proofs and single use run on eight rows**, those with `T' = T`, since their network needs a set with one honest signer. Their twins
  with all rules kept miss the key but for `2⁻⁵⁹ + R/2²⁸⁹`, or `R/2²⁹⁰` on single use. The sources have `R/2⁶⁹⁹` or `R/2¹⁰⁰⁰` for the terms in `R`, since their rows are wider.
  The twins on window and proofs hold from `2⁵⁷` and `2⁶²` pools on, where the controls forge from `2⁴⁶`. Their estimate is the vector that the proof hands to the forger at
  `T = N`, and one of the two integers next to it at `T < N`, where it stays open how much it shows of the key.
* **SampleInBall** reads at most 256 bytes, as `Ml87.Main` says. A verifier that reads on adds a term of about `q/2³³¹` for `q` calls (computed by code/calc/variants/glaze_87_lean_figures.py). `ReadsOn` adds it to `Closed.overCoins`, and no other bound listed here includes it.
* **Counts of tries stay hidden.** The specification opens how often a party tried its roundings and its nonce. The proof in proofs/glaze.md prices this under
  `2⁻⁹⁸` an attempt, and no claim does.
* **Claims with no form at this set.** A bound on `R` for the specification's rule alone. The link from grid MLWE to integer secrets, with the ends that rest on it.
  The claims on adversaries that call oracles in superposition, and those on the argument at 228 bits. The streams of a pool as the code cuts them (`Spools`).
  Heavy draws by a program (`Line`, `LineClosed`): here they are exact draws on reals. The cap on their number (`Capped`). The honest run on real messages for
  each deal that passes (`Witness/WireSignsEach`). The bounds in which the engine's matrices, channel keys, pads and names come from the key (`EngineKeys`,
  `AllKeys`): here these stay ideal. The term for the engine's hash reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them; in the game of `Game/Statement/EngineWire`, `Game/Bytes` bounds it by a collision on bytes for a network that speaks in form, and no claim writes out the specified bytes. The steps that `Glaze/Statement` proves apart from the game.
  Key generation and resharing on the engine, whose dealing keeps the sizes of ML-DSA-65 and serves no key of this set.
  No claim is tied to the code. -/
