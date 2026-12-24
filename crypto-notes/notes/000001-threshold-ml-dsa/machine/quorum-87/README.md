# Moulin on a quorum at ML-DSA-87

The programs of [Moulin on a quorum](../../ideas/test-hidden/moulin-quorum.md) at ML-DSA-87, with pair keys from ML-KEM-1024, are in this folder, as are their x86-64 and AArch64 binaries and the Lean proofs about both. Protocol, layout, theorem names, rules and tools are shared with [quorum-65](../quorum-65/README.md), whose pages double as this folder's documentation: [theorems](../quorum-65/THEOREMS.md), [rules](../quorum-65/RULES.md), [bytes](../quorum-65/moulin/SPEC.md), [the coordinator](../quorum-65/moulin/COORDINATOR.md), [the calling program](../quorum-65/moulin/caller/README.md), [the solvers](../quorum-65/REDUCTIONS.md) and [the bounds over a permutation](../quorum-65/sponge/README.md). This page gives the differences. Disputes that open a pair key are disabled in the calling program and the coordinator, as they are at ML-DSA-65.

The programs disallow an empty $`M'`$, and key generation obtains the key's coefficients from triples of shared bits rather than pairs. Beyond these two, the differences lie in constants, in sizes and in one compiler effect on the printed Rust.

## The empty message

At ML-DSA-87, SampleInBall's input $`\tilde{c}`$ is 64 bytes long, like $`\mathit{tr}`$. With an empty $`M'`$, that shared length would make the hash $`\mu = H(\mathit{tr}, M')`$ fall on SampleInBall's inputs, which the proofs regard as a separate table. FIPS 204 never constructs an empty $`M'`$. The entries `begin` and `assist` disallow it, the assembly entry returns nothing for it, the coordinator opens no online phase for it, and [the verifier of the games](lean/Fips/Verify.lean) rejects it, unlike Verify_internal. Static and adaptive forgery games alike exclude this case. A nonempty $`M'`$ is a condition of the theorems on honest runs, `Out.takes`, the coordinator's entry `r_open`, `Out.proper`, `Out.proper_play`, `asm_returns` and `asm_signs` on the binaries and the controls on a known key, and of rule G5, under which no phase opens on an empty one. Every $`M'`$ that the calling program forms begins with two leading bytes and so is not empty.

Other than SampleInBall, no entry of a party hashes 64 bytes with SHAKE256 (by reading [the inputs of the oracle](../quorum-65/moulin/SPEC.md#13-the-oracle)). The calling program and the coordinator can do so, on frames and empty texts, and such hashing takes place outside the forgery games.

## Theorems and bounds

The 648 listed theorems share names, games, caps and query counts with their counterparts at ML-DSA-65, save for some lemmas that [claims.txt](../claims.txt) names, and the hashes of their statements are in [claims.lock](../claims.lock). [The forgery bound](lean/Moulin/Stmt.lean) for static corruption and classical queries is

```math
1.05\,\bigl(g\,(1.36\,(\varepsilon_{\rm M} + \varepsilon_{\rm S}) + 2^{-259} + \sigma) + \varepsilon_{\rm K} + \delta\bigr),
```

where $`\varepsilon_{\rm M}`$ and $`\varepsilon_{\rm S}`$ are advantages against the MLWE and SelfTargetMSIS instances of ML-DSA-87 ([Problems](lean/Model/Problems.lean)) and $`\varepsilon_{\rm K}`$ is an advantage against ML-KEM-1024 ([Kem](lean/Moulin/Kem.lean)). The parameter set has no effect on the small terms $`\sigma`$, $`\delta`$, $`\alpha`$ and $`\chi`$ or on their quantum and adaptive forms. The notation comes from [the static proof](../../proofs/moulin-quorum.md#2-assumptions-and-counts) and [the adaptive one](../../proofs/moulin-quorum-adaptive.md#2-the-theorems), where $`\hat{q}`$ counts hash queries made by the adversary and those made by the parties.

| Constant | Theorems | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| bound $`\eta`$ on the key; norm $`\zeta`$ of SelfTargetMSIS | all | 4; 724,481 | 2; 769,537 |
| factor $`L`$; term $`\beta`$ | classical bounds on forgery, `hidden`, `Adaptive.bound`, `strong` | 1.53; $`2^{-195}`$ | 1.36; $`2^{-259}`$ |
| factor $`L_Q`$; term $`2\beta`$ | `secureQ`, `secureTQ` and their restatements | 1.59; $`2^{-194}`$ | 1.41; $`2^{-258}`$ |
| term beside the multiple of $`\hat{q}`$ | classical forms `priced`, `work`, `workA` | $`g\,2^{-194}`$ | none |
| MSIS bounds on $`\mathbf{z}`$, $`c`$, $`\mathbf{e}`$; further term | `Adaptive.strong`, `strongT` | 1,048,184, 2, 1,973,251; $`n\,2^{-209}`$ | 1,048,336, 2, 2,063,363; $`n\,2^{-242}`$ |
| MSIS bounds on $`\mathbf{z}`$, $`\mathbf{e}`$; collision term | `Adaptive.single` | 1,048,182, 1,047,552; $`\hat{q}^2 2^{-384}`$ | 1,048,334, 1,047,552; $`\hat{q}^2 2^{-512}`$ |
| probability of the excluded tables | `Perm.spread` and the bounds over a permutation | $`2^{-290}`$ | $`2^{-364}`$ |
| length at which $`J`$ of ML-KEM and $`\mu`$ can hash equal inputs | `Perm.*` | 1,120 bytes | 1,600 bytes |
| bytes that the verifier reads for SampleInBall | all games on forgery | 256 | 384 |
| length of a key that a corrupt party claims | all games | 1,184 bytes | 1,568 bytes |
| leading bytes that are 0 in a blank key | `refines`, `blank_refused`, honest runs | 1,152 | 1,536 |
| values in an encrypted share of the response | `locked` | 1,280 | 1,792 |
| largest number of hints | `Hon.honest_signs`, `lax_signs`, `Hon.Bin.asm_returns`, `asm_signs`, `Out.four` | 55 | 75 |
| scratch space that is not wiped at the commit point | `refines` | 240,000 bytes | 290,000 bytes |
| draws for the key, too few of which is an exception | honest runs, `Hon.chances` | pairs of bits | triples of bits |

Under the hypotheses of the `priced` forms, the terms other than the advantages sum to at most $`\hat{q}(2^{-253} + g\,2^{-259})`$ for static corruption ([Priced](lean/Moulin/Priced.lean)) and $`\hat{q}(2^{-252} + g\,2^{-259})`$ for adaptive corruption ([Priced](lean/Adaptive/Priced.lean)). The quantum form does not change. The search among $`2^{257}`$ challenges lies inside $`\varepsilon_{\rm S}`$, and at [its price](../../proofs/moulin-quorum.md#8-concrete-bounds) `secure` and `Adaptive.secure` are trivial from $`2^{247}`$ queries at $`g = 2^{10}`$. Unlike at ML-DSA-65, the collision term does not make `Adaptive.single` trivial near $`2^{192}`$ queries.

Here too, the MSIS instance in `strong` is not the one ML-DSA uses, which is $`[\mathbf{A} \mid \mathbf{I}]`$ at 1,048,336, or $`[\mathbf{A} \mid \mathbf{t} \mid \mathbf{I}]`$ at 1,539,074 behind SelfTargetMSIS. The batch check, on a batch of $`2f + 1`$ parties under adaptive corruption, accepts false values with probability around $`\binom{2f+1}{f} 2^{-385}`$, versus $`2^{-386}`$ at ML-DSA-65 ([sketch](../quorum-65/THEOREMS.md#3-adaptive-corruption)). A sampler approximating the solvers' rational distributions to within distance $`2^{-340}`$ at each draw adds less than $`g\,2^{-261}`$ over the fewer than $`2^{76}`$ draws made at $`n = 2^{59}`$ ([read from the definitions](../quorum-65/REDUCTIONS.md#27-reading-the-definitions-as-programs)).

### One oracle

The theorems `OneOracle.*` substitute for $`\varepsilon_{\rm S}`$ one of three terms in the success probability $`\varepsilon_1`$ of a solver of SelfTargetMSIS with one oracle ([Law](lean/OneOracle/Law.lean)). The factor on $`\varepsilon_{\rm S}`$ is $`1.43\,g`$ if there are two oracles, and $`1.56\,g`$ if queries to those two are quantum.

| Form | Term for $`\varepsilon_{\rm S}`$ | Factor on $`\varepsilon_1`$ | Added, at most | Queries |
|-|-|-|-|-|
| `way false` | $`\tfrac{81}{40}\varepsilon_1 + (\hat{q} + 2)2^{-528}`$ | $`2.90\,g`$ | $`g\hat{q}\,2^{-527}`$ | $`\hat{q} + 1`$ |
| `way true` | $`(1 + 2^{-120})\varepsilon_1 + (\hat{q} + 2)2^{-528} + 3\hat{q}(3\hat{q} + 1)2^{-513}`$ | $`1.43\,g`$ | $`g\hat{q}^2 2^{-509}`$ | $`\hat{q} + 1`$ |
| `wayQ` | $`\tfrac{81}{40}\varepsilon_1 + 5(2\hat{q} + 1)^2 2^{-528}`$ | $`3.15\,g`$ | $`g\hat{q}^2 2^{-523}`$ | $`2\hat{q} + 1`$, at most $`2q_H`$ in superposition |

The quadratic term of `way true` exceeds $`g\hat{q}\,2^{-259}`$ from $`\hat{q} = 2^{250.3}`$ on. The small terms under adaptive corruption, this quadratic one among them, sum to 1 at $`\hat{q} = 2^{251.9}`$ for $`g = 1`$ and at $`2^{250.3}`$ for $`g = 128`$ ($`2^{251.0}`$ with two oracles). At $`g = 128`$ the search among challenges passes 1 earlier, at $`2^{249.5}`$. The solver of `way false` keeps a list of 143 MB and reads at most $`2^{20.7}`$ spare random bits to produce one value of its map, and the solver of `wayQ` reads at most $`2^{21.7}`$ spare bits to produce each value (read off [ShuffleLevel](lean/SelfTarget/ShuffleLevel.lean) and not proved: $`2^{20} + 1`$ thresholds of 1,088 bits, and 209 steps that each read 6,720 + 1,088 bits).

### Reading the statements

[The text under `On.secure`](../statements/quorum-87-secure.txt) has 953 lines of this note, while the other counts in [statements](../statements/README.md) refer to ML-DSA-65. The constants of the lighter layer can be found in [Rows87p](lean/Model/Lighter/Rows87p.lean). Besides the definitions in use, [Iface](lean/Model/Iface.lean) and [P44](lean/Model/P44.lean) contain definitions sized for ML-DSA-65, and no listed statement names these.

## Rules

Rules D1 to D13, G1 to G7 and R1 to R6 apply as at ML-DSA-65, with the following changes.

- **D1.** The mark that the calling program writes into a secret opens with `87 quorum` and continues with the digits of the hash of the printed C in this folder ([system.h](moulin/caller/system.h)). Keys from `make` share one form across all programs with ML-KEM-1024, which leaves the mark as the one thing tying a party to this program.
- **D10.** The rule prescribes `-C llvm-args=-x86-cmov-converter=false` for each build of the printed Rust. If the flag is missing, key generation branches on a share, as described below.
- **G2.** The limits of links must leave room for an answer to `free` of 5,440 bytes.
- **G5.** $`M'`$ is non-empty.

The coordinator decodes round 19 of a batch in cells of nine bytes. At this parameter set the last cell encodes the final three values and overlaps the cell before it.

The two parameter sets are distinct programs, and no key, secret or stored share of one works in the other. The heads of descriptions and stored shares are formatted alike in both folders, while keys and stored shares differ in length, so each program refuses the descriptions and stored shares of the other. The kind bytes are 52 to 54 for tasks and 52, 54 and 55 for draws, and the customization string for cSHAKE256 is "pair ML-DSA-87 v1". The input to the hash of a description spans 4,717 bytes or more.

### Compiled Rust

On x86-64, rustc 1.99 emits a branch on the carry of a sum of shares when it compiles `j_keyTrip`, the procedure that combines the triples of bits in key generation. It does so at optimization level 2, the level Cargo.toml sets. The branch is in the scalar tail of a vectorized loop, where it is reached by the last two of the 6,500 triples. Other builds may branch on all triples. Taint tracking detects the branch. [model-tests](../model-tests/README.md) prints the instructions as they appear in `j_key4`, the caller into which the procedure is inlined. Once the flag of D10 is set, the tests report no such branch at level 2. [Pornin, 2025](https://eprint.iacr.org/2025/435) examines, in section 2, compilers that insert such branches. The theorems on the binaries assume nothing about a compiler.

## Building, tools and sizes

Building uses the commands and prerequisites given in [quorum-65](../quorum-65/README.md#building-and-running), with the commands run from this folder. The build spends 6 to 8 core-hours compiling 4,269 modules, and the replay takes 3 to 5 more. The implementation in Python places the constants of the lighter layer in [row.py](moulin/ref/row.py). [The tests' README](moulin/tests/README.md) reports the results at this parameter set, with the output in [results-x64.txt](moulin/tests/results-x64.txt) and [results-a64.txt](moulin/tests/results-a64.txt).

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| binary of a party, x86-64; AArch64 | 456,736; 333,936 bytes | 457,296; 334,704 bytes |
| workspace of this binary | 2,537,856 bytes | 3,232,640 bytes |
| stored share, public part; secret part | 6,637; 25,280 bytes | 8,813; 31,424 bytes |
| stack of the printed C and Rust; stack that `serve` takes for a link | 2.4; 2.9 MB | 3.1; 3.6 MB |
| store of a key run | 1.6 to 6.7 MB | 1.9 to 8.3 MB |
| store of a batch | 15 to 134 MB | 19 to 177 MB |
| stores of unpacked batches within `MOULIN_ROOM` at its default of 600 MiB | four or five | three |
| further memory of a link for frame, message and reply; for stack, workspace and arrays | 76; 10 MB | 79; 12 MB |
| link with one batch, on short messages; at the caps on frames; with all its room | 163; 220; 720 MB | 214; 268; 720 MB |
| bytes on the coordinator's link in one round at $`N = 128`$, which `COORD_SLOW` must cover; with `COORD_KAPPA=1` | 1.4; 1.8 GB | 1.8; 2.4 GB |
| memory of the coordinator at $`N = 128`$ with no packing, up to the commit point; after it at $`f = 1`$ | 10; 4 GB | 13; 5.4 GB |
| batches that end on a source that is zero | one in about 15,000 | one in about 11,000 |
| key generations at $`N = 128`$ with a wrap in the conversion of the key | 4 in $`10^4`$ | 6 in $`10^4`$ |

Figures for links and for the coordinator are upper bounds, added up by hand from [the lengths of messages and arrays](../quorum-65/moulin/SPEC.md#7-batch-20-rounds). A batch with no packing has 1,085,248 or 1,462,080 sources, each zero with probability $`1/P`$ for $`P \approx 2^{33.9}`$. A wrap needs the sum of 128 [wide masks](../quorum-65/moulin/SPEC.md#52-public-key-and-stored-share-rounds-24-to-28) to pass $`P/2`$, or 5.26 deviations, at one of 2,902 or 3,926 values. The key test rejects about one key generation in a hundred, which is a rate of the layer. [Section 13 of the specification](../../specs/moulin-quorum.md#13-parameter-sets) reports the sizes of the protocol, and [the benchmarks](../../benchmarks/designs/moulin-quorum.md) the cost of a signature.

## Trusted components and limits

The trusted components and limits are inherited from [quorum-65](../quorum-65/README.md#trusted-components), with the sizes above. The signature distribution relies on the lattice instances of ML-DSA-87, and ML-KEM-1024 [caps the bound](../../ideas/across/other-sets.md#security-level-of-the-preprocessing-mechanism).
