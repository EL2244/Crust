# Shared Lean modules

Much of the Lean text is common to the four programs of [machine/](../README.md). A module that is identical in all programs of one of the groups below that build it has one copy, in this folder. Modules identical in other sets of programs are repeated in each program's folder. A folder's line `part` in [claims.txt](../claims.txt) names the shared folders that it uses. [build.py](../build.py) combines their modules with modules of other notes and with the modules in that folder's `lean/` directory. Because a module is named by its path under `lean/`, a single directory (`Moulin/`, for instance) may be split across several locations. For any given program, every name is found in exactly one of those locations. Definitions and lemmas keep one name in all programs, so some names carry the numbers of ML-DSA-65 (`T48`, `uniq65`, `h49`) where the statements in chained-44 and quorum-87 have those of their own level.

| Shared folder | Used by | Modules |
|-|-|-:|
| [all](all/lean) | all four | 1,125 |
| [quorum](quorum/lean) | quorum-65, quorum-87 | 1,894 |
| [chained](chained/lean) | chained-65, chained-44 | 611 |

The directories are set out in the tables below. In their last column, *quorum* means quorum-65 and quorum-87, and *chained* means chained-65 and chained-44. Most modules that claims.txt names print theorems together with their axioms. Those named `Check` print the final theorems, and the rest print further forms, witnesses and controls.

## Directories

### Language, processors and standards

| Directory | Content | In |
|-|-|-|
| `Lang` | [the language](../LANG.md): syntax, semantics, type check, erasure, program logic, printers to C and Rust with their models, the code of Keccak | all |
| `Processor` | calls, runs and games on the processor model of [note 000015](../../../000015-processor-model/README.md), and transformers of leakage | all |
| `Small` | the small machine of the proofs: the lowering, the validator, the fixed code around calls, the step to the processor model, and the tools that allocate registers and write bytes; its operations, decoders and single steps against the model are [shared with note 000007](../../../000007-verified-ml-dsa/lean/shared/Small/Core.lean) | all |
| `Fips` | the parameter sets, SHAKE128, SHAKE256 and cSHAKE256 of note 000014 as an oracle, the samplers and the verifier of FIPS 204 on the oracles of the games | all |
| `Kem` | ML-KEM over the parts of FIPS 203 in note 000014, its equality with a form on arrays and, where no stream runs out, with the standard, its code and the contracts | all |
| `Calls` | the code of a party as a map from calls to events; refinement; encodings and samplers on bytes; conventions of the proofs above and facts on lists | all |
| `Oracle` | programs under an oracle function; the streams of ExpandA and SampleInBall as tables; the verifier on arrays | all |
| `Prog` | code and contracts for arithmetic modulo $`q`$, the NTT, packing, sampling and the assembly of a signature | all |

### Parties and coordinator

| Directory | Content | In |
|-|-|-|
| `Moulin` | the games and statements on the program, the specification in Lean, and the steps from bytes to the typed model | all |
| `MoulinProg` | the program of a party and the contracts of its procedures | all |
| `MoulinBinary` | the statements and theorems on the binaries of a party; `Bin/` holds the bytes, the hints and the checks that the kernel evaluates | all |
| `Model` | the typed model of the protocol and its reduction (next section) | all |
| `Honest` | honest runs: key generation, resharing, batches and phases end with an output | all |
| `Caller`, `CallerProg`, `CallerBinary` | the tests of the calling program: statements and the game with calling programs, the program with its contracts, and its binaries | all |
| `Coordinator`, `CoordinatorProg`, `CoordinatorBinary` | statements and proofs on output and findings, the coordinator's programs with their contracts, and its binaries | quorum |

### Further games

| Directory | Content | In |
|-|-|-|
| `Adaptive`, `AdaptiveBinary` | the games under adaptive corruption, on the program and on binaries | quorum |
| `ByRun` | the bounds with key generations counted by run | quorum |
| `SelfTarget`, `Quantum` | from SelfTargetMSIS with two oracles to the form with one; counts of the uses of a table by quantum algorithms | quorum |
| `OneOracle`, `OneOracleAdaptive` | the bounds for SelfTargetMSIS with one oracle | quorum |
| `Sponge`, `SpongeKem`, `SpongeProg`, `SpongeJoin`, `SpongeEnd` | [Keccak-*f* as a random permutation](../../proofs/sponge.md): the sponge against ideal functions, ML-KEM over random tables, the program and the joins in this setting, the final theorems | quorum |
| `Steps` | the statements on single calls on the relation of runs, and the games for a quorum under each program that plays the binaries | all |
| `StepsSponge`, `StepsChained` | single calls over the permutation on this relation; calls and games for chained Moulin | quorum; chained |

## The typed model

The modules at the top level of `Model/` define the parties over typed messages, the engines for key runs and batches along with the batch check, the ideal functionalities, the simulators and the lattice problems. They also state each step of the reduction (`Stmt`) and combine the steps (`Theorem`, `TheoremC`, `TheoremK`, `TheoremP`). In the first four tables of this section, step numbers refer to [the static proof](../../proofs/moulin-quorum.md#5-the-proof). In the last table, they refer to [the adaptive proof](../../proofs/moulin-quorum-adaptive.md#4-the-proof).

### Probability and the signing layer

| Directory | Content | In |
|-|-|-|
| `Skel` | facts on the finite distributions and programs with oracles of [note 000010](../../../000010-single-framework/README.md), Rényi divergence, the random oracle and a generic theorem for Fiat–Shamir with aborts | all |
| `Sign` | the mathematics of [the signing layer](../../specs/moulin-signing.md): polynomials, Gaussians, the circuits of the test and of key generation, rounding, hints and encodings | all |
| `Reject` | [the rejection theorem](../../proofs/moulin-rejection.md) for one block of attempts | all |
| `Smooth` | discrete Gaussians and smoothing, for the dither and for the conversion of the key | all |
| `Lighter` | [the analysis of the lighter layer](../../proofs/moulin-lighter-layer.md), with certificates that the kernel checks | all |
| `LC` | the values of the circuit for a kit (noise, masks and cells) on the lighter layer | all |
| `LK` | the circuit of key generation and the key test on the lighter layer | all |
| `LF` | the protocol's layer as an instance of this analysis, and the step to MLWE and SelfTargetMSIS under a shift of $`\mathbf{t}`$ (step 9) | all |
| `Batch` | packed batches: layout, dealing, batch check and program | all |

### Ideal channels

| Directory | Content | In |
|-|-|-|
| `PE` | key generation, from the real engine to the ideal one (step 6) | all |
| `PP` | the same for batches | all |
| `PR` | the same for resharing | all |
| `PA` | honest parties use their shares in the order of the protocol, and the sum over key generations | all |
| `PB` | the simulation of shares and runs from the ideal functionality | all |
| `PW` | the online phase on a quorum: key polynomials and hidden keys (step 7) | quorum |
| `PF2` | late coins and hidden points of the oracle, down to a forger that sees only the key (steps 7 and 8) | all |
| `PF` | blocks, filter and key-only forger of the signing layer | all |
| `PG` | the joins of these steps, counts of queries, and the guess of the key generation | all |
| `PK` | from key-only forgery to the lattice problems, and the constants of the bound | all |
| `PL` | a recovered key signs; relations between notions of a signed message | all |
| `PC` | consistency of stored shares and keys | all |
| `PH` | the events on shares, disputes, values of phases and findings | all |
| `PM` | counts of signatures, and the reduction to Module-SIS | quorum |

### Real channels and the sealed layer

| Directory | Content | In |
|-|-|-|
| `RO` | the parties and the game over a random oracle and a KEM, the real and ideal stores of keys, and the statements of the steps between them | all |
| `SK` | the step on ML-KEM, the premises on cloned or reset parties (step 4), counts of calls, and the chain from the real to the ideal store | all |
| `SB` | draws, pairwise keys, tags and streams become ideal (step 5) | all |
| `SR` | the simulator of the sealed layer, down to ideal channels (step 5) | all |
| `SKC` | consistency over real channels | all |
| `SC` | the game with a clock | all |
| `SG` | key generations counted by run | quorum |
| `SO` | a wider game, in which descriptions beyond the bound on corruption can occur | chained |

### Quantum queries

| Directory | Content | In |
|-|-|-|
| `QM` | algorithms with queries in superposition; one-way to hiding, collisions and hidden points | all |
| `QL` | the lighter layer: adaptive reprogramming, and the forger down to the two problems | all |
| `QT` | the games over ideal channels and their simulators | all |
| `QU` | the game with a clock | all |
| `S2` | the steps from the real to the ideal store, with both oracles in superposition | all |
| `TR` | the simulator and proof of `SR` over a fixed table of the oracle | all |
| `TS` | this simulator as a program that reads a further random table | all |
| `TK` | the premises on cloned or reset parties, over a table | all |
| `TP` | counts of calls, over a table | all |
| `TC` | the invariant of the clock, over a table | all |
| `TT` | the join of the quantum steps | all |

### Adaptive corruption

| Directory | Content | In |
|-|-|-|
| `AK` | keys as symbols that get a value at a corruption (step 2); the game on ML-KEM with openings and its reduction to IND-CCA | quorum |
| `AX` | the parties over the store, and the step to ideal tags, streams and encryption (step 3) | quorum |
| `AR` | the simulator of the sealed layer (step 4) | quorum |
| `AL` | the game over ideal channels, the order in which shares serve, and the sum over key generations (steps 4 and 7) | quorum |
| `AM` | the engines, with runs patched at a corruption (steps 5 and 6) | quorum |
| `AB` | the ideal dealer (step 7) | quorum |
| `AW` | closed strings programmed late, and stand-ins for hidden values (steps 8 and 9) | quorum |
| `AG` | the simulators by name and the chain of all steps | quorum |
| `AS` | consistency, shares and values of phases | quorum |
| `AC` | the clock and disputes | quorum |
| `AN` | a KEM whose secret key is a seed, for corruptions that reveal the coins from which a party's keys were made | quorum |
