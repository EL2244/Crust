# Soundness

This note's proofs sit in two Lean developments, and Lean's kernel accepts each listed theorem from its three standard axioms. One, in the folder lean, holds roughly 23,500 theorems listed in [its indexes](lean/THEOREMS.md), namely reductions for models of the designs, lower bounds, lemmas on ML-DSA, and *ties*, which prove that Rust code translated to Lean computes a model. The other, in the folder machine, bounds forgery for four programs on their x86-64 and AArch64 binaries, in the processor model of [note 000015](../000015-processor-model/README.md).

The reach of the proofs varies by design. Many bounds for a protocol as specified are argued on paper. The bounds end at named hard problems, usually with SHAKE as a random oracle. Roughly half of the statements in lean bound steps or bytes, and most count oracle calls rather than time. Beyond the binaries, timing is covered by tests only.

## Claims

### Terms

| Word | Meaning |
|---|---|
| proved | a named theorem that Lean's kernel accepts from the three standard axioms (`propext`, `Classical.choice` and `Quot.sound`); the pages say *proved in Lean* |
| proved, trusting … | the same, where the statement has a bound on steps or bytes (A4), a premise that compiled code tests (T2) or an opaque constant of Aeneas's library (T4); the pages say *proved in Lean* here too, and [BOUNDS.md](lean/BOUNDS.md) tells the cases apart |
| tested | run on some inputs |
| argued | on paper: a proof written out in one of the [proof files](proofs/README.md), which the pages call *proved on paper*, or a sketch |
| assumed | a hypothesis about mathematics or the world |
| trusted | a definition, tool or program in which an error would invalidate a claim |

A1 to A8 number the [assumptions](#assumptions), and T1 to T5 the [trusted components](#trusted-base).

### Table of claims

| Folder | What it proves | Where the claims are listed |
|-|-|-|
| [lean](lean/README.md) | security reductions on models of the designs, lower bounds, lemmas on ML-DSA | [the guide](lean/GUIDE.md) in words, [the indexes](lean/THEOREMS.md) theorem by theorem |
| [lean/ties](lean/TIES.md) | that Rust code, translated to Lean, computes a model or a transcription of its specification; some ties take a bound on forgery over to the code | [the table of ties](lean/TIES.md) |
| [machine](machine/README.md) | bounds on forgery for four programs of two forms of the signer Moulin with an honest majority, on their x86-64 and AArch64 binaries; these programs are apart from the crates in code | [the proof file on machine code](proofs/machine-code.md) |

[Theorems](machine/bridge/README.md) join the two developments at the verifier, at SHAKE and cSHAKE and at the probabilities of programs, and reduce [two weakened goals](machine/bridge/README.md#the-common-game) of the common threshold game to the static, classical game of machine. [The list of terms](terms.md) defines names that recur.

## Chain

| From | To | Link |
|---|---|---|
| hard problems | a game on a model | proved or argued, by design (A1 to A3, A5) |
| classical queries | quantum queries | proved for some designs |
| a reduction | a program with counted steps | proved for seven rows of [Table 1](ideas/methods/formal-methods.md#coverage-by-design); otherwise A5 |
| the standards and specifications | note 000014, games, models and transcriptions | trusted (T3); FIPS 204 is tested on vectors |
| the standards in note 000014 | their forms in lean | the same definitions, or proved to agree, but for the forms that T3 names |
| a model or a transcription | Rust as translated | proved by the ties, under laws (A6, T4); otherwise tested |
| Rust source | its compiled code | trusted (T4), tested |
| FIPS 204 and the common game in lean | the verifier and the static, classical game in machine | [proved](machine/bridge/README.md): the verifiers are equal at the games' bounds, and two weakened goals reduce to the game and have its bounds, on the program and on the binaries |
| a program in machine | its binaries | proved, in the processor model of note 000015 with [our model of a call](proofs/machine-code.md#2-the-machine) (T5) |
| the processor model | processors and time | for values, proved in note 000015 to refine Sail's models, which are trusted (T5), and tested; assumed for time (A8) |

[The list of designs](designs.md) sums up, one row per design, how far the proofs reach; [the coverage table](security/coverage.md) breaks it down by step; and [formal methods](ideas/methods/formal-methods.md#coverage-by-design) traces it link by link, from the hard problem to the code.

## Assumptions

| | Assumption | Details |
|-|-|-|
| A1 | The problems at which a theorem ends are hard. No theorem bounds an advantage against them, and margins come from estimators outside Lean. | [rungs](ideas/ground/assumptions.md), [margins](security/margins.md) |
| A2 | SHAKE is a random oracle wherever a proof programs or observes it, and distinct uses are independent unless the statement says otherwise. For two of the programs in machine, classical forgery is also bounded over one random permutation. | [idealizations](ideas/methods/formal-methods.md#idealizations), [the sponge](proofs/sponge.md) |
| A3 | Draws are exact, and channels or shared arithmetic are ideal, where a statement does not derive them. | [what no theorem covers](lean/README.md#what-does-no-theorem-here-cover) |
| A4 | About half of the listed theorems assume in their statement that a loop ends, or that enough hash output is read, within a fixed bound, most often SampleInBall at 256 bytes. [Loop bounds](#loop-bounds) says where this is lifted. | [bounds in lean](lean/BOUNDS.md), [bounds in machine](machine/README.md#basis-of-the-theorems) |
| A5 | A reduction's work is small. Most theorems count oracle calls and not time, and for some designs the solvers as written are expensive. | [uncounted work](ideas/methods/formal-methods.md#uncounted-work-in-reductions) |
| A6 | Ties take premises, called laws, on calls that they do not unfold. One in eight is only read against the code, two in five hold only up to an idealization, most often that a loop or a stream has a bound, and one is open. | [laws](lean/LAWS.md) |
| A7 | Calling programs, dealers, owners and operators keep the rules that the specifications print, such as those on [approvals](terms.md#approval), fresh bytes, counts, stores and erasure. Code or proofs back these rules only in part, and a gap can expose a key, permit a forgery or lose a key. | [duties](specs/definitions.md#duties-of-the-calling-program), [coverage](security/coverage.md) |
| A8 | For binaries: the processor runs and leaks as its model says, and the caller keeps the stated rules. | [section 8 on machine code](proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) |

## Trusted base

| | Component | Details |
|-|-|-|
| T1 | Lean's kernel, Mathlib's compiled files unless they are built from source, and the check scripts. | [lean](lean/README.md#what-do-the-proofs-trust), [machine](machine/README.md#basis-of-the-theorems) |
| T2 | Programs and scripts that test premises of the ties and of the bounds for Moraine. | [the guide](lean/GUIDE.md), [the list of designs](designs.md) |
| T3 | The statements: games, models and the transcriptions of the standards, here and in [note 000014](../000014-standards/README.md), compared with specifications by reading and by test vectors. | [how a statement reads](lean/README.md#how-does-a-statement-read), [changed statements](lean/README.md#how-is-it-built-and-checked), [FIPS 204 in Lean](ideas/methods/formal-methods.md#fips-204-in-lean) |
| T4 | For ties: Charon, Aeneas and [its ported library](../../tools/aeneas/README.md), the translation script, models of Rust's library, outside crates and the Rust compiler. The crate of note 000002 under the peer links counts as outside, with [its own theorems and premises](../000002-fast-p521-p384/SOUNDNESS.md#c-and-rust-implementations). | [trusted base of refinement proofs](ideas/methods/formal-methods.md#trusted-base-of-refinement-proofs) |
| T5 | For binaries: what [note 000015 trusts](../000015-processor-model/SOUNDNESS.md) under its processor model, our model of a call, the script that compares the bytes under the theorems with the files, and the C text of the calling program around its proved tests. For the binaries the compiler is not trusted. | [origin and evidence of the models](proofs/machine-code.md#9-the-models-origin-gap-evidence) |

**On T1.** No listed theorem uses `sorry`, `native_decide`, `bv_decide` or an added axiom, and the one opaque constant of lean, [the seal](lean/Common/Seal.lean), has a type that fixes its value. It follows that the kernel checks every step and that compiled code enters only in the tests of T2. Two other kernels, con-leche and nanoda, recheck all modules of lean, of the ties and of machine in slices, each theorem under the statements of those that its proof names, which are checked recursively down to the libraries. They have not run on the present modules of Channels and Consensus, nor on the ties above them.

**On T2.** For all ties, scripts and tests play 71 clauses of laws, and some conditions, models and forms, [against the Rust code](lean/LAWS.md#counts). The rest concerns [Moraine](ideas/aggregate/aggregate.md), which aggregates signatures under a succinct proof: its two-layer form at the verification circuit that the code builds, and the ties of its one-layer form. A program compares the files of the one-layer crates with the tables in Lean; a compiled program compares samples with the code's output. For the two-layer form, a compiled run shows that the crate's decoder takes its files, and [scripts](lean/BOUNDS.md#premises-that-a-program-tests) that the full check runs prove in the kernel the premises of the bound on the tables and on these files. The scripts are trusted, as are `od` and `sed`, which print the files as numerals, the programs that write the files from the code, and the SHA-256 sums that join the runs.

**On T3.** [The forms of the standards that are written in lean](lean/README.md#how-does-a-statement-read) are proved to agree with note 000014 within the limits told there, except for the stock signer with ideal draws (joined to the standard's by reductions at ML-DSA-65 only), key generation of ML-KEM in one model and the fields of a certificate. [The map to scalars](lean/Channels/Statement/Scalar.lean) of the peer links is a reading of Rust by hand, which a script and vectors compare with the code. The [evidence](#evidence-that-the-statements-have-content) below includes tests that change the statements.

### Models

The games and the model of a call are ours, and the processor model is that of note 000015. [The README of lean](lean/README.md) separates what was written from what was borrowed, and [section 9 on machine code](proofs/machine-code.md#9-the-models-origin-gap-evidence) sets out the origin of the models under the binaries, the gap that our part fills and the tests.

[Note 000222](../000222-security-games-against-vcvio/Games/N000001/README.md) proves the following relations to the games of the library VCVio, within the limits that it lists.

- *Standard games.* The programs and games of lean/Common for UF-NMA, EUF-CMA, MLWE, MSIS, SelfTargetMSIS with one oracle, PRFs, generators, collisions and KEMs equal VCVio's, with the EUF-CMA and SUF-CMA bounds for ML-DSA-65 under ideal draws transferring to its experiments and advantages. The copies of these games for ML-DSA-87 in lean/Ml87 are not covered.
- *The threshold game.* VCVio defines none. At every level, ours contains VCVio's EUF-CMA experiment for the committee, viewed as a single signer behind any honest network. With one party its goals are EUF-CMA, and SUF-CMA if the party notes a mark of each signature that no two signatures share. That the committee's first signature verifies is transferred for the list of votes and, with a positive chance among two parties, for unaided Moulin with and without blocks.
- *Quantum adversaries.* VCVio has no quantum model. Quantum programs of note 000005 win EUF-CMA and the threshold game as often as their translations into this note's model.
- *The binaries.* [Programs, budgets, the random oracle and the lattice problems](../000222-security-games-against-vcvio/Games/N000001/Machine.md) are related in the same way. Their threshold game bounds forgery against the parties behind an honest network, save for one term with no proved bound. Stated for rational amplitudes, its quantum form bounds programs with complex amplitudes that call the oracle in one fixed way to within any ε.

### Loop bounds

At ML-DSA-65, most headline bounds on forgery, classical and quantum, are also proved for games in which SampleInBall reads on past 256 bytes. The exceptions are [Whiteout](ideas/test-skipped/flooding.md), [the dealt wrap](ideas/test-opened/dealt-wrap.md) and [Nilas under a root key](ideas/test-skipped/nilas-root.md), and for seven designs at a fixed hash only the verifier of the forged signature reads on, at a term that no theorem bounds for SHAKE256. At ML-DSA-87 six main bounds are proved for games that read on.

[BOUNDS.md](lean/BOUNDS.md) lists the places where a bound under a statement in lean matters, with what happens past it, and says which places it omits. [basis.txt](lean/basis.txt) classes each recursion on a number under these statements, and a check fails on one that it lacks. Bounds that appear as premises, as lengths or as counts passed to a loop were found by reading.

In machine, the verifier and ML-KEM's sampler read streams of bounded length. Runs of binaries are a relation that does not count steps; no theorem on binaries bounds the steps of a call. [One test on the text of a program's entry points](machine/README.md#basis-of-the-theorems) is false beyond a bound on depth.

## Limitations

Many bounds have only a paper proof, including many for a protocol as specified, and nothing checks these proofs mechanically. Many games settle at the outset which parties are corrupt, and many stop counting forgeries at a command to reshare the key, a limit that further theorems partly remove.

The theorems on models and on Rust do not address timing, the wiping of memory or faults, except where a game names them. [Tests](code/README.md#what-does-verified-mean-here) cover timing for the crates, and the theorems on binaries include timing and erasure in their models. Both are also [timed on processors](bench/ct/README.md). [The README of lean](lean/README.md#what-does-no-theorem-here-cover) lists what no theorem there covers.

## Evidence that the statements have content

Witnesses satisfy the premises, bounds are evaluated at actual counts, and broken schemes provably lose ([method](ideas/methods/formal-methods.md#vacuous-statements)). Most designs have witnesses and controls, yet not for every one of their claims, and [the README of lean](lean/README.md#how-is-a-folder-laid-out) lists some of the games for which no honest run that signs is proved. For binaries, [section 9 on machine code](proofs/machine-code.md#9-the-models-origin-gap-evidence) has the witnesses and the faulty binaries that fail the statements.

Scripts also [change the statements](lean/README.md#how-is-it-built-and-checked) of this note, not those of note 000014, one line at a time. A vector fails on each of 175 changes of FIPS 204 and its hashes as lean states them. Of 1,079 changes of games, problems and bounds, 828 break the proof of a theorem named for the change or of a lemma of its own. Five, in the text of a claim itself, break nothing that stands apart from it; the others break only a restatement or a lemma that the headline bound also uses, or run a proof out of time.

## Reading guide

[How a statement reads](lean/README.md#how-does-a-statement-read) is the place to begin for lean, and [the reading order](machine/README.md#reading-order) for machine.

## Running the checks

    ./check.sh quick
    ./check.sh one
    ./check.sh full
    ./check.sh mutants
    ./check.sh timing

[check.sh](check.sh) has [the form that all notes share](../../tools/check/README.md), with one line for each stage. It calls the checks of [code](code/README.md#how-do-i-run-it), [lean](lean/README.md#how-is-it-built-and-checked) and [machine](machine/README.md#checking), and [the requirements](REQUIREMENTS.md) list the tools. `quick` runs one crate with its [second program](terms.md#second-program) in Python and tests links, generated lists and stored records. `one` checks the folder Digest of lean and the smallest development of machine.

**Cost.** In `full`, once Mathlib and Aeneas's library are built, lean with the ties needs around 480 core-hours, its test scripts roughly 525 more without the builds of their imports, and a process up to 21 GB with mapped files. The other kernels add approximately 360 core-hours for lean, at up to 16 GB per process. Each of the four programs in machine builds in about 7 core-hours, and [machine](machine/README.md#checking) states its other figures.

**Skipped and repeated stages.** A stage that lacks its tools or processor is skipped, leaving INCOMPLETE on the last line. Because some stages need AVX-512 with VBMI2 and VAES and one needs AArch64, a complete record of `full` joins runs on several machines. A stage accepts what passed before on the same files: tests, scripts, runs under Valgrind, scans, replays and kernel checks by their marks in `WORK`, a folder outside the note, and runs under sanitizers by their stored results, which cover the sources of this note's crates with unsafe code. The stages of `mutants` on crates and ties rerun only the rows whose stored verdict does not match the files.

**Records.** A record in [results](results) names the sources of this note, the pages that tests read and what the note imports from other notes. The versions in its head are the machine's default tools. The crates build with the compiler that the files rust-toolchain.toml pin, [one version for all](code/rust-toolchain.toml); results of sanitizers name the compilers they ran with. A record omits stored outputs and indexes, which are for readers only or are tested at each run by the stages `text`, `generated` and `records`.
