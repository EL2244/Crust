# Programs with proofs down to machine code

The four threshold ML-DSA signers in these folders come with forgery bounds proved for their x86-64 and AArch64 binaries, on [the processor model of note 000015](../../000015-processor-model/README.md), where the adversary observes timing and leftover memory. Each signer is a program in [a small typed language](LANG.md) embedded in Lean 4. The party in the security games, the source from which C and Rust are printed and the input to the compiler are one and the same term, and a proved validator checks, in Lean's kernel, the bytes that the compiler outputs. Signatures and public keys conform to FIPS 204 with no change to the standard.

[The idea page](../ideas/methods/machine-code.md) explains the method. The binary-level theorems, and everything they assume and trust, are stated in [the machine-code proof file](../proofs/machine-code.md).

This development is separate from [the main Lean development](../lean/README.md) and has its own games. It takes FIPS 202 to 204, SP 800-185 and RFC 2104 from [note 000014](../../000014-standards/README.md). [The theorems in bridge](bridge/README.md) link the two. Within stated limits, they prove that its verifier, SHAKE, cSHAKE and the chances of its programs equal those of the main development, and transfer its static, classical bounds on forgery to two weakened goals of the common threshold game. [Note 000007](../../000007-verified-ml-dsa/README.md) puts a single ML-DSA signer through a smaller form of this language and compiler, on the same step of the processor model.

## Scope

**Proved, on the processor model.** The lowering of programs and the validator of bytes are proved correct, which keeps the tool that allocates registers and emits bytes outside the trusted base. Under the conditions of [Theorems 2 and 3](../proofs/machine-code.md#3-single-calls), the binaries compute the programs and clear the stack, their scratch memory (the workspace) and every free register they can name. Except for the entry that assembles a signature, a party's binaries leak no more than what an explicit function computes from public inputs and from the information the program reveals, under all of the model's timing rules other than those for [reloads and vector multiplication](../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller). No timing claim is made for the coordinator's binaries.

**The processor** is the model of note 000015, which that note proves to refine the Sail models of both architectures and tests on processors. [One step](../../000007-verified-ml-dsa/lean/shared/Machine/Step.lean) under the two C conventions, with ranges of memory and what an instruction shows, is shared with note 000007. [A call](shared/all/lean/Processor/Call.lean), with calls out, hash functions as oracles and the return, is defined here. A step is a fault unless its instruction has a [listed form](../../000007-verified-ml-dsa/lean/shared/Machine/Forms.lean): arithmetic, logic and shifts on words, loads and stores, push and pop, conditional moves, jumps and calls, and, from SSE2 and Neon, a few 128-bit lane operations (additions, subtractions, 16-bit products, logic, shifts by constants and broadcasts). The list goes by mnemonic and covers more than the binaries use. Inside the proofs, [a small machine](../../000007-verified-ml-dsa/lean/shared/Small/Core.lean) with eighteen operations sits between the validator and the model; a theorem transfers its runs to the model. Although the games and the model of a call do not depend on it, the [leakage transformers](../proofs/machine-code.md#2-the-machine) named in the theorems, which map a program's leaks to those of its binary, are built from its definitions. [Tests](model-tests/README.md) cover the instructions of our binaries and one whole call.

**Trusted.** The trusted base includes

- Lean's kernel, our statements and the standards in note 000014;
- the processor model and the model of calls, with what they treat as leaked and the names under which the rules on time identify instructions;
- the script that compares the proved bytes to the files, and the linker;
- the C text of the calling program, which handles files, links, clocks, locks and wipes. Its hashes and its tests on namings, descriptions, files, frames, starts and requests are [a second proved program](quorum-65/THEOREMS.md#9-the-tests-of-the-calling-program).

**Assumed or not covered.** Most games treat hashes as random oracles. We assume that time depends only on what the model shows. [Timing tests](../bench/ct/README.md#the-proved-binaries) on twelve server cores support this for whole calls, in the modes set by the calling programs; four procedures differ by up to 1.2 cycles on Zen 5. The theorems of note 000015 end in Sail's models under [conditions that ours do not state](../proofs/machine-code.md#9-the-models-origin-gap-evidence). The composition of our calls with runs of Sail is unproved. The model does not cover speculation, prefetch on data, memory faults, power or interrupted calls. Sections [7](../proofs/machine-code.md#7-joins-on-paper) and [8](../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) of the proof file give the complete list, and [section 9](../proofs/machine-code.md#9-the-models-origin-gap-evidence) describes the use of the standards and collects the evidence for the model of calls.

**Written here.** We wrote the language, its type check and program logic, the lowering to code on words and a flat memory, the validator of bytes, the model of calls, the games, and the forms of the verifier and of ML-KEM that query oracles and read bounded streams. The method is based on published work, which [the credit section](../proofs/machine-code.md#credit) lists.

**Size.** Counting shared modules, the development comprises 1.01 million lines of Lean and is built on core Lean without Mathlib. The six folders list 1,871 theorems under approximately 700 names, because many statements repeat from program to program. These counts leave out [bridge](bridge/README.md), which uses Mathlib, and the modules of other notes. Beneath the main statement, about forgery against the binaries in quorum-65, sit [954 lines of definitions](statements/counts.out) of this note, and under them 734 of note 000014, 106 of note 000010, 135 of note 000007 and 4,792 of note 000015.

## Folders

The programs implement Moulin for an honest majority in two variants. Both run on [the lighter layer](../specs/moulin-lighter-layer.md), a cheaper form of Moulin's signing steps. *Moulin on a quorum* can sign with any quorum of the parties that hold a [batch](../terms.md#batch) of prepared attempts. *Chained Moulin* cannot sign until all signers of the batch have answered. They share one [idea page](../ideas/test-hidden/moulin-quorum.md), one [specification](../specs/moulin-quorum.md) and [a static proof](../proofs/moulin-quorum.md). For Moulin on a quorum there is also [an adaptive proof](../proofs/moulin-quorum-adaptive.md). Two more folders hold small models of rules of [majority Moulin](../specs/moulin-majority.md), with [a proof file devoted to them](../proofs/moulin-majority-rules.md).

| Folder | Content | Modules | Theorems |
|-|-|-:|-:|
| [quorum-65](quorum-65/README.md) | Moulin on a quorum at ML-DSA-65: parties and the coordinator's decisions; static, quantum and adaptive bounds; [bounds over a random permutation](quorum-65/sponge/README.md) | 4,304 | 687 |
| [quorum-87](quorum-87/README.md) | the same at ML-DSA-87 | 4,269 | 648 |
| [chained-65](chained-65/README.md) | chained Moulin at ML-DSA-65; static bounds | 2,527 | 250 |
| [chained-44](chained-44/README.md) | the same at ML-DSA-44, with no theorem on shares | 2,478 | 239 |
| [models/findings](models/findings/README.md) | the choice of signer sets after a failure | 17 | 12 |
| [models/erasure](models/erasure/README.md) | the erasure of old shares after a resharing | 14 | 35 |

The Modules column also counts the shared modules and the modules of other notes that a folder builds. The folders below are common to all programs.

| Folder | Content |
|-|-|
| [shared](shared/README.md) | Lean modules that are equal in several programs |
| [tools](tools) | what build.py uses to print programs and to read and list binaries |
| [statements](statements/README.md) | the definitions under the main statements for a quorum, printed in one place and counted |
| [bridge](bridge/README.md) | theorems that join the programs to the main development, on Mathlib |
| [model-tests](model-tests/README.md) | tests on the instructions of the binaries, and one whole call on the model |
| [kit](kit/README.md) | test drivers and leakage tools |

The theorems are conditional on rules for callers and operators, written down in [RULES.md for a quorum](quorum-65/RULES.md) and [RULES.md for chained Moulin](chained-65/RULES.md). Each key, secret and stored share belongs to one program, and the theorems say nothing about two programs that share a key or secret. The customization string for cSHAKE256 is `pair ML-DSA-65 v1`, with 44 or 87 in place of 65 at the other parameter sets, and it is part of the protocol's bytes.

## Reading order

The main statement is the bound on forgery against the binaries of quorum-65. Read it in the following order:

1. [the game](quorum-65/lean/Moulin/Game.lean) and [the bound on the program](quorum-65/lean/Moulin/Stmt.lean), paired with [the static proof](../proofs/moulin-quorum.md#1-the-game);
2. [a call on the processor](shared/all/lean/Processor/Call.lean), with [section 2 of the proof file on machine code](../proofs/machine-code.md#2-the-machine) as a companion;
3. [the bound on the binaries](quorum-65/lean/MoulinBinary/Stmt.lean).

[One text file](statements/quorum-65-secure.txt) collects the definitions that the last statement reaches. For those of notes 000014 and 000015 it lists only the modules and their line counts. [THEOREMS.md for a quorum](quorum-65/THEOREMS.md) and [for chained Moulin](chained-65/THEOREMS.md) state the other theorems and their bounds and caps. An implementer starts from the bytes in SPEC.md ([quorum](quorum-65/moulin/SPEC.md), [chained-65 and -44](chained-65/moulin/SPEC.md)) and the rules.

## Layout

The program folders share one structure. Inside a folder, `lean/` contains the modules specific to that program. `moulin/` holds the printed C and Rust, the binaries, the calling program with the coordinator, a second implementation in Python and the tests. `orders.txt` names what the build prints, compiles, compares and runs. The checks and tests for the bounds over a random permutation are in the subfolders `sponge/` of quorum-65 and quorum-87.

The Lean text of a program is the union of the folders under `shared/` that its part of [claims.txt](claims.txt) names and the program's `lean/`. A module is named by its path below `lean/`, and one name may refer to different modules in different programs, so each program is built in isolation. Games and statements at the level of the program go in `Moulin/`, those at the level of binaries in `MoulinBinary/`, the typed model of the protocol and its reduction in `Model/`, calls and runs on the processor model in `Processor/`, the compiler and the small machine in `Small/`, and the statements on the relation of runs in `Steps*/`. [The map in shared/](shared/README.md#directories) shows all directories. The two models under `models/` do not use the shared modules.

A program also builds modules of other notes, namely the standards (`Standards`, `Forms`, note 000014), the processor model (`Isa`, note 000015), the step under the conventions, the core of the small machine and the standards' forms on lists (`Machine`, `Small`, `OnLists`, `Keccak`, note 000007), and distributions and programs with oracles (`Base`, [note 000010](../../000010-single-framework/README.md)).

[The credits](../credits.md#routines-in-the-code) name the sources of the generators of test inputs.

## Reading the binaries

A single command prints a binary as assembly in its vendor's syntax, here the binary of a quorum-65 party for x86-64:

    python3 tools/listing.py quorum-65/moulin/binary/gen/x64 quorum-65/moulin/gen/c/prog.c

The statements of the printed C appear as comments where their code begins, with the registers that hold their variables. Where the code does not follow the text line by line (loops in vector lanes, words read or written in one access), the text comes first. Instructions that address memory name the array, table, variable or argument, if there is a name. Every entry comes in two forms; the global label leaves the party's store (the arrays `pub` and `sec`) in memory, while the local label `m_wiping_`, which nothing calls, also wipes it.

LLVM disassembles `image.bin`. The places and names come from `image.map`, which the compiler writes by following the validator's steps alongside the program's statements ([ToolList.lean](shared/all/lean/Small/ToolList.lean)). [listing.py](tools/listing.py) joins the two and fails unless each procedure shows the statements of its function in the C, all and in order, and the GNU assembler, run on the text, reproduces `image.bin`. It accepts the map's places and names unchecked. The comments are a reading aid; no theorem depends on them. [Note 000007](../../000007-verified-ml-dsa/code/README.md#reading-the-binaries) lists its binaries with the same two files and shows an excerpt.

| quorum-65 | lines, rounded |
|-|-:|
| the parties' program, without its proofs (MoulinProg, Prog.Code, Kem.Code, KeccakProg); what the coordinator's programs add | 7,700; 1,600 |
| the lowering, without its proofs: Lower, LowerC, VecDef, WideDef | 800 |
| the validator, without its proofs: Walk, Num, Norm, TopDef, both Glue | 840 |
| register allocator, encoders and files, untrusted: ArmEnc and Tool\* but ToolList | 1,500 |
| map and listing: ToolList, listing.py | 350 |
| printed C of a party; of the coordinator for batches; for online phases | 10,900; 8,000; 3,200 |
| listings for x86-64, in this order (binaries of 457, 341 and 101 kB) | 99,600; 74,200; 25,100 |
| listings for AArch64 (334, 246 and 79 kB) | 92,400; 67,200; 24,000 |

A party's binaries in the other folders are between 321 and 457 kB.

## Basis of the theorems

A folder's *listed* theorems are those in its part of [claims.txt](claims.txt), which holds the results and the witnesses and controls for them. [The shared checks on Lean proofs](../../../tools/lean/README.md) read this file. The listed theorems use only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. No module in the build uses `sorry`, `native_decide` or `bv_decide` or declares an axiom, nor does any listed theorem have an opaque, partial or unsafe definition of ours under its statement or proof. The kernel itself evaluates the checks on the bytes of the binaries, and compiled code plays no part in them.

No statement counts steps of a processor or rounds of a loop. Runs are [a relation](shared/all/lean/Processor/Call.lean), and a call that never returns has no run and counts as a fault. The theorems on single calls exclude such a fault, and each game scores it as a win for the adversary. This shows that a call ends, and not how soon. The games take [a program chosen by its property](shared/all/lean/Processor/Stmt.lean), to ask the oracles and give the events of a call, and [such a program exists](shared/all/lean/Processor/Finite.lean). The `Steps*/` modules state the main theorems a second time, on the relation itself and, for the games over oracles, for every program that gives the events of the calls that end. [Section 6 of the proof file](../proofs/machine-code.md#6-runs-without-a-count-of-steps) names these theorems.

[basis.txt](basis.txt) classes each definition under a statement that recurses on a number or runs over a range. Most numbers are lengths, indices or counts that a standard or the protocol fixes. The following are bounds.

- Here the samplers of FIPS 203 and 204 read streams of bounded length. Section 6 of the proof file states these bounds, which basis.txt lists as trusted.
- One test has a bound on its depth: [`entry_closes`](shared/all/lean/MoulinProg/Static.lean), and `closes` for the coordinator's two programs, recurse on the text of an entry to depth 200, and the test is false beyond it.
- The leakage transformers take from the hints that the compiler writes for the validator a count of instructions (`decodes`) and a depth of calls (`leaks`); `carried` shows that these suffice.
- The solvers follow a key at most four steps up to its hedge (`chain`); by reading, three suffice.

The checks pin statements down without judging them. [claims.lock](claims.lock) records a hash of each listed statement along with all the definitions beneath it; whether those definitions say what is meant shows only on reading them.

## Changed statements

The stage `mutants` tests whether the proofs, witnesses and controls notice a small change to a definition. It draws changes by a hash of their text:

- 100 per folder from the games, the statements on programs and binaries, the parameters and hashes taken from the standards, and the two models;
- 40 from the definitions of calls on the processor and of ML-KEM and ML-DSA on lists, which all programs share;
- 60 from the statements in bridge/quorum-65.

It also plants [25 hand-written faults](mutants.txt) on both sides of the bridge, and 42 in the calls and in the definitions that take the standards. [survivors.txt](survivors.txt) lists every change that goes unnoticed, each with a reason; in 18 rows the change is undecided because a proof runs into a limit of Lean. A failing proof shows only that it used the old text. The stage omits the statements about the coordinator, about honest runs and about one oracle, the hard problems, the statements on printed code, and two short modules that bind the shared definitions to the oracles ([Run](shared/all/lean/Steps/Run.lean), [KemDef](shared/quorum/lean/Sponge/KemDef.lean)).

## Checking

[The note's check.sh](../check.sh) runs the stages below at its levels. A single stage runs on all folders, or on those named:

    ./check.sh STAGE WORK [FOLDER...]

[check.sh](check.sh) works in a folder `WORK` outside this tree, shared by the stages, and runs `JOBS` processes (one per core by default).

| Stage | Check |
|-|-|
| `build` | each module that claims.txt reaches compiles from source ([build.py](build.py)) |
| `audit`, `basis`, `lock` | axioms and opaque definitions, recursion on numbers against basis.txt, and the hashes in claims.lock |
| `replay` | Lean's kernel accepts each module again |
| `kernels` | con-leche and nanoda accept each theorem of the built modules, and the theorems of libraries that these use, [in slices](../../../tools/lean/README.md#other-kernels) |
| `mutants` | [changed definitions and statements](#changed-statements) are noticed |
| `generated` | the C and Rust in the tree equal what is printed from the programs; the binaries for both processors equal the bytes under the theorems and the output of llvm-mc; the compiler writes them again with their maps and hints, and the [listings](#reading-the-binaries) assemble to the same bytes |
| `signs` | the printed code and the binaries for the processor at hand sign, and a stock verifier accepts |
| `statements` | the texts in statements/ against the build, and the counts of lines, theorems and modules that the pages give exactly, against these texts and the sources ([quoted.py](statements/quoted.py)) |
| `models` | [the instructions of the binaries and one whole call](model-tests/README.md) on the processor model |
| `tests-quick`; `tests-full`, `tests-calls`, `tests-tools` | the short tests of the programs, and the three parts of the full tests, on the printed code and on the binaries for the processor at hand; no proof is built |

An interrupted build picks up where it stopped, reusing from the other folders in `WORK` each module whose source, along with every source below it, is identical. `python3 build.py FOLDER WORK --compile` builds only the compiler and takes its one step, in a few minutes. After the compiler changes, [adopt.py](tools/adopt.py) puts this step's output into the tree.

Building one program from source uses about 7 core-hours (17 to 35 minutes on 48 cores), its replay 3 to 5 more, and 2 to 4.5 GB of disk space. A handful of modules need as much as 8 GB of memory each, so allow 2.5 GB for each job. Both other kernels accept every theorem of the modules of the four programs, of their folders in bridge/ and of the two folders in models/, in slices. For a program on a quorum this takes about 25 core-hours, up to 7 GB for a process and up to 50 minutes for a slice. On 48 cores, each part of the full tests of one program lasts under an hour.

The checks run what they build. Because tests can leave files beside their scripts, they run in a second copy of the tree, never in the copy from which a party is built ([D1](quorum-65/RULES.md#d1)). The tests ran the x86-64 binaries on Xeon and EPYC servers and the AArch64 binaries on an Arm virtual machine that reports part 0xd41. Some tests of the quorum programs ran on a Xeon of the Cascade Lake line and the Arm virtual machine. The results of each program are in its `moulin/tests`: [quorum-65](quorum-65/moulin/tests/README.md), [quorum-87](quorum-87/moulin/tests/README.md), [chained-65](chained-65/moulin/tests/README.md) and [chained-44](chained-44/moulin/tests/README.md).

## Requirements

The scripts run on Linux, on x86-64 or AArch64.

| Tool | Use |
|-|-|
| Lean 4.34.1, through elan ([lean-toolchain](lean-toolchain)) or named by `LEANROOT`; no Mathlib | proofs, printers, tests of the model |
| Lean 4.35.0, unpacked and named by `LEAN435` | the two other kernels |
| Mathlib's compiled files, from `lake exe cache get` in [lean](../lean/README.md#how-is-it-built-and-checked) | bridge |
| Python 3.13 with [requirements.txt](requirements.txt) | build.py itself needs no package; runs and tests need them |
| gcc 13, GNU binutils (as, objdump, objcopy) for both processors, llvm-mc and llvm-objdump of LLVM 18 | printers, comparison and listings of binaries, runs and tests |
| make, flock; Rust 1.99.1, through rustup ([rust-toolchain.toml](rust-toolchain.toml)) | runs and tests |
| clang with its sanitizer runtime (compiler-rt), llvm-mca and llvm-objcopy of LLVM 18 | some runs and tests |
| Bouncy Castle with a JDK; `BC_JAR` names the jar | optional: a second stock verifier |
| NIST's ACVP vectors for ML-KEM, [fetched as those for ML-DSA](../code/common/mldsa/vectors/README.md#the-full-set); `ACVP` names the folder that holds `ML-KEM-keyGen-FIPS203` and `ML-KEM-encapDecap-FIPS203` | optional: tests of the printed ML-KEM |
