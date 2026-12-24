# Test drivers and leakage tools

The test scripts in all folders draw on these common tools. They are launched from `moulin/tests` inside a folder, and the README there reports the results, as [for quorum-65](../quorum-65/moulin/tests/README.md).

## Drivers

The drivers [procs.c](drv/procs.c) and [procs.rs](drv/procs.rs) read arguments as lines of hex and call an entry or a single procedure of the printed C or Rust on them. They then print the events and outputs of that call. `build.sh GEN OUT [variant...]` ([build.sh](build.sh)) compiles them with gcc, clang and rustc at a range of optimization levels and with sanitizers, while [impl.py](impl.py) is their Python interface. [kem.py](kem.py) cross-checks the printed ML-KEM procedures with the Python package `cryptography`. If `ACVP` is set to a folder of NIST's files, it also checks them against those vectors.

## Calls of the tests, replayed

On calls of every kind that the other tests make, the group `calls` of `all.sh` compares the printed code with the proved binaries, and the printed C with the printed Rust. [tapes.sh](calls/tapes.sh) reruns those tests on a copy of the printed C in which [mark.py](calls/mark.py) has marked each loop, condition, comparison and result. A call that sets a new mark is written to a tape together with its stores ([record.h](calls/record.h)). After that the script changes inputs of these calls, guided by the values that the call compared, and keeps any changed call that sets a new mark.

| Program | Fails if |
|-|-|
| [play.c](calls/play.c) | a reveal, a reply or a store at the commit or at the return differs from the binary's, also when the commit fails; a call writes an input or passes the end of an array; a party's call leaves more than zeros in the workspace, or more than 400 bytes on its stack |
| [answers.py](calls/answers.py) | a procedure in C answers otherwise than in Rust, on recorded arguments of up to 256 kB and on changes of them ([vary.c](calls/vary.c)) that Rust with checks does not refuse |
| [tables.py](calls/tables.py) | a table of constants differs between C and Rust, or a procedure that the coordinator shares with the parties differs between their prints |

These comparisons catch faults of a printer or a compiler. A fault of the program itself is present in every build, and can be shown only by the proofs and the second implementation in Python. The coordinator's own procedures have no printed Rust; in these comparisons nothing but the binaries checks them.

## The hand-written C

[coordmath.py](coordmath.py) compares the arithmetic, hashes and encodings of the coordinator with Python. [lengths.py](lengths.py) hands it messages of wrong lengths in each round. [left.sh](caller/left.sh) builds the calling program with a look at its secret buffers, its stores and one vector register at each call out ([left.c](caller/left.c)), and compares what it finds with the list `tests/left.txt` of the program. [parts.sh](caller/parts.sh) tests single functions of both programs with system calls that fail, clocks that jump and links that misbehave ([parts.c](caller/parts.c)).

[caller/checks.py](caller/checks.py) compares the proved tests of the calling programs, as printed C and as binaries, with a reference in plain C written independently of them ([quorum.c](caller/quorum.c), [chained.c](caller/chained.c), [old.h](caller/old.h)) and with Python's hash functions. Its cases are well-formed calls with up to three changes. [drive.c](caller/drive.c) runs them on arrays of exact lengths, under sanitizers or, with the secret inputs marked, under valgrind.

## Changed code

[mutants.toml](../../mutants.toml) draws small changes of the printed C and Rust and of the C in `caller/` blindly, with [the shared tool](../../../../tools/mutate/README.md); the test stages that judge them live in [mutants/](mutants). `fixed.sh PROGRAM` first makes the traces, tapes and builds that no change touches. Of 2,247 changes, 171 do not build or give the same program, 1,835 fail a test, 10 make a test run past the time limit set by the tool itself, and 231 pass all tests. [mutants-survivors.txt](../../mutants-survivors.txt) records a reason for every change that the tests miss, and [results](../../results) holds the counts. One failing stage suffices, and the stages of the hand-written C give each of their rows two tries. A test that exceeds its limit on processor time or memory counts as failed. The same holds for a stage that `timeout` ends in mutants.toml, which places a change that makes such a stage wait for ever among those that fail a test.

The sample covers part of the possible changes. The draw picks one to four changes from each function and two or eight from each table, plus all checks, wipes and changes of `glue.c`; of these it retains between 3% and 55%, more for quorum-65 and chained-65 than for their twins. Procedures that the coordinator's printed code shares with the party's are changed only in the party's. Files that the twins share byte for byte with the larger samples, headers of declarations and constants, and the helper functions of the calling program's printed tests (hashing, wiping, barriers) stay unchanged. No call of `free` is deleted. The stages run a chosen part of the tests of each program. Since they do not test leakage, the removal of a barrier against compilers passes them. Every change is judged on x86-64. Those in `steady`, `clear_wide` and `linked`, which differ by architecture, also run on AArch64. The records of the calling programs of quorum-65 and chained-65 join both runs.

## Vectors for ML-DSA

The programs hold the parts of ML-DSA that a group needs, without a complete KeyGen, Sign or Verify. [dsa.py](dsa.py) joins the printed procedures into the three algorithms and runs them on [the full set of test cases](../../code/common/mldsa/vectors/README.md#the-full-set). The procedures are the sponge, SHAKE, ExpandA, SampleInBall, the NTT and the products, packing, the public key from $`\mathbf{t}`$, the hints, the test on $`\mathbf{z}`$ and the assembly of a signature. The script supplies the rest: the samplers of secrets, the calls of ExpandMask, the forming of $`M'`$ and $`\mu`$, Decompose, UseHint, the reading of a hint, the tests on low bits and on $`c\,\mathbf{t}_0`$, and the rates, suffixes and padding of SHA-3 and cSHAKE. Since the printed cSHAKE256 has a fixed customization string, it is compared with the sponge on that string rather than with vectors.

Each signature whose message is known is also passed to `j_asm`, the entry that assembles a signature. A valid signature has to come back byte for byte. On an invalid one the reply has to be empty or pass a verifier built on the second implementation in Python, which itself matches the verdicts of the vectors. The same holds when one coefficient of $`\mathbf{w}_1`$ of a valid signature is moved to a value that no hint reaches.

`dsa.sh CASES WORK` ([dsa.sh](dsa.sh)) does this for quorum-65, quorum-87, chained-65 and chained-44, on C with and without sanitizers, on Rust with checks, and on the binaries, which these cases enter only at `j_asm`. No case fails [on x86-64](../../results/vectors-x86_64.txt) or [on AArch64](../../results/vectors-aarch64.txt), where `j_asm` handles 624, 666 and 679 signatures at ML-DSA-44, 65 and 87. Because the caller tests lengths, the 14 cases of each set with a wrong length of key, signature or context do not reach the procedures. Each of [20 planted faults](dsa-plants.txt), 19 in the C and one in the binary, makes a case fail in each program. These cases are not run through the coordinator's programs. In the C of quorum-65 and quorum-87, the procedures that they share with the parties have identical text.

## Leakage tools

The tools in [ct/](ct) check machine code for leakage, covering compiled C and Rust and the proved binaries. [runner.c](ct/runner.c) executes each call in a recorded scenario once and logs what it reveals. It then executes the call again on other secrets with those reveals replayed. [run.py](ct/run.py) compiles the code several ways on x86-64 and applies the methods below.

| Method | Test |
|-|-|
| `static` | the assembly text matches the object, no call leaves the code except those on a short list, and each load or store that llvm-mca knows is traced or has a fixed address |
| `asm` | traces of blocks, addresses and operands of variable-time instructions are equal on all secrets ([rewrite.py](ct/rewrite.py), [x86.py](ct/x86.py)) |
| `halves` | the same with the upper halves of the factors of 64-bit products and the amounts of shifts by a register (`CT_HALVES=1`) |
| `shadow` | taint tracking on the compiler's instructions, with the share of blocks that ran ([shadow.py](ct/shadow.py)); needs AVX-512 |
| `residue` | stack, workspace and public store after a call do not depend on secrets; the calls after which registers do are counted |

[text.py](ct/text.py) converts an x86-64 binary to the assembly text that these methods use. [arm.py](ct/arm.py) places the events of a trace in an AArch64 binary, with or without a planted leak. `scen.py`, which writes the scenarios, and the scripts `run.sh`, `arm.sh`, `depth.sh` and `plants.sh` are found in `moulin/tests/ct` within each folder. A result holds for the build and the paths that ran.
