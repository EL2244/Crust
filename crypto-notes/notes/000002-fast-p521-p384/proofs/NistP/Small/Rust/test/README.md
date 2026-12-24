# Tests of the LLVM IR parser

The [theorems](../../README.md) of [this note](../../../../../README.md) that read our [C and Rust implementations](../../../../../code/small/README.md) of P-384 and P-521 as LLVM IR trust [our parser of LLVM IR](../../Check/Llvm.lean) and the [semantics](../../../Edge/README.md) it reads the IR into. These tests run the parser's output in that semantics and compare the results with LLVM's interpreter and with compiled code, and mutants of the parser and of the semantics measure what a subset of them detects.

No case checked against LLVM's interpreter gives a different value, and the runs against compiled code show no differing value either. In 26 cases with undefined behaviour the parser returns a value; each of them falls into a class of known causes listed in `known.txt` (e.g. metadata that is not read). In about a tenth of the cases a value is expected and the parser gets stuck in at least one of its settings ([table](#against-llvms-interpreter)). Except in one setting, which treats uninitialised bytes as secrets, these runs discard the trace (the addresses and values on which timing may depend) and leave what an observer sees untested.

Both the program that calls LLVM's interpreter (`ubi.cpp`) and most of the case generators are independent of our parser and can be reused with other semantics of LLVM IR.

## Against LLVM's interpreter

`differ.sh` runs the parser against the interpreter of LLVM 23 (llubi). Compiled code on x86-64 is used to check the interpreter or, in cases where the interpreter gives no outcome, to replace it (220,153 cases, no difference).

A *promise* is a flag, attribute or piece of metadata in the IR (noalias, for example) that a case may either keep or break. Each case is run in up to five *readings*, which are settings of the parser:

- new bytes 0 (the byte that fills new objects, undef and poison);
- new bytes 0xa5;
- aliasing promises checked;
- flags as tests (nuw and nsw on add, sub, mul and shl are tested like any other promise, as in the theorems on timing);
- uninitialised bytes as secrets.

A run is *stuck* if it produces no value or, in the last reading, is not shown to hide these bytes from an observer. For a case without a fixed value (undefined behaviour, for example), a stuck run is counted as *refused*. The record does not include the long cases (complete calls on test vectors). Its [387,789 cases](results.txt) end as follows.

| cases | outcome |
|---|---|
| 226,158 | equal |
| 115,166 | refused where no fixed value is expected |
| 6,869 | such cases, refused only in some readings |
| 39,518 | stuck, in at least one reading, where a fixed value is expected |
| 52 | a value, where the expected value depends on undef or on addresses |
| 26 | differences: a value where the behaviour is undefined, all in the classes of `known.txt` |

A difference is either a value that disagrees with LLVM's or a value in a case where LLVM finds undefined behaviour or poison. A value of the second kind is counted in the third row instead if, in that case, the reading that checks aliasing promises is stuck (6,569 cases) or the reading that treats uninitialised bytes as secrets refuses the run (300).

The parser can get stuck in cases for which LLVM gives a value, for instance on forms that are not read, on intrinsics that overflow, and on poison that is produced but left unused. Runs with aliasing promises checked leave out whole test vectors on the portable interpreter (the Rust code that runs the [bytecode programs](../../../../../code/small/MACHINE.md) without assembly), since those make more calls than that reading can count.

The cases have these sources:

- the texts in `ReaderTest`, `hand/` and `extra.txt`;
- LLVM's tests for llubi;
- each operation with each flag on edge values, addresses, accesses, layouts, promises, random functions and random nested calls (`shapes.py`);
- randomly generated Rust and C (`fuzz.py`, `cfuzz.py`);
- most functions of the Rust implementation (its crate) and of the C implementation that are in the IR outside `Cpu/` (the folder on feature detection), on random and edge words; the [further calls](../../../../../code/small/C.md#further-calls) among them are the three on secrets and fastp_extend;
- the drivers (wrappers acting as callers of the Rust implementation) on test vectors, with the portable interpreter or, in its place, a stand-in function, on curves without [routines](../../../../../code/small/MACHINE.md#routines) (`wrap.py`); these are long cases, which `LONG=` leaves out.

`ubi.cpp` calls the library of llubi. For it, `oracle.py` writes out the intrinsics for carries as plain operations and removes empty assembly and prefetches. For promises outside llubi's scope (aliases, effects, conventions, linkage) the expected outcome follows from the construction of the case.

## Other tests

| file | test | result |
|---|---|---|
| `fuzz.py`, `compare.sh` | random Rust functions, lowered to IR for both targets (x86-64 and AArch64), optimised further, and, with `OTHER` set, lowered by a second rustc (a toolchain with llvm-tools), with the compiled code as the reference | [20 seeds](results.txt), 19,200 runs for each lowering: no value differs and the 1,102 panics are stuck; 4% more are stuck when lowered like the Rust implementation's crate (also by nightly-2026-02-27), 57% after four further passes on x86-64 and 90% after O1 on AArch64 |
| `vectors.sh`, `Rustrun.lean` | the Rust implementation with its portable interpreter, as parsed IR run in our semantics, for both targets, on 17 test vectors for each curve, two of them also with a prepared key and a prepared peer (a key's verification tables and a peer's ECDH tables, computed once and kept) | [no difference](results.txt) |
| `../ReaderTest.lean` | short texts with their expected values, and texts on which execution must be stuck | pass |
| `../Promises.lean` | 572 texts from `promises.py`, each run with a promise kept and broken, against the outcomes on which `differ.sh` found agreement (`control.py`; no such outcome for the broken promise in 78 texts, for the kept one in 187, for either in 32 of these); forms that show a secret to the observer and forms that do not | pass |
| `../Junk.lean` | new objects, undef and poison filled with the byte 0xa5 rather than with 0 | a sample of the checks on results passes on ifma521 and neon384, the backends for IFMA on P-521 and NEON on P-384, and for prepared keys on ifma384; prepared keys on P-521 are left out, since the checker of results, the one that the theorems use, cannot follow the word in which the point ends |
| `../Readings.lean` | the Rust implementation with noalias, readonly and nocapture checked (ifma521 and neon384, where verification is only shown to end on one input; the calls on keys and nonces of portable P-384), and its four calls on keys and nonces with uninitialised bytes as secrets, on curves without routines; not the further calls | pass |
| `../faults.py`, `../tuned_faults.py`, `../../Port/faults.py` | 165 faults injected into rust/src over the assembly (most over mulx384, the backend for `mulx` on P-384, and none over ifma128), 26 more around the calls of routines and in `new` for all `cpu` of a class (x86-64, three backends, results only) and 103 over the portable interpreter, together with 11 harmless changes to each of the first and the last, and each case (72, 8 and 42) on the unchanged code | faults rejected; changes accepted |
| `../refused.py` | changes to the Rust implementation's crate, its manifest and its assembly that `lower.py`, the script that prepares the crate's LLVM IR, has to reject | rejected, either by its tests or by a rustc error |
| `mutate/` | mutants of the parser and of the semantics in `Edge/Core` against `ReaderTest`, `TestCore.lean`, the texts in `own.txt`, random C and samples of the cases of `differ.sh` ([record](mutate/mutants.txt)) | of those that compile, 4,762 of 5,624 in the parser and 406 of 413 in the semantics detected (a wrong value or a stuck run; for 106 of the 406, a proof in `Edge/Sim` that fails); the others were classed, on reading, as equivalent, stricter, at the size limits, serving drivers only or, in one case, excluded by another proof |

`differ.sh`, `compare.sh`, `vectors.sh` and `mutate/run.sh` list their arguments in their first lines, and the stage `refused` of [`check.sh`](../../README.md#checking) builds the four Lean controls (`ReaderTest`, `Promises`, `Junk` and `Readings`).
