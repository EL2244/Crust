# Calls on the processor model

The theorems about machine code take a binary as bytes and run it on the model of x86-64 and AArch64 in [note 000015](../../../000015-processor-model/README.md), which fetches and decodes instructions from its memory. A few short files define a call on this model. This folder tests them: whole calls of the binaries run alike in the model and on processors, short programs check that the definitions refuse wrong code, and planted errors test the tests. The section on [timing](#timing) compares the observer with what vendors promise.

- [Machine/Step.lean](../shared/Machine/Step.lean) names the registers of the two C conventions and the observer, which has all rules of the model except those on reloads and vector multiplication. A step faults if its instruction is not among the forms listed in [Forms.lean](../shared/Machine/Forms.lean), leaves its ranges of memory or changes a register that does not show (apart from clearing the bits above 128 of a vector register it writes on AArch64).
- [Call](../common/Processor/Call.lean) sets up a call to an entry (key generation, signing or verification), handles the binary's *calls out* and checks the return. The [shell](../../code/README.md), the unverified C code around the binary, receives each call out through one of its two callbacks, the one for a declassified value (a *reveal*) or the one for the result (the *reply*). Calls of SHAKE (*hash calls*) can go to the oracles of a security game.

The proofs and the compiler's validator compute with a [small machine](../shared/Small/Core.lean) of 18 operations on natural numbers. An instruction of the model is read as one of its operations ([X64](../shared/Small/X64.lean), [A64](../shared/Small/A64.lean)), and a [theorem](../shared/Small/Bridge/Step.lean) shows that each of its steps is a step of the model, with leakage that is a function of its own. Statements do not rest on the meaning of this machine; the leakage transformers they name, maps from the leakage of the program to that of a binary, read its operations.

## The models in this repository

| notes | theorems are stated on | proofs compute with |
|---|---|---|
| [000003](../../../000003-fast-mlkem-mldsa/lean/README.md) | the model of note 000015 | its symbolic executor |
| [000004](../../../000004-fast-frodokem/lean/README.md#machine-models) | the model of note 000015, on bytes | a working model made of its evaluators, bridged by a theorem |
| this note and [000001](../../../000001-threshold-ml-dsa/proofs/machine-code.md#2-the-machine) | the model of note 000015, on bytes, with calls out and hash calls | the small machine, bridged by a theorem; both notes import it from here |
| [000002](../../../000002-fast-p521-p384/README.md) | the model of note 000015 | its symbolic executor |

Note 000015 relates its model to the Sail models of both architectures by theorems and tests it against processors. Each claim of constant time names the rules of its observer.

## Single steps

Single instructions are tested in note 000015, [as text](../../../000015-processor-model/test/README.md) and [as bytes](../../../000015-processor-model/test/bytes/README.md). The tests on bytes include each distinct instruction that the entries of our binaries reach, 3,202 on x86-64 and 3,434 on AArch64.

A processor cannot confirm what a step shows or which ranges it may use. [Runs/Shows.lean](../common/Runs/Shows.lean) proves these properties in other words, for the claims that test the definitions of the machine ([Pins.lean](../common/Pins.lean)). When any one of 57 errors from [plants.txt](plants.txt) is planted in Step.lean or Call.lean, one of these proofs fails.

## Whole calls

[call.c](call.c) places a binary, its arrays, workspace and stack at random addresses in random memory and calls an entry through the declaration in `mldsa.h`. Caller and callbacks alike are compiled C and fill every register with junk, so it is the compiler that decides where arguments go, how the stack is aligned and which registers come back. The state at the entry is captured from the processor. [Calls.lean](Calls.lean) checks that it meets `Call.Ready`, the model's conditions on a call, and runs the model from it with `Call.move`, the step of the relation `Call.Runs`. For speed, [Fast.lean](../tools/Fast.lean) keeps registers and memory in arrays and decodes the image once.

There are 54 calls for each architecture: all entries of the binaries for the three parameter sets, with good and damaged signatures and inputs of wrong length. At each call out we compare reveals and replies, registers, flags and memory outside the stack; after it, the registers; at the return, registers, flags and all memory. The model runs each call a second time with each hash call as a single step answered by an oracle, and then memory is compared at the return only. Nine calls (key generation, signing with early abort and verification) are followed instruction by instruction, about 30 million steps, which also compares addresses, general registers and the depth of the stack. The comparison leaves out x18 and the upper halves of v8 to v15, which do not show. The flags PF and AF, which the model leaves out, are compared through the word that stands for them in Step.lean.

Nothing differs. The model ran against one machine of each architecture, and the same calls gave the same output on each of these processors: Cascade Lake, Ice Lake, Emerald Rapids, Zen 2, Zen 3, Zen 4, Zen 5, Neoverse N1, Neoverse V1, Neoverse V2 and an Arm virtual machine that reports part 0xd41 ([results.txt](results.txt)).

Correct binaries cannot tell us whether the model refuses wrong ones. Short programs test that, 75 for x86-64 and 107 for AArch64. Some of them clobber one register each and have to fault if compiled C preserves that register, and to end otherwise. The programs in [probes.txt](probes.txt) reach the edge of each range, of the stack and of the rules for calls out and hash calls, and one step past it; they also write to registers that do not show and run instructions that are not listed. Their expected verdicts follow our reading of the rules. Programs that keep the rules and make no hash calls also run on the processor. Every error planted in Step.lean, Call.lean and `Call.move` is caught (86 for x86-64, 95 for AArch64).

## Timing

The claims assume that time depends only on what the observer shows. Vendors promise less, namely data-independent timing for the instructions they list and in certain modes. From Ice Lake on, Intel's promise holds in a mode that only the operating system can set. Arm's holds under the DIT bit, which the shell sets where the kernel reports it and which N1 lacks. We know of no such list from AMD.

The binaries use 79 forms of instruction on x86-64 and 85 on AArch64. For each, [forms.tsv](forms.tsv) records whether a secret reached it and whether the vendor lists it, per Intel's list and Arm's pages as read in notes 000002 and 000003. Of the forms on secrets, `rol` (in Keccak-f) is not on Intel's list. Six AArch64 forms on secrets are not compared with Arm's, namely stores and the load of 8 bytes with an index register, and `lsl` by a register.

[Taint.lean](Taint.lean) follows the secrets on the small machine through 51 calls of each binary, which run 97% of the instructions, and takes revealed values as public. No secret reached an address, a jump, a shift count or a division, and secret factors of 64-bit products stayed below 2^32. The AArch64 binaries load secrets of less than 8 bytes through a vector register (`ldr` into v16, then `umov`). Taint.lean finds no such load into a general register, and no theorem covers this rule.

[Chapter 13 of note 000002](../../../000002-fast-p521-p384/writeup/13-constant-time.md) discusses effects that go beyond the vendors' lists. Our observer captures none of them, although the model has rules for two, the operands of vector multiplications and reloads.

- *Vector multipliers on Ice Lake* read the MXCSR flags. The binaries have no vector multiplication.
- *Reloads on Ice Lake* can take a time that depends on the value, unless speculative store bypass is disabled. Each x86-64 binary has 116 moves of 1, 4 or 8 secret bytes from base plus constant into a general register. Of these, 95 come within 1,000 instructions of their store from a general register, all in Keccak-f. The [timing tests](../../bench/ct/README.md#timing) detect no effect from them.
- *On Zen 3 and 4* time followed secrets where loaded words reached addresses or jumps without an `lfence` between. Hence the compiler reloads pointers, counters and arguments from the frame through xmm15 (`movq`, the SSE2 encoding of the load that note 000002 uses for this purpose). Entries and calls out are fixed patterns that keep plain loads. Words loaded into general registers still reach 25 to 26 addresses and 40 to 42 jumps: values that are public or revealed (ExpandA, the accepted half-bytes of ExpandS, c̃ in the quick form, verdicts, hints, all of verification), the arguments that an entry takes from the stack, the table of callbacks, and the address of the workspace at the end of a call. Taint.lean counts them, leaving out return addresses, the arguments of callbacks and the registers that callbacks restore. No theorem covers this rule. The binaries pass the timing tests on both cores; a build that swaps these reloads for plain loads does not.
- *Data-dependent prefetchers* (Apple M2, Emerald and Granite Rapids) follow stored words that resemble addresses. The binaries have no countermeasure, and this note does not test for the effect.

One transient effect comes from speculative store bypass. A call writes its arguments into the next frame, whose words can still hold secrets from an earlier frame, and the callee reloads the arguments a few instructions later. A load that speculatively passes the store gets the old word, which is then used as an address. Compiled C does the same with its spills. A4 excludes this, no test here checks for it, and the shell leaves it to the host to disable the bypass (SSBD). Note 000001 [probes its own binaries](../../../000001-threshold-ml-dsa/bench/ct/README.md#secret-words-as-addresses) for secret words used as addresses and finds them on all eleven cores tried. Under SSBD no call shows them on ten of these cores; on Zen 2 most cases persist.

## What no test shows

The tests compare values. They do not show that time depends only on what the observer sees, and they leave out transient execution, data-dependent prefetching, interrupts and other threads. The tests in this folder do not see the leakage of a hash step, the step for a permutation, the junk that a call out leaves on the stack and outside the ranges of the call, or a condition dropped from `Call.Ready`, which would only make the theorems harder to prove. The C conventions are those of GCC 13 on Linux.

## Running

`JOBS=12 ./run.sh WORK` runs the calls and the planted errors on the local processor, stores the table of forms in WORK and records the counts in results.txt. This takes between 10 and 30 minutes on 12 cores. The requirements are Lean, a C compiler with a static C library, binutils, Python 3, llvm-mc, Linux and ptrace for a program's own children.

On the same machine, `./run.sh WORK pack` then writes an archive with static programs and digests of the results. On another Linux machine of that architecture, `./run.sh work calls` in the unpacked folder needs neither Lean nor a compiler. `./run.sh WORK merge FILE` takes over the results.txt that it writes.
