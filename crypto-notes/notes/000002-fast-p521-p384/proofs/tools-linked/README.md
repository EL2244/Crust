# Testing the processor model on linked code

The theorems of [this note](../../README.md) about the assembly for P-384 and P-521 hold in the processor model of [note 000015](../../../000015-processor-model/README.md). That note tests the model form by form. This tool tests it by comparison with real cores, running the code that the theorems concern: the shared assembly of the [C and Rust implementations](../../code/small/README.md) and the assembly of the [Go implementation](../../go/README.md), apart from one loop of zero stores (`drainSlowly`). It runs single instructions from random states, taking them from the distinct lines of the shared assembly and from the linked bytes of the Go assembly. It also runs whole calls step by step, in the linked programs of the [C implementation](../../code/small/C.md) and of the Go implementation. The comparison is itself tested by *controls*, which inject faults into the model and its parser of assembly. The results for each processor are in [the record](results.txt). The closing section lists what is not tested, beginning with timing and with the observer, the part of the model that records what timing is assumed to depend on.

## Results

On seven x86-64 cores and three Neoverse cores, each running the instruction forms that it has, the record counts no difference between model and processor outside two cases that the model omits on AArch64. These are a tag in the top byte of an address (`tagged`) and pointer authentication with the keys enabled (the `-pac` rows). No control goes undetected, apart from changes that z3 shows to leave the meaning as it is, calls in which a changed store leaves the same bytes, and [four kinds of change](#controls) that the runs do not reveal.

The calls of the C implementation reach nearly all of the shared assembly: its [instruction handlers](../../code/small/MACHINE.md#bytecode-programs) and all sixteen [routines](../../code/small/MACHINE.md#routines), including the two [in floating point](../../code/small/MACHINE.md#verification-in-floating-point).

| | x86-64 | AArch64 |
|---|---|---|
| distinct lines (forms), run singly from 300 states | 42,528 (2,461) | 69,068 (3,195) |
| instructions with a meaning in the model | 102,152 | 85,253 |
| reached in calls on a core that has them all | 101,988 | 85,250 |
| steps compared on such a core, in a full run | 0.95 · 10^9 | 0.78 · 10^9 |

In this text a *form* is a mnemonic together with the kinds of its operands and its immediates; note 000015 uses the word for one line of assembly. Each branch runs twice, once to a near target and once to a far one. Most of the instructions that calls never reach decode bytecode instructions that a [backend](../../code/small/MACHINE.md#backends) does not have, and their lines still run singly.

Some outcomes are not counted as differences.

- For single instructions, three things are tallied separately: states in which only the model faults, accesses past the page of test memory that do not fault (all those in the record are under a mask or predicate), and instructions without semantics in the model. The traps `int3`, `ud2`, `brk` and `udf` have no meaning in the model.
- AMD's cores load bit 17 of the control register MXCSR, while the model faults.
- Arithmetic on doubles faults in the model whenever MXCSR differs from the value that the assembly sets or an operand or result is neither zero nor normal. On the lines of the shared assembly the record has no state beyond these two kinds in which the model faults and the processor does not, and no call meets one.
- `br` and `blr`, which occur only in the lists of forms from [the model's own tests](../../../000015-processor-model/test/README.md), set a field for branch protection that the model does not have. They are not counted as changing state outside the model.
- Instructions that a processor lacks, and assembly routines that run into them, count as absent.

The rows of the record come from [`all.sh`](#running) or the scripts that it calls, at the sizes that each row gives. On Ice Lake and Zen 4 the calls cover only part of the other methods (96 and 134 of the 174 programs of a full run). The record has each control on one core of each architecture.

The record also has the rows in which Lean's kernel evaluates `step`, the model's function for one instruction (mode `rows` [below](#modes)). For the shared assembly, these rows contain one line of each form. The proofs treat the Go implementation's assembly, except for the two functions that identify the processor, as four programs: `avx2` (the AVX2 routines), `slow` (the routine `drainSlowly`), `ifma` (the other x86-64 routines) and `neon` (those for AArch64). This tool does not run `slow`. The rows for `avx2`, `ifma` and `neon` are samples of 1,500, 2,000 and 2,500 instructions (variable `MOST` of `kernel.py`).

## Running

`hw` (`Hw.lean`, `hw.c`) launches a linked program under ptrace and single-steps its instructions on the processor. The model runs the program that the theorems concern, at the same addresses: `ifma`, `avx2` and `neon` of the Go implementation and the texts of the shared assembly for [x86-64](../NistP/Small/X86/machine.S) and [AArch64](../NistP/Small/A64/machine.S). In this way objdump, [the script that turns its output into text](../NistP/GoSmall/Asm/dump.py), the assembly parser and the instruction semantics are tested jointly. It needs note 000015 next to this one, Lean (without Mathlib), Go, a C compiler, binutils and Python with the z3 module.

    bash all.sh NAME [PERCENT]

builds `hw` (`build.sh`), links the programs and lists the address of each line (`lists.sh`), does every run below on this processor and fills in the rows `NAME` of [results.txt](results.txt) (`table.py`). It fails if a run does not end, a control is missed or anything differs outside `tagged` and the rows `-pac`. PERCENT scales the modes `each`, `whole` and `native` described below. It does not scale the calls of the C test program `drive.c` or the controls. `NOCTL=1` skips the controls and the rows for Lean's kernel (`kernel.sh`). `J` is the number of processes. With `J=12`, the calls of `drive.c` take up to an hour and the controls take up to 45 minutes for a program.

## Modes

| mode | what runs | what is compared |
|---|---|---|
| `each` | every instruction, from random and edge-case states; the instruction's access falls within, or at one end of, a page lying between two unmapped regions | all registers, the flags CF, ZF, SF and OF (NZCV), masks, MXCSR (FPCR, FPSR, DIT, predicates), the page, the next address, faults; also that DF, x87, segments, PKRU (FFR, TPIDR, other bits of PSTATE) stay unchanged |
| `whole`, `native` | calls that satisfy the premises of each theorem, with buffers placed next to unmapped regions; step by step, or at full speed with random values for the results that the model leaves arbitrary | the items above, after every step or at the end; step by step, also the memory at the model's access and 64 bytes to either side; at the end, every page of the buffers and the stack and any other that the model touches; also that the model changes none of the 8 bytes to either side of its stores |
| `real` | calls made by Go's tests or by `drive.c` | likewise, on the pages that the model touches; the program's data is in place |
| `sweep` | `ldmxcsr` with 2^20 values, `stmxcsr` with 2^16 | the registers and bytes that either side changes, the next address, faults |
| `tagged` | `each` on AArch64 with a tag in the top byte of the address | the processor ignores the tag and the model does not, so states differ |
| `text`, `micro`, `seeded` | controls, each with an instruction or its semantics altered at one place: `text` gives the model a line of assembly with its mnemonic or operands changed, while the processor runs the original bytes; `micro` changes the meaning that the model gives an instruction; `seeded` makes such a change to one instruction of a whole call | see below |
| `stores` | a control on whole calls, in which one store of the model is shorter than the processor's or is left out | that the difference shows at the first step at which the changed store leaves other bytes than the true one; calls in which it never does (a tenth to about a third) are counted apart |
| `rows` | states for `kernel.sh`, in which Lean's kernel evaluates `step` | that the model, run as compiled code, is the model of the theorems |

- `run.sh` runs these modes on the Go implementation's assembly routines in `ifma`, `avx2` and `neon`.
- `real.sh` runs `real` on calls of the C implementation (`filemap.py` links `drive.c` and finds the address of each line), on both curves and under the [feature words](../../code/small/C.md#choosing-the-backend) in `cpus.sh`. It runs the main calls (key generation, ECDH, signing and verification, with and without stored tables) under each choice of backend and routines that the processor can run, regardless of which core the choice is meant for. It runs the [further calls](../../code/small/C.md#further-calls) and the [other methods and layouts](../../code/small/C.md#other-methods-and-layouts) under each backend. Of the calls of the assembly that build tables or prepare a test, one in 32 is followed step by step.
- `runl.sh` runs `each` on lists of lines (`lines.py`), that is, the shared assembly and the lists of instruction forms in [the model's own tests](../../../000015-processor-model/test/README.md). It also runs `text` and `micro` on the lines of the shared assembly.
- `high.sh` repeats runs with the memory placed elsewhere: it runs `each`, `whole` and `native` on `ifma` or `neon` (not `avx2`), and `each` on the lines of the shared assembly, with the memory at the addresses in `bases.sh`.

Pointer authentication is absent from the model, so on AArch64 the calls of the C implementation are followed with the keys off (`NOPAC=1`). For some of the feature words, the main calls are followed twice more with the keys on. In the first of these runs (the `-pac` rows), calls differ at their first `paciasp` and after it, unless the authentication code that this instruction writes happens to be zero. In the second of these runs (`PAC=1`, the `-pac-open` rows), the model takes the value of x30 from the processor at `paciasp` and `autiasp`, and the record counts no difference.

## Controls

A change that no random state shows goes to z3, once however often it was drawn (`again.sh`, `ask.py`). It passes through up to three stages, named in capitals in the output.

1. ASKED. z3 looks for a state in which the change matters. Most such changes in `text` and `micro` do not alter the meaning (unsat). z3 treats sums and products of doubles as unknown functions at first, and they follow its theory of floating point where that leaves a difference possible.
2. REPLAYED. For the other changes, the access in the state that z3 finds is moved into the page, and the processor then runs that state.
3. LEFT. A change that is still not caught is asked about again, among the states that a run can show: states in which an access outside the page faults, jumps lead to user addresses and predicates have the core's length. The state that z3 gives is run unchanged. This catches, for instance, an alignment demanded of `ret`.

What remains is of four kinds; the record counts the first three together as `in no state of a run` and the last as `unspecified`.

- A change of the size of an access cannot show where the access never meets the end of the page: at a fixed address, or at an offset from the stack pointer of AArch64, which is a multiple of 16.
- A change can concern only addresses with bit 63 set, at which the processor faults under either meaning.
- A change can be in an instruction that reads a constant of the program at a fixed address outside the page, and the question of the third stage then finds no state, whether or not the change concerns the constant.
- A change can fix a flag that the model leaves unspecified to its old value, which a processor may keep.

`seeded.py` (the `-wrong` rows, not the mode `seeded`) is the control for the entire chain, from the sources of the model to the report of a difference. One at a time, it writes a wrong meaning into a copy of the model and of its assembly parser, builds `hw` from that copy and demands that the affected lines differ. AArch64 has 24 such meanings, and x86-64 has 29. Each of them shows up as a difference, but on each architecture three of them do so only with the memory at an address of `bases.sh`. One of them, a store that writes a byte too many, is also run on nothing but whole calls, and there the check of the bytes adjacent to the model's stores shows it.

## Limits

Not every stray write shows. `each` sees every byte of the page that the processor changes. In whole calls, a write of the processor that lies further from the model's access than the 64 bytes compared, or belongs to an instruction without one, shows only if it is read or lasts to the end, and in `real` only on a page that the model has touched before. In `native`, any write shows only if it is read or lasts to the end. A write of the model more than 8 bytes outside its access is looked for only in the rows that Lean's kernel evaluates, within a window of 176 bytes.

For an instruction that faults, the comparison covers only the fault. The record counts the forms that change registers or memory as they fault (`st1` of three or four registers). The controls on whole calls (`seeded`, `stores`) run on Go's assembly routines, and the calls of the C implementation go through the same comparison. The Rust implementation calls the same assembly, but its calls are not followed. During single-stepping the processor never overlaps two instructions; the only mode in which overlap occurs is `native`, which runs Go's assembly routines.

Left untested: timing and [the observer](../../../000015-processor-model/README.md#the-rules), other threads, signals within a call of the assembly, non-canonical addresses, alignment checks, SVE vectors longer than 256 bits, and SVE2 at more than 128 bits.
