# The assembly on Sail

The theorems of [this note](../../README.md) about the P-384 and P-521 assembly are stated on the processor model of [note 000015](../../../000015-processor-model/README.md), for the assembly as text. That note [proves](../../../000015-processor-model/lean/sail/README.md) that patched versions of two public models written in [Sail](https://github.com/rems-project/sail), sail-arm and sail-x86, follow its model instruction by instruction on the encodings that its decoders read. The proofs in this folder join the two: the contracts of the assembly shared by our [C and Rust implementations](../../code/small/README.md), and of the assembly of our [Go implementation](../../go/README.md), hold for the assembled bytes on Sail's processors. They depend on Lean's three standard axioms, on what note 000015 assumes and trusts for Sail, and on [the items below](#what-is-trusted). They say nothing about time.

## What is proved

1. *Text and bytes* (lemmas in `Link*.lean`). Each instruction of the text to which our model gives an effect has the same effect as what the decoder reads at its place in the object file with the holes for addresses of data filled, and it needs only the features that are listed for it. Barriers, prefetches and no-ops have no effect, so `marked` states their encodings (on AArch64, up to the level of a prefetch). A no-op may be `bti c`, `paciasp`, `autiasp` or `endbr64`, and the entries begin with `bti c` or `endbr64`.
2. *A call* (`On`, and on AArch64 `Signed` and `Unsigned`). Suppose that the bytes are in memory, that the holes are filled with the addresses that the text names, that the features named in the theorem are present, and that pages grant the bytes of the contract. Then Sail stays in the code, takes no exception, reads and writes no other byte, and leaves at the return address in a state that is related to a state satisfying the postcondition.

| | AArch64 | x86-64 |
|---|---|---|
| instructions, traps included | C and Rust 85,257; Go 10,259 | C and Rust 109,053; Go 4,572 (IFMA) and 3,455 (AVX2) |
| statements on Sail | [Ends](Transfer/Arm/Ends.lean), [Signed](Transfer/Arm/Signed.lean) | [Ends](Transfer/X86/Ends.lean) |
| contracts, restated without the observer | [Small](Transfer/Small.lean), [SmallArm](Transfer/SmallArm.lean), [ExtraArm](Transfer/ExtraArm.lean), [Go](Transfer/Go.lean) | [Small](Transfer/Small.lean), [SmallX86](Transfer/SmallX86.lean), [Go](Transfer/Go.lean) |

| calls | theorems | claims carried over |
|---|---|---|
| the entries of the shared assembly, one for each backend (the arithmetic code for one kind of multiplier) and curve | `carried_*`, `related_*` | every contract that opens and returns a call, gives its result as a function of the inputs (on x86-64 also as a relation, with disjoint buffers) and holds wherever the text is placed; on AArch64, for the calls in the next row, with the output placed on an input only for programs on secrets and for five further programs, and (`carried_plain`) for any other call that is proved to return, with disjoint buffers and on a core that does not sign |
| the same | `on_*`, `extra_*` and `*_on`, in `Calls*`, and on x86-64 `Extra*` and `Higher*` | the [bytecode programs](../../code/small/MACHINE.md) (lists of instructions, with no data-dependent branch, that this assembly interprets) of the main calls (key generation, ECDH, signing, verification), with and without the routines that they may call, of the other methods (on AArch64) and of the further calls (not on mulx for P-521); the programs that read a digest or write combs and the call that only clears: results, saved registers and accesses, and the clearing done by that call and by the programs on secrets; on AArch64 in all modes, and on the IFMA backends at the listed values of PACE |
| the Go implementation's [assembly routines](../../go/ASSEMBLY.md), except `cpuModel` and `implementer`, which identify the core, and `drainSlowly`, a loop of zero stores; these are not in the texts that these proofs read | `UnitsGo` | on [the arguments listed](../NistP/GoSmall/Asm/README.md#theorems): results, saved registers, accesses, and clearing by `drain` and `zeroRegisters`; on AArch64 for calls by `bl`, not `blr` |

### Signed return addresses

On AArch64 a call of the shared assembly starts at `bti c`, which accepts the branch. The interpreter and each of its five routines sign their return address with `paciasp` and take it back with `autiasp`, which our model reads as no-ops. The theorems on our model hold wherever the instructions are placed, so [Signs](Transfer/Signs.lean) places the instruction after the call of a routine at the signed word. Checks on the text, and a second symbolic run of each call on a copy of the text with guards ([Ways](Transfer/Ways.lean)), show that each word is signed and taken back at the same value of sp. For each of the six addresses, the theorem takes as premises that the core leaves the address unchanged or that authentication in Sail reverses signing in Sail, and that the word is not the address of another instruction. The contracts then refer to the signed words, also where they are kept on the stack, and may depend on them; at the end only x30 holds the plain return address. These premises are proved for QARMA5 with addresses of 48 bits, code below $2^{47}$ and the top byte ignored, with and without PAuth2 and FPAC, on a core without DIT, SB and SVE and in one setting of the system registers ([Stock](Transfer/Arm/Stock.lean)). They are still premises on other cores and settings, for QARMA3, for host kernels at EL2 and for a vendor's own algorithms, about which Sail says nothing.

### The premises can be met

`Met*` shows this in the configuration of note 000015 (4 MB, with the code at address 0 and the buffers in separate places) for all of Go's assembly routines that are carried over (except for the arguments of the table scans) and for a sample of calls of each entry. On AArch64 these calls are made with `blr` in two of the modes, each both without signing and with QARMA5 signing all six addresses of 25 bits and branch targets checked ([Witness](Transfer/Arm/Witness.lean)). It is not shown for outputs placed on inputs or for the setting of `Stock`.

## What is not proved

- *Timing.* Nothing is carried over from the theorems on constant time or on the order of the DIT instructions, nor from `Strict` and `Ordered`, the two [stricter statements](../../writeup/14-assurance.md#stricter-statements-and-aarch64) on x86-64.
- *Other code.* Other builds, Go's wrappers between calling conventions, and the layers of C, Rust and Go above the assembly, whose theorems use the contracts on our model. Calls under other layouts have no theorem of their own, only `carried_*`, and calls under other methods on x86-64 and the further calls on mulx for P-521 have no proved contract to carry over. The theorems that join calls to the C text, `JoinedAt` and `JoinedAny`, are carried over only on x86-64, for calls with routines. On AArch64 `frame_cleared`, `unmarked_machine` and `digest_forgotten` have no theorem on Sail.
- *Other state.* What note 000015 leaves unrelated: on AArch64, where the theorems hold at every vector length, the bits of vector registers above 128 and those of predicates above 16, and therefore their clearing; on x86-64, PF and AF. The bytes of traps and the bytes after jumps and returns, and a symbol that a prefetch names. Constants are premises of the contracts.
- *Features* are those that Sail tests. On x86-64, AVX, AVX2 and `prefetchw` are regarded as present, and one feature represents AVX-512 F, VL, BW and DQ together. This applies also to Go's `zeroRegisters`, whose caller tests only F and VL.

## What is trusted

- What [note 000015](../../../000015-processor-model/lean/sail/README.md#what-is-trusted) lists, and its assumptions; here, code on AArch64 lies below $2^{54}$.
- The parts headed *Statements* in [Transfer](Transfer); the statements of the theorems listed in `theorems*.txt` (most are written by [calls_x86.py](calls_x86.py) and [ways.py](ways.py); the report has the sums of their files, except `Way/Static`); `Met` and the premise `Resolved` of note 000015, which names the checker `row` and `Owed.Holds`; and the definitions of `NistP` that these name, including the bytecode programs and tables, which come from dumps that [compiled code splits into words and Lean's kernel reads](../NistP/Small/README.md#what-is-trusted).
- [images.py](images.py), with binutils and Go's linker, for the bytes of the ELF build by GNU as, whose sums are in the report, and of the internal link by Go 1.27.5 of the package's tests for Linux, in which images.py itself compares the addresses in the holes. `make check-bytes` in `code/small` tests that C and Rust builds by other tools have the same bytes.
- For the record, the hashes that [join its two builds](#checking).

## Injected faults

[mutants.py](mutants.py) makes one change at a time, in one place of one of the five images (a bit, an instruction, a place, a hole, an address of data), and checks the changed piece again ([AArch64](results/mutants-arm.txt), [x86-64](results/mutants-x86.txt)). On AArch64 one of 54 changes passes: a prefetch to another level. On x86-64 one of 46 changes passes: a no-op that replaces the trap `int3`, whose byte is not read. [ArmControls](Transfer/ArmControls.lean) has 14 faults in the text or in the places of signing, and the checks and the guards refuse them. The faults in the model and the decoders are the same as in note 000015.

## Checking

    bash check.sh

| stage | what it does |
|---|---|
| `build` | writes the images from `code/small` and `go`, the checks in pieces and the instances, and builds ([times](results/times.txt)) |
| `report` | compares sizes, the sums of the files with statements and the axioms of the theorems in `theorems*.txt` with the record in `results/` |
| `replay` | replays the modules of this folder in Lean's kernel |
| `mutants` | compares the outcome of each fault with the record |

The folder is a Lake project on top of `..` and of `lean/sail` in note 000015, whose stages `models` and `build` come first. Modules of `..` that are missing are built at [their own cost](../../SOUNDNESS.md#running-the-checks). The check needs Go 1.27.5, gcc and binutils for both architectures, Mathlib and 64 GB of memory.

The record comes from two builds. The modules that need no Sail were built with all of `..`. The others were built and replayed with the models, on top of modules of the first kind that kept their definitions and statements but not their proofs. Those modules were built as drafts or by compiled evaluation, or were cut by [thin.py](join/thin.py), which replaces a proof with `sorry`. `check.sh` itself builds everything in one piece, with all proofs, but the record does not come from such a build. [Join.lean](join/Join.lean) is compiled code that [join.sh](join/join.sh) runs and that no stage of `check.sh` runs. It checks that each constant used across this line has the same statement and the same definitions under it in both builds, by a hash, and, by the record that Lean writes into each module, that it has only the standard axioms in the first build ([result](results/join.txt)).
