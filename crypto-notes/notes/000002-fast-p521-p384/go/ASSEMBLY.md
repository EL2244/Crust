# Assembly in the Go implementation

The assembly in this note's [Go implementation](README.md) makes it faster than its portable backend by a factor between 1.7 and 4.7 for key generation, signing, and ECDH and verification without stored tables (those kept for a verification key or an ECDH peer), on nine server cores, each running the backend that it selects. A *backend* (`field` in the code) means the arithmetic on runs of field elements for one kind of multiplier. For the backend words, which holds P-384 in 64-bit words in general registers on arm64, the factor is 1.3 to 1.7.

The assembly comes to around 21,000 lines, of which Go programs in _asm/ write all but 310. The Go code calls it as *assembly routines* (`unit` in the code). The arithmetic is tested against references in Go, and every routine other than the two that identify the core is [proved](../proofs/NistP/GoSmall/Asm/README.md) in the processor model of [note 000015](../../000015-processor-model/README.md), from the bytes that Go 1.27.5 links for Linux and for the arguments listed there. This page is for people who review the assembly or modify it. To follow one curve on one core, begin with comb.go and field.go, go on to the Go file of the backend with the contracts of its routines, then work through the generator from its loops down to its products, and leave the assembly for last ([files and lines](README.md#reading-order)).

## Why the assembly routines are large

The Go compiler emits vector code nowhere but in the experimental simd packages. Go does not inline calls into assembly, and those calls pass their arguments on the stack. That is why the routines work on entire runs of elements, and why the doublings and the steps of the comb, the two loops that dominate a scalar multiplication, are one routine apiece. The remaining loops of the group law are in Go only. Inside the inversion, the loop updates the large numbers in vector registers, interleaving that work with the divsteps ([chapter 7](../writeup/07-inversion.md#interleaving-the-update)). Go code builds the tables and handles the digits, the [trees of additions](../writeup/03-addition.md#levels-and-trees) (which add points pairwise, level by level) and the remaining arithmetic modulo n.

## Times by backend

Cells hold microseconds per call, as P-384 / P-521. ECDH and verify use no stored tables, and verify starts from an `ecdsa.PublicKey`. `Benchmark` times all backends of a core within one process, and the script keeps the fastest of five runs ([fields.sh](testdata/fields.sh), [fields.csv](testdata/fields.csv)). The table shows five of the nine cores that were timed; in it, the backend go is the portable one, written in Go.

| | backend | sign | ECDH | verify | verify, per-key tables |
|---|---|---|---|---|---|
| Sapphire Rapids | go | 48 / 86 | 190 / 347 | 196 / 359 | 34 / 66 |
|  | avx2 | 29 / 40 | 108 / 165 | 121 / 181 | 24 / 36 |
|  | ifma | 18 / 28 | 51 / 86 | 58 / 100 | 13 / 23 |
| Zen 5 | go | 31 / 52 | 126 / 213 | 130 / 222 | 23 / 42 |
|  | avx2 | 16 / 22 | 64 / 103 | 72 / 112 | 14 / 21 |
|  | ifma | 9.9 / 13 | 30 / 45 | 33 / 51 | 6.6 / 10 |
| Zen 3 | go | 52 / 89 | 221 / 376 | 228 / 392 | 40 / 71 |
|  | avx2 | 25 / 35 | 88 / 135 | 98 / 153 | 21 / 32 |
| Neoverse V2 | go | 42 / 66 | 180 / 271 | 186 / 278 | 33 / 52 |
|  | words | 25 / – | 112 / – | 122 / – | 24 / – |
|  | neon | 21 / 31 | 89 / 122 | 98 / 137 | 21 / 31 |
|  | sve2 | 20 / 27 | 80 / 104 | 89 / 115 | 20 / 25 |
| Neoverse N1 | go | 122 / 219 | 594 / 1,004 | 624 / 1,061 | 104 / 192 |
|  | words | 87 / – | 429 / – | 469 / – | 87 / – |
|  | neon | 60 / 84 | 271 / 432 | 301 / 473 | 65 / 84 |

Zen 4, Zen 5 and Granite Rapids multiply runs of eight elements in 512-bit registers.

Dense vector code reduces the clock frequency of Intel's server cores for up to a few milliseconds and so slows whatever work follows a call ([chapter 11](../writeup/11-machine.md#frequency-levels)). On these cores some IFMA routines therefore wait at fences between multiplications, which spreads the dense code over more cycles. For P-384 the routines wait at fences only on Sapphire Rapids. `ifmaFormats` in ifma_amd64.go sets the fences [core by core](../writeup/11-machine.md#implementation), and Ice Lake and other Intel cores default to the setting of Emerald Rapids. Our data do not time this package with and without fences. We did time the ECDH of our [C implementation](../code/small/C.md) with and without fences, in both cases on its bytecode programs, without its [routines](../code/small/MACHINE.md#routines) for whole multiplications: while the sibling thread is idle and 3 ms of work separate the calls, fences [lower the server cost](../writeup/11-machine.md#effect-of-the-fences) of P-521 on Sapphire, Emerald and Granite Rapids and of P-384 on Sapphire Rapids. The server cost is the time that a call adds to a loop of other work. On Ice Lake servers the C implementation sets none. `go test -run - -bench '^Benchmark$/././VerifySpaced'` times verifications with per-key tables, spacing them out with around 3 ms of other work after each one.

## Go's policy on assembly

[Go's policy](https://go.dev/wiki/AssemblyPolicy) asks for as little assembly as possible, in units of between 25 and 75 lines, generated by a Go program and tested against a Go reference. The package meets these requirements in structure, except for 310 hand-written lines for arm64. It does not meet them in size.

Every arithmetic operation also has a portable version, which runs where the assembly does not, unless the package [falls back to the standard library](README.md#fallback-to-the-standard-library). Every backend implements `field`. The backends implemented in assembly are named in forms\_\*.go, and they additionally implement `chains`, which covers the two loops. For each assembly file but words_arm64.s, a Go file that declares its routines explains why the assembly exists.

| | instructions | routines | of 75 instructions or fewer | largest routine |
|---|--:|--:|--:|--:|
| IFMA | 4,374 | 23 | 5 | 812 |
| AVX2 | 3,415 | 17 | 3 | 841 |
| arm64 | 9,670 | 37 | 19 | 1,234 |

These counts ([count.txt](testdata/count.txt)) treat each macro as one instruction and each subroutine as one routine. On amd64, a further 159 instructions clear registers, drain the store queue and identify the core. Almost all of the assembly is produced by 6,150 lines of generator code. The routines above 200 instructions are unrolled multiplications, loops of comb steps and the IFMA doubling loop of P-521; the sums and table scans of the vector backends and the inversion loops have 85 to 180. On AVX2 and arm64, both loops are generated from tables of only a few lines.

## Generators

**amd64.** `go generate -C _asm` runs [avo](https://github.com/mmcloughlin/avo) 0.6.0 from a separate module to write the assembly, deriving offsets from the package's types. A multiplication uses more values than the register file can hold, and avo has no spilling. For this reason the IFMA multiplications, the code between them and the sums are expressed as graphs (graph.go), and emit.go allocates their registers. Everywhere else, registers are assigned by hand.

The graphs follow the range of every lane and make generation fail if any lane could overflow. A few ranges are asserted by hand instead, as listed in graph.go. Those hand-asserted ranges are the columns of P-521's multiplication (sums of the limb products of equal weight; `times521`, where the generator checks the number of products), the limbs that P-384 builds from bytes (`times384`), the selection between sum and difference in `sum`, and, in `fold384`, one carry and two multiply-adds that skip the check of their factors' ranges because only the low 20 bits of their wide factors matter. For the AVX2 code, the generator checks the factor ranges in each round of four multiplications of the two loops against bounds derived in the comments (`fits384`, `fits521`).

**arm64.** avo does not support arm64. Instead, `go generate -C _asm/arm64` writes trios_arm64.s directly in Go assembly syntax. For the multiplications and sums of neon and sve2 it allocates registers, schedules the vector instructions and checks ranges (ranges.go lists what that check trusts); loops, scans, moves and the routines of the backend words have registers assigned by hand. Running `go run -C _asm/arm64 . -list` outputs the multiplications and sums, written on named values, in their form before scheduling. These names appear in the comments of trios_arm64.s, and TestReplay (`go test -C _asm/arm64`) tracks them through registers and spills. Instruction forms missing from the Go 1.26 assembler are provided as macros (15 in trios_arm64.s and 5 in invert_arm64.s), which TestForms compares with the output of llvm-mc.

## References

- Each backend, portable ones included, is tested for identical values against a backend implemented with math/big. The vector backends are tested with limbs at their bounds.
- Both loops are compared with comb.go's loops, run on the math/big backend or, for the backend words, on the portable one.
- The amd64 inversions have references in division.go and division30.go that produce identical limbs and an identical matrix (for AVX2, its low halves). The arm64 inversion's values are compared with those of the portable inversion.
- internal/checkasm populates the registers before a routine is called and inspects them after it returns. It requires AVX-512 on amd64, and on arm64 it does not reach SVE's predicates or the bits above 128.

## Unusual usage

ifma_amd64.s, avx2_amd64.s and trios_arm64.s open with their layouts and registers and name the Go files that hold the contracts of the routines.

| | reason given in | checked by |
|---|---|---|
| registers and instruction schedule chosen by the generators; subroutines with conventions of their own | _asm/main.go, _asm/arm64/main.go | TestReplay (multiplications and sums of neon and sve2), tests by value under internal/checkasm, proofs |
| 20 forms of arm64 instructions written as `WORD` macros | heads of trios_arm64.s (15) and invert_arm64.s (5) | TestForms |
| SVE2 on the low 128 bits, whatever the vector length | head of trios_arm64.s | modes.sh, at four lengths |
| divsteps interleaved with the preceding update | _asm/inverse.go, invert_arm64.go | tests against Go, proofs |
| BZHI with a secret index, SARX on a secret word | _asm/inverse.go, [Constant time](README.md#constant-time) | timing tests only |
| table scans by shuffles on secret indices | `scan` in each generator, words_arm64.s | tests, proofs; constant time rests on the lists and timing tests named under [Constant time](README.md#constant-time) |
| flags of MXCSR set and left set, read through a word that is written first | ifma_amd64.go, _asm/main.go | TestMXCSR, TestPairsFlags, TestFenceAfterFlags |
| fences between multiplications | `ifmaFormats`, planes.go | proofs (results, for every setting), TestModels (the setting for each core), TestPaces (the count for each call); VerifySpaced times one kind of call |
| stores of zero, in `drain` 80 in a row from a register, in `drainSlowly` 64 in an aligned loop; arguments loaded through a vector register; loads of 16 bytes | secrets.go, cpu_amd64.go, planes.go, _asm/cpu.go | TestDrainStores, TestDrainText, TestDrainSlowlyText, TestSlowly, TestDrainedUnits, TestIntel, text_test.go; timing tests of whole calls and the probe for data-dependent prefetching on Granite and Emerald Rapids |

## Instructions on secrets

[instructions.txt](testdata/instructions.txt) classes every instruction in the text of the assembly as appearing in the note's extracts of the vendors' lists of instructions with data-independent timing, as assumed to run in fixed time or as given no secret. TestInstructions checks that the list is complete, but it does not check the classes. [The proofs' scripts](../proofs/NistP/GoSmall/Asm/README.md#timing-of-instructions) compare the linked instructions with the extracts. For the instructions on secrets that Intel's list leaves out, see [the README](README.md#constant-time). [The note's extract](../code/small/tests/step_x86.h) of that list, which covers the C and Rust implementations, leaves VMOVDQU16 and KXORW unclassified, and secrets reach both in the routines as well.

Of the instructions that secret data reaches in the arm64 routines, all but `ld1`, `rshrn2` and the single-lane `st1` appear in [the note's extract](../code/tools/dit_a64.txt) of Arm's list (with aliases like `sxtw` under their base instruction, and SVE's `mla` for a constant predicate, as in the routines). `fmov` to and from general registers is not there either; it moves nothing but pointers and counts. The instructions that the compiler emits for arm64 are not compared with the extract.

## Interface of the routines

| | amd64 | arm64 |
|---|---|---|
| ABI0 | arguments only read; BP, R14 and R15 preserved (zeroRegisters zeroes R15); upper halves of vector registers 0 to 15 cleared by the routines that use them; routines that multiply assume Go's MXCSR modes and set its flags | arguments only read; R18, R28, R29, R30, FPCR and DIT preserved |
| stack | NOSPLIT; up to 32 bytes: two words, BP and a return address; in `drain` and `drainSlowly`, which fill the store queue with zeros, 80 and 64 words and BP | NOSPLIT; LR and R29 in routines that call subroutines |
| memory | the workspace (the scratch memory that a call draws from a pool), a table, digits and constants; reads extend up to four elements past a run (the AVX2 routines write those past the result back unchanged), the routine of comb steps reads the element before its columns, and the AVX2 scans read up to seven digits past the last | the workspace, a table, digits and constants; neon and sve2 read up to two elements before a run and three past it |
| scratch | a row (plane) of the workspace that holds no limbs, or the state of an inversion on the caller's stack | neon and sve2: the head of the workspace and spare elements; words: elements that the caller passes; or the state of an inversion on the caller's stack |

As no routine calls into Go, the stack cannot move while a routine runs. The runtime does not preempt inside assembly. None of the routines passes a pointer on. The neon and sve2 routines that multiply write workspace addresses into the workspace as non-pointer words and leave them there until the workspace is cleared. Not counting returns, the routines have no indirect branch. The arm64 routines have no BTI [landing pads](../writeup/A-lifting.md#landing-pads), and neither does the code that Go compiles.

Signal handlers restore the registers, but not the AVX ones on NetBSD, so on NetBSD amd64 runs the portable backends. zeroRegisters and zeroRegistersArm clear the vector registers, and also the general registers other than the stack pointer, BP and R14 (amd64) or R18 and R28 to R30 (arm64).

Comments in ifma_amd64.go with planes.go, avx2_amd64.go, trios_arm64.go and words_arm64.go set out the limb ranges, the inputs and outputs, and the overlaps that are allowed. The callers, in those same files, check that runs lie within the workspace. For the amd64 inversions, division.go and division30.go hold the layouts and references, and ifma_amd64.go and division30_amd64.go the contracts; invert_arm64.go holds layout and contract on arm64.

[The proofs of the routines](../proofs/NistP/GoSmall/Asm/README.md#gos-abi0-stack-and-memory) cover part of this section; what it says of R14 and R15 (`zeroRegisters`, `drain` and `drainSlowly` apart), pointers, preemption and signals is not proved but read from the routines and Go's sources.
