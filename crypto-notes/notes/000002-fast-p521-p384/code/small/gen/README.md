# The generator of the assembly

The Go program in this directory writes the assembly shared by the [C](../C.md) and [Rust](../rust/README.md) implementations of P-384 and P-521 in [this note](../../../README.md). It is a development tool, distinct from the note's [Go implementation](../../../go/README.md), which has separate generators. It is needed only to change the assembly, to produce the assembly's unscheduled form, with the instructions kept in the generator's order, or to confirm that the files in [asm/](../asm/) agree with its output.

It writes two files, [machine_x86_64.S](../asm/machine_x86_64.S) and [machine_aarch64.S](../../parts/machine_aarch64.1), which implement the [bytecode interpreter](../MACHINE.md) (`machine` in the code). The interpreter runs bytecode programs, which are lists of its instructions without any data-dependent branch. The files cover every *backend* (`field` in the code), meaning the arithmetic for one kind of multiplier, except the portable backend compiled from C and Rust. The code for a bytecode instruction is its *instruction handler* (`unit` in the code). The backends of a file share most handlers for instructions on numbers in 64-bit words. The files also hold the [routines](#routines), which the handler of the instructions BASE and TIMES calls; each routine is a whole scalar multiplication for some kinds of core.

As well as the assembly, the generator writes [chains.h](../c/chains.h) and [chains.rs](../rust/src/chains.rs), the lists of bytecode instructions for [the other methods of ECDH](../C.md#other-methods-and-layouts). It makes them from copies, in [chains/](chains/), of programs from the [formula catalogue](../../../formulas/catalogue/).

The theorems on the assembly, routines included, concern this output; the generator itself is [not trusted](../../../SOUNDNESS.md#trusted-base). As it writes, the generator also bounds the [ranges of limbs](#ranges-of-limbs) in part of the code, halting if a bound fails.

## Running it

The generator requires Go 1.23 or later and McLoughlin's [avo](https://github.com/mmcloughlin/avo) 0.6, which it uses to write and check x86-64 instructions. It is run from code/small, and it takes the numeric codes of the bytecode instructions, the memory layout, the bits of the CPU feature word, the number of passes (batches of divsteps) of an inversion and the list of routines from c/.

| command | effect |
|---|---|
| `go run ./gen` | writes the two files in asm/, chains.h and chains.rs |
| `PLAIN=1 go run ./gen DIR` | writes them to DIR in the generator's order, without most [stored orders](#orders) and, on AArch64, without scheduling |
| `make check-gen` | runs the tests of gen/ and compares the four files with fresh output |

In addition, `make check-gen` locks the x86-64 text without comments to a checksum. The [probe on Granite and Emerald Rapids](../README.md#data-dependent-prefetchers), which tests whether the prefetcher loads from words of keys and nonces, depends on where the handlers are placed, since the prefetcher tells loads apart by the low bits of their instruction addresses, so the checksum is to change only after the probe has been repeated. For the same reason [shift.py](../tools/shift.py) moves the returns, themselves loads, off the places of loads of numbers and writes [returns.go](returns.go); `make check-gen` repeats its test. The remaining checks on the output are listed in [CHECKS.md](../CHECKS.md#assembly-and-generator).

## Reading the assembly

It is best to start by reading the text that `PLAIN=1` writes. Every .S file begins with the handlers' calling convention and the frame layout. Each handler is preceded by its contract, a comment describing what it computes and, where needed, its registers and the ranges of limbs, and by the name of the generator file that opens it. Most ifma128 handlers point to the ifma handlers. The routines with IFMA name lanes.go, and the small pieces that routines call mostly name only their file. Remarks, the comments beside instructions, also identify the values that take part in multiplications.

## Reading the generator

The generator has 34,358 lines and 12,374 lines of tests. Go through the [reading order of the C implementation](../C.md#reading-order) before this one. For a single curve on a single processor, start with main.go and formula.go, then read the interpreter's row for that processor and one backend's row.

Each backend is named after the multiplier it uses. ifma uses the 52-bit multiply-add of AVX-512 IFMA, and ifma128 uses it in registers of 128 bits. avx2, neon and sve use the vector instructions of AVX2, NEON and SVE2 respectively, and neon and sve combine them with products in general-purpose registers. mulx uses the scalar product `mulx`, and words uses 64-bit products in the general-purpose registers of AArch64, mixed with NEON. The instruction TWICE repeats the two-round doubling of the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), and STEP repeats the [column step](../../../writeup/03-addition.md#addition-through-a-parabola) R ← 2R + T of a comb.

| part | files, with lines | lines of assembly, P-384 / P-521 |
|---|---|---|
| output, values read from c/; the language of formulas | [main.go](main.go) 285, [formula.go](formula.go) 186 | |
| lists for the other methods | [chains.go](chains.go) 368, [chains.txt](chains/chains.txt) 146 | |
| x86-64: interpreter, numbers in 64-bit words, orders | [x86.go](x86.go) 651, [avo.go](avo.go) 192, [gnu.go](gnu.go) 169, [words_x86.go](words_x86.go) 642, [order.go](order.go) 381, [returns.go](returns.go) 18 | 1,360, constants 1,960 |
| ifma | [graph.go](graph.go) 405, [emit.go](emit.go) 432, [ifma.go](ifma.go) 691, [ifma521.go](ifma521.go) 393, [ifma384.go](ifma384.go) 367, [ifmaloops.go](ifmaloops.go) 255, [ifmachord.go](ifmachord.go) 71, [ifmasquare.go](ifmasquare.go) 74, [invert52.go](invert52.go) 1,332 | 3,050 / 5,020; inversion 1,030, start of a division 90 for each curve, two inversions at once 1,360 to 1,570 in three forms |
| ifma: TWICE and STEP in 512 bits, for Zen 5 | [chain.go](chain.go) 51, [halves.go](halves.go) 177, [chain384.go](chain384.go) 477, [chain521.go](chain521.go) 504 | 2,000 / 2,730 |
| ifma128 | [narrow.go](narrow.go) 279 | 2,720 / 4,350; inversion 1,150, clearing 140 |
| avx2 | [rounds.go](rounds.go) 118, [avx2.go](avx2.go) 603, [avx2384.go](avx2384.go) 384, [avx2521.go](avx2521.go) 380, [follow.go](follow.go) 277 | 1,870 / 2,520 |
| mulx | rounds.go, [mulx.go](mulx.go) 183, [mulx384.go](mulx384.go) 462, [mulx521.go](mulx521.go) 737 | 1,510 / 1,720 |
| AArch64: interpreter, numbers in 64-bit words | [a64.go](a64.go) 656, [a64field.go](a64field.go) 188, [a64invert.go](a64invert.go) 248 | 1,660 |
| neon | [weave.go](weave.go) 190, [neon384.go](neon384.go) 62, [neon521.go](neon521.go) 607, [limbs384.go](limbs384.go) 111, [limbs521.go](limbs521.go) 607, [twice521.go](twice521.go) 231 | 5,560 / 14,570 |
| words | [words384.go](words384.go) 438, [four384.go](four384.go) 156, [pairs384.go](pairs384.go) 348 | 5,360 / none |
| sve, and the scheduler that neon and words share with it | [plan.go](plan.go) 809, [dump.go](dump.go) 77, [twosums.go](twosums.go) 352, [sve.go](sve.go) 496, [svestep.go](svestep.go) 280, [sve384.go](sve384.go) 280, [sve521.go](sve521.go) 233 | 8,670 / 8,840 |

Straight formulas are text in one language, and the head of [formula.go](formula.go) defines it. That text consists of lines on named values such as `X = L*L + 2*S`. On each line the sign of assignment says whether the value is reduced or carried (`=`), left as a sum (`~`), or a product that waits for a later line (`:=`), and several values on one line lie side by side in lanes. A writer for each representation turns lines into instructions and refuses those that it cannot write. Trees of additions, loops and [cofactors](../../../writeup/03-addition.md#levels-and-trees) are written in Go. Handlers whose code is placed by hand, in neon and sve, draw the headings of their comments from the lines, and tests compare the lines with the code and with formulas.c. The ifma loops write out their products without using the language.

The rows depend on one another, and the generator cannot be built piecemeal. The two rows after ifma build on the row of ifma, and the rows of words and neon on P-384 build on the row of sve (pairs384.go defines neon on P-384 and the TWICE of words). Small helpers are shared between rows (`require` in avx2.go, `plane` and `factors` in ifma.go, `extent` in twosums.go, `timesX` in neon384.go). In addition, sve's handler for GET, the instruction that converts a field element from the backend's limbs to a number below p held in 64-bit words, ends inside neon's code.

For each backend there are also C functions that write tables and select entries. For ifma, avx2 and neon these are in [ifma.c](../c/ifma.c), [avx2.c](../c/avx2.c) and [neon.c](../c/neon.c) respectively. Those for mulx come from p384.c and p521.c (with words.h), and those for sve come from neon.c; words writes tables with neon.c and selects entries with p384.c.

## Routines

A [routine](../MACHINE.md#routines) computes all of [k]G or [k]P, with its own representation, tables and formulas. [routines.h](../c/routines.h) lists the sixteen routines and the amount of stack that each one takes. The interpreter probes and clears that much stack, and the generator stops if a frame exceeds that amount. Read the first row of the table and then the row of the routine in question. Routines with IFMA build on the second row, and on AArch64 [k]P builds on the files of [k]G. Most routines take products or limbs from the row of their backend in the previous table.

| part | files, with lines | lines of assembly, P-384 / P-521 |
|---|---|---|
| the handlers that call routines, and ASK (in invert52.go), which prefetches the code of a division | [routines.go](routines.go) 261, [a64routines.go](a64routines.go) 149 | 990 on x86-64, 310 on AArch64 |
| IFMA: steps on four or eight elements side by side | [lanes.go](lanes.go) 800, [lanelines.go](lanelines.go) 117, [signs.go](signs.go) 104, [look.go](look.go) 348, [tree.go](tree.go) 95, [pieces.go](pieces.go) 103 | 6,720 / 6,790, Zen 5 3,300 |
| [k]G with IFMA | [comb384.go](comb384.go) 176, [comb521.go](comb521.go) 105, [join521.go](join521.go) 118, [wide521.go](wide521.go) 154 | 1,670 / 3,190, Zen 5 3,070; tables 770 / 1,090, Zen 5 1,500 |
| [k]P with IFMA | [split384.go](split384.go) 464, [columns384.go](columns384.go) 188, [rows384.go](rows384.go) 291, [cycles.go](cycles.go) 72, [paired521.go](paired521.go) 545, [rows521.go](rows521.go) 417 | 6,460 / 6,840, of which [k]G on P-521 shares 2,980 |
| [k]P with AVX2 | [quads.go](quads.go) 126, [times521.go](times521.go) 276, [windows521.go](windows521.go) 787, [slope521.go](slope521.go) 620, [split521.go](split521.go) 609, [block.go](block.go) 312 | none / 9,300 |
| [k]G and [k]P in general registers, x86-64 | [lines.go](lines.go) 213, [words384x.go](words384x.go) 566, [base384x.go](base384x.go) 253, [times384x.go](times384x.go) 498, [open521.go](open521.go) 667, [times521x.go](times521x.go) 480 | 9,000, table 1,920 / 12,410 ([k]P only) |
| verification in floating point, on public numbers | quads.go, [doubles.go](doubles.go) 485, [rounds384.go](rounds384.go) 364, [open384.go](open384.go) 592 | 4,820, table 600 / none |
| [k]G on AArch64 | [a64comb.go](a64comb.go) 327, [a64comb384.go](a64comb384.go) 357, [a64comb521.go](a64comb521.go) 236, [full384.go](full384.go) 696, [hybrid521.go](hybrid521.go) 540, [a64turns.go](a64turns.go) 444, [a64order.go](a64order.go) 78, [marks.go](marks.go) 40 | 14,760 / 4,480; tables 1,560 / 3,300 |
| [k]P on AArch64 | [times384.go](times384.go) 431, [called384.go](called384.go) 120, [a64times.go](a64times.go) 549, [a64rows.go](a64rows.go) 200, [svetimes.go](svetimes.go) 573, [svetable.go](svetable.go) 499 | 6,240, SVE2 8,300 / 9,870 |

*Formulas.* They are written in [the language of formula.go](#reading-the-generator). Its writers for the routines are lanelines.go for IFMA, quads.go for the four lanes of AVX2 and of floating point, lines.go for general registers on x86-64, and full384.go, called384.go, a64turns.go and svetable.go on AArch64. With IFMA, a routine's straight code consists of *steps*, most of them products and sums on elements side by side; steps with the same instructions share one text, which the routine calls. The routines for [k]P on AArch64 build their tables by calling shared products: on P-384 in general registers the calls come in sequence (called384.go), and in the other two they come from constant rows of numbers, which a short loop follows (a64rows.go, svetable.go). In open384.go and in c/, *open* means on public numbers; open521.go is named otherwise and writes lines for the routine on secrets in times521x.go.

*Exceptional cases.* Each routine's file begins with the digits, the formulas and the argument that no addition meets an [exceptional case](../../../writeup/06-exceptions.md). With IFMA, [signs.go](signs.go) checks, over all signs, that no addition of the combs, or of the columns and chains of [k]P, fails; for the tables and windows of [k]P, the argument is given in comments. The check has one exception: in split384.go one pair of scalars, k and n − k, meets equal points in the last addition, and a doubling is selected for that addition. For the comb in eight lanes, the checks in signs.go and `steps8` in wide521.go stand for the argument.

*Masks.* In the shared steps with IFMA, no load is made under a mask made from secrets (emit.go). In the handlers, that rule is backed by `make check-steps` and the proofs; the proofs do not observe the constant masks that six `vpshufb` take from memory.

*Tests.* The generator's tests run every routine from its instructions in emulators written in Go. The emulator for IFMA is in [text_test.go](text_test.go), the one for the rest of x86-64, before gnu.go prints the text, is in [x86run_test.go](x86run_test.go), and the one for AArch64 is in [a64run_test.go](a64run_test.go). The tests compare the result with plain arithmetic, and for the routines on secrets they also require that different scalars give the same instructions and addresses, excluding most of the middle windows for [k]P on P-521 on AArch64. The generator refuses changed formulas, constants, tables, ranges and orders, or they fail a test. Further tests feed the writers and schedulers inputs that they have to refuse (refuse\_\*\_test.go, [a64stops_test.go](a64stops_test.go)). On the processor, [routine_test.c](../tests/routine_test.c) compares the routines with the portable code, and [carry_test.c](../tests/carry_test.c) triggers rare carries in the routines for x86-64.

The environment variables `STAGES`, `MARKS` and `LINES384` name files into which the generator writes how it divides some routines, to guide the proofs. `PIECES` and `DUMP` are for the tools that search for orders, and `ARCH` limits the output to one file.

## Orders

Some straight pieces of assembly run in an order that was [found by timing](../../../writeup/12-search-measure.md#searching-for-instruction-schedules). All cores that run a piece share one order. The orders are data, kept in [orders.txt](orders.txt) and, for the [scheduled handlers](#aarch64) and the SVE2 routine on AArch64, in [orders/](orders/); these list the instructions of a piece, or the lines of a formula, by their numbers in the generator's order. On x86-64, −1 stands for a fence that [the settings of a core](../MACHINE.md#settings-by-core) switch on, −n with n > 1 stands for n moves without effect, and in some pieces the vector registers are chosen again for the order. In the routines on P-521 in general registers ([open521.go](open521.go), [a64turns.go](a64turns.go)), five orders arrange whole products rather than instructions; these five are kept under `PLAIN=1`.

The generator refuses an order in which an instruction comes before one that it needs. An order therefore affects only speed, and the tests read the text that results. The checks are in [order.go](order.go) and [a64order.go](a64order.go), which assume that addresses under different base registers do not overlap, and in `replay` in [plan.go](plan.go), which trusts the places named for loads and stores.

[tools/order](../tools/order/) and [tools/order64](../tools/order64/) search for orders on the core that runs them. They are run from code/small, with the arguments given at the head of each file. On x86-64 the files to run are prepare.py and then climb.py; on AArch64 the file is build.sh (scheduled handlers) or leaves.sh (pieces of routines). The orders of whole products come from two searches that are among the generator's tests: TestSearchJobs searches by timing, and TestFindTurns searches with a model of cost. The searches are needed again only when a piece changes. After such a change, the generator stops if an order does not fit its piece, and an order that still fits may merely be slower. After a change of programs or tables, [stamps.sh](../tools/stamps.sh) writes into curve.c the new stamps of the backends that the host runs.

## Unusual usage in the assembly

Each row lists a construction that a reviewer may not expect, where its reason is written, and what it is checked by. "Proofs" means [the theorems on the assembly](../../../SOUNDNESS.md#c-and-rust-implementations). Names that start with check- are `make` targets, which [CHECKS.md](../CHECKS.md) describes. One of them, [check-steps](../CHECKS.md#rules-of-check-steps), single-steps the calls of a build, marks everything derived from a secret, and fails if a mark flows into a branch, an address or an unlisted instruction.

| construction | reason given in | checked by |
|---|---|---|
| registers and instruction schedule chosen by the generator (ifma and its inversion, sve, the long handlers of neon and words, most routines); interleaved instruction streams | emit.go, invert52.go, plan.go, weave.go, block.go | the tests of gen/, proofs; check-plain tests the text of `PLAIN=1` (not that of the routine in SVE2) |
| [orders](#orders) found by timing | order.go, a64order.go, plan.go, open521.go, a64turns.go | order_test.go, check-plain, proofs |
| moves of a register to itself in TWICE for Zen 5 on P-384 | order.go: they keep the core from taking in work ahead of time | timings |
| two inversions at once, with IFMA; in 512 bits on AMD's cores | invert52.go | invert_test.go, number_test.c, routine_test.c, pace_test.c, check-steps, proofs |
| constant masks written to mask registers from immediates, never loaded | avo.go | masks_test.go |
| a fence at the head of TWICE and STEP in 512 bits | chain.go | pace_test.c |
| loads from the code itself, by the handler that calls a routine for [k]G | [MACHINE.md](../MACHINE.md#routines) | routine_test.c, proofs (that they change no result and stay within a region of the stated size); timings from main memory, for the effect |
| prefetches of a call's code: at the entry, by ASK and in TWICE in 512 bits (x86-64), within SCAN and INVERT, the table scan and the inversion (AArch64), before and within routines | x86.go, invert52.go, a64field.go, remarks | check-steps; the effect by timings from main memory |
| floating-point arithmetic, in verification on Zen 2 and Zen 3 | doubles.go | check-reach and, for FMA, proofs: no entry for secrets reaches it; proofs of its results |
| a store to each page of stack before a routine | routines.go, a64routines.go: no guard page is skipped | guard_test.c; proofs, on x86-64 in [listed calls](../MACHINE.md#assembly-interface) on secrets, on AArch64 of the places of the stores in the handler's text |
| nops before returns (x86-64) | tools/shift.py | check-gen; the effect by the probe on Granite and Emerald Rapids |
| branches and addresses taken from constant rows, in two routines for [k]P on AArch64 | a64rows.go, svetable.go | the tests of gen/ (equal traces), routine_test.c, check-steps, proofs |
| jumps over padding before loops | avo.go | check-bytes |
| a handler of multiplications that also takes the next bytecode instructions (AArch64) | the contracts of the handlers | TestRanges (neon, sve), field_test.c, proofs |
| SVE2 on the low 128 bits, whatever the vector length | sve.go | check-arm (the handlers at 128, 256 and 512 bits; the routine is chosen only for vectors of 128 bits), proofs under the semantics of SVE in [the processor model](../../../proofs/README.md#the-processor-models), for any length |
| `bzhi` with a secret index, `shld`, `shrd`; in routines, moves, blends and shuffles named for floating point | invert52.go, words_x86.go, mulx384.go, words384x.go; [Security claims](../README.md#security-claims) | their time by timing tests only; their results as for any instruction |
| table scans by shuffles on secret indices | the contracts and remarks of SCAN, the table-scan instruction | field_test.c, proofs, check-steps |
| MXCSR set between fences; DIT set, then a barrier | x86.go, a64.go | check-steps; proofs of the order in [listed calls](../MACHINE.md#proofs) but not of the effect |
| fences between multiplications, vector widths by core | remarks at the fences; [chapter 11](../../../writeup/11-machine.md#implementation) | pace_test.c; proofs, for listed values of [PACE](../MACHINE.md#assembly-interface), the word that sets them, that the results stay; in routines only these, routine_test.c and text_test.go |
| on x86-64, addresses loaded through vector registers, loads of 16 bytes, trees of comparisons, padding | x86.go | check-steps, check-gen; the effect by timing tests and the probe on Granite and Emerald Rapids |
| instructions without effect, such as shifts by zero, from text shared between handlers or from loops of the generator | head of machine_x86_64.S (shifts by zero, in both files); a remark in neon521.go | proofs, as for any instruction |
| `.inst`, `hint`, `.byte`, `{vex3}` | heads of the .S files, remarks | check-bytes, check-bti, check-cpus |

## Ranges of limbs

Limbs have spare bits, and every sum and product must fit within them. For each backend that the host supports, [field_test.c](../tests/field_test.c) and [number_test.c](../tests/number_test.c) compare the bytecode instructions with plain arithmetic, up to the boundaries of the stated ranges; routine_test.c covers BASE, TIMES and the [divisions](../MACHINE.md#routines) DIVIDE and PAIR. The generator checks ranges for all inputs to the extent described below.

### x86-64

| code | how its ranges are established |
|---|---|
| products, sums and loops of ifma and ifma128; the routines with IFMA, at each call of a shared step | by following the instructions; eight ranges depend on arguments given in comments. The generator stops if a value made from a lane that holds no limb ends up in the place of a limb |
| products and sums of avx2; the routines with AVX2 and in floating point | by following the instructions; products across lanes in split521.go are tested at the ends of their ranges |
| routines in general registers | line by line, from the stated ranges of each operand and result; the code of the lines is tested at the ends of these ranges |
| mulx on P-521; bit budgets of the inversions | by checking the tables and constants from which the generator writes |
| SET, which turns a number below p into a field element, and GET; carries between whole words; growth of an inversion's values in one [update](../../../writeup/07-inversion.md#divsteps), which applies the matrix of a batch of divsteps to them | argued in comments |

### AArch64

The generator checks the ranges of lanes and columns in the scheduled handlers, which are the handlers of sve and the long handlers of neon and words. For the columns of a product cut by Karatsuba's method, the generator's check depends on an argument written in a comment. Such products occur in sve on P-521 and, on P-384, in neon, words and the routine for [k]G.

The generator's tests (mainly [a64ranges_test.go](a64ranges_test.go) and [a64invert_test.go](a64invert_test.go), running on the symbolic AArch64 emulator in [a64run_test.go](a64run_test.go)) pass symbolic limbs through the assembly text. For the code below (with the routines in separate test files), they show that when all limbs are in range, the results are correct modulo p and are within range again:

- in neon and sve: SET, GET up to its last reduction, the products (chains in which a product reads an earlier result run on random numbers only), ADD and SUB, and PLUS, MINUS and LESS, the sums without a carry;
- TWICE and STEP of neon and sve (their values at random points);
- in words: the product, square, sum and difference, and, in parts ([four384_test.go](four384_test.go)), TWICE and the four products at a time;
- in the inversion, with 2^521 − 1 as modulus: the sums in an update and at the end, as integers (their divisions are tested for exactness only on numbers);
- in the routines: the steps of the two on P-521 and of the one in SVE2, and single lines of the two in general registers on P-384 (halves and sums that select on a comparison run on numbers only), to which [woven384_test.go](woven384_test.go) ties the interleaved text.

STEP of words has no symbolic run; [formula_test.c](../tests/formula_test.c) tests it. The growth within one update and the packing of the divsteps are argued in comments.
