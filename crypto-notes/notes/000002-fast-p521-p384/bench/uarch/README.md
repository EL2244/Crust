# Microarchitecture measurements

This directory holds programs, written for [this note](../../README.md) on constant-time P-384 and P-521, that time short instruction loops both to detect data-dependent timing and to measure the cost of instructions. The loops are independent of the note's code, and their findings concern other code on these cores as well. On Intel's Ice Lake they show two effects that arise with no secret branch or address involved:

- A [load of a word that was just stored](#stored-words-on-ice-lake) varies in timing with the stored words, by as much as 155 cycles in a test loop lasting 2,000 to 19,000 cycles. The effect does not show in loads with an index register, in loads folded into arithmetic or in vector loads; disabling speculative store bypass removes it from the 64-bit `mov`.
- The timing of [vector integer multiplication](#operands-on-ice-lake) depends on its operands and on MXCSR (the control and status register for vector floating point), with a spread of up to 51 cycles out of roughly 300 with the SMT sibling thread idle. Setting all six exception flags removes the difference.

Neither effect appears on Cascade Lake or [Granite Rapids](#granite-rapids) when the core is quiet, meaning that its SMT sibling thread is idle. On those cores, however, as on Ice Lake, FMA timing depends on its operands while MXCSR holds its initial value. The loops for these two effects were not run on any other core, but some runs on Zen 4 and Zen 5 show differences in the reloads among the [controls of the timing test](../ct/README.md#controls), both at a base register plus a constant (*plain*) and through an index register. The sizes quoted are examples rather than bounds (see [Limits](#limits)). [Chapter 13](../../writeup/13-constant-time.md) explains both effects and the rules for avoiding them. Programs in ../ct measure a different effect of loaded words on [Zen 3 and 4](../ct/README.md#loaded-words-as-addresses-zen-3-and-zen-4), and [data-dependent prefetchers](../ct/README.md#data-dependent-prefetchers).

The next four sections report the measurements, their limits, the method and the commands, and describe a lint (a script listing the machine-code instructions that break those rules). The directory also contains measurements of instruction costs on [x86-64](#instruction-costs-on-x86-64) and [AArch64](#instruction-costs-on-aarch64) and of [the cost and coverage of Arm's DIT](#cost-and-coverage-of-dit). In addition, it has two small programs, one for [the probes](#the-probes-of-the-benchmark-program) of the [benchmark program](../README.md) (short loops that measure the clock and detect a shared core) and one for [signal frames](#signal-frames).

## Results

The loops ran on cloud machines with Ice Lake, Cascade Lake and Granite Rapids processors, without performance counters. Virtual machines of the same type may run on one physical host.

A *cell* is one class of words, for instance zeros or a repeated word, at a single distance, form and history. The distance counts the instructions in one loop iteration, the form is the load's instruction and the encoding of its address, and the history records whether the preceding call had the same input or a different one. [Method](#method) gives the details. Because the statistical unit is the process, an error means the standard error across nine processes (six in [some files](#running-it)). We say a cell shows a difference if its mean differs from that of a class of random words by more than both 1 cycle and 6 errors. Errors quoted below are medians over cells; in the noisiest cells the error is between 5 and 50 times the quoted value.

### Stored words on Ice Lake

Following a store to `[base+disp]`, the time taken by `mov r,[base+disp]` (64 or 32 bits, with or without a segment prefix) and by `pop` varies with the stored words. These are the *plain* loads. For the plain 64-bit load, [one sweep](results/reload-sweep.csv) across classes and distances finds differences from -155 to +99 cycles at distances between 90 and 216, in test-loop calls lasting between 2,000 and 19,000 cycles; in three more sweeps they stay between -73 and +64.

One word repeated, zeros, 0 or -1 at random, runs of four equal words and a single 1 among zeros all produce the effect. Whole words matter and partial ones do not: words that agree in 8 to 56 of their 64 bits show no difference. The only other form of load in the table that shows the effect is movzx of a byte. The plain load stops showing it when speculative store bypass is disabled (SSBD) for the thread. A count in parentheses is the count for the plain load in the same runs.

| load or setting | cells that show a difference, of those swept | error of a cell, cycles |
|---|---|---|
| plain, 64 bits | 87 of 708; 58, 44 and 37 in three further sweeps | 0.5; 1 to 2 |
| plain, under SSBD | 0 of 708 | 0.4 |
| with an index register; folded into add, adcx, mulx, or, rorx or cmov; vector | 0 of 192 each | 0.4 to 1.3 |
| movzx of a byte | 56 of 336 (plain load: 69) | about 2 |
| movzx of 16 bits; movsxd, also after stores of 32 bits; movsx of a byte, also after byte or vector stores | 0 of 336 each | about 2 |
| mov of 8 or 16 bits; movbe, also after vector stores; movsxd after vector stores; kmovb, kmovw and kmovq, kmovb also after its own stores | 0 of 336 each (plain load: 84, from -116 to +105 cycles) | 0.2 to 0.4 |
| plain, on Cascade Lake | 0 of 192 and 0 of 708 | 0.3, 0.4 |

The words are written by plain 64-bit stores unless a row names others. The effect behaves as a predictor for store-to-load forwarding would, but that mechanism is our inference, and the latency of a chain through `mov` shows no faster forwarding on this core ([chapter 13](../../writeup/13-constant-time.md#reload-timing-on-ice-lake)).

<details><summary>Further cases: shared cores, single loads, public words, other stores, latencies</summary>

- `pop` reaches up to +99 cycles. Random 4-bit digits produce the effect only at distance 174, by at most 4.4 cycles.
- When the core is shared, the plain load shows differences as large as +27 (error 1.6), whereas none appear for the indexed loads, the loads folded into add or mulx, a vector load and plain loads of public words (constants, next to stored words read by index), at two distances (errors 1 to 3).
- If each load runs a single time per call, twelve words differ by 1.3 cycles or less (error 0.1).
- Plain loads of public words placed among secret ones show no difference in any of four arrangements.
- If all stores to its address are indexed or vector stores, the plain load shows no difference, but after indexed stores one plain store ahead of the loop brings the effect back.
- For every form of mov, with or without SSBD, a dependent chain of store, load and add takes 6 cycles in loops of 1 and of 50 steps ([results/small.csv](results/small.csv)). Only an unrolled chain through pop is faster, at 4.5.

</details>

### Operands on Ice Lake

Eight bursts of sixteen multiplications last some 300 cycles. A process starts with MXCSR at 0x1f80. At this value the timing of all three instructions below depends on the operands. The first inexact operation changes the value to 0x1fa0, at which vpmadd52luq continues to show a dependence. At 0x1fbf (the value recommended by Intel, with all six exception flags set) none does. The figures in the table are differences in cycles between the slowest and the fastest class of operands on a quiet core ([mxcsr.csv](results/mxcsr.csv)), and a cell with three figures covers registers of 128, 256 and 512 bits.

| instruction | 0x1f80 | 0x1fa0 | 0x1fbf | classes that differ |
|---|---|---|---|---|
| vpmuludq | 27, 22, 23 | under 0.1 | under 0.1 | 0 against 28-bit limbs |
| vpmadd52luq | 51, 47, 42 | 49, 47, 42 | under 0.1 | all ones against the rest at 0x1f80, 0 against 52-bit limbs at 0x1fa0 |
| FMA | 50, 50, 40 | under 0.1 | under 0.1 | 0 against small values |

When the core is shared, the differences are as large or larger, and at 0x1fbf the classes lie within 1.2 cycles of random words. The only difference on Cascade Lake is for FMA at 0x1f80: 7 to 8 cycles on a quiet core between exact and inexact results.

Around a dependent chain, setting MXCSR and restoring it without fences adds 0 to 2 cycles if the caller already runs at 0x1fbf. If it does not, the cost is 162 to 173 cycles on Cascade Lake, 183 to 207 on two Ice Lake hosts and 193 to 206 on Granite Rapids.

### Granite Rapids

Store-to-load forwarding is fast on this core, yet no dependence on the stored words appears. A chain of store, load and add runs in 2 cycles if the load is a mov or a pop or is folded into add (3 if folded into or), and in 7 to 8 with an index register, with adcx or under SSBD.

| load | cells that show a difference, of those swept | error of a cell, cycles |
|---|---|---|
| plain | 0 of 708 in each of two sweeps | 1.9 and 0.7 |
| any other form | at most 1 of 192, as for loads of public words | 2 to 6 |
| loads that run once in a call | 0 of 360 | 0.07 |

Of the four extending loads timed, movzx of a byte is the only one with fast forwarding on this core, and also the only one that shows the effect on Ice Lake. On a quiet core, vpmuludq and vpmadd52luq keep constant timing at every MXCSR value (within 0.13 in one run, 0.4 in the other). FMA differs at 0x1f80 and at no other value, by -8 to +4 cycles.

### Cost of SSBD

The table gives the percentage by which SSBD increases the time of warm calls of key generation, ECDH, signing and verification in the [C implementation](../../code/small/C.md), as the range over the four calls and both curves ([programs](../tuning/README.md), [ssbd.csv](../results/tuning/ssbd.csv)). Calls with and without SSBD run in separate processes. In the first row, detection on the core chooses the [backend](../../code/small/MACHINE.md#backends) and the [routines](../../code/small/MACHINE.md#routines). The other rows force a backend and run no routine (portable is compiled by gcc 13).

| | Cascade Lake | Ice Lake | Sapphire Rapids | Emerald Rapids | Granite Rapids | Zen 3 | Zen 4 | Zen 5 |
|---|---|---|---|---|---|---|---|---|
| detected | 0.9 to 2.5 | 0.0 to 0.6 | 0.1 to 1.0 | 0.2 to 0.5 | 0.1 to 0.7 | 0.9 to 3.4 | 1.0 to 1.9 | 0.0 to 1.9 |
| ifma128 | | 0.1 to 0.4 | 0.2 to 0.4 | 0.2 to 0.4 | 0.3 to 0.5 | | | |
| avx2 | | 0.2 to 0.7 | 0.3 to 1.0 | 0.1 to 1.2 | 0.2 to 1.0 | | 1.0 to 2.7 | 0.0 to 1.1 |
| mulx | 0.5 to 1.3 | −0.7 to 1.3 | 0.2 to 1.4 | 0.0 to 1.4 | −4.8 to 1.6 | 0.4 to 3.7 | 1.5 to 2.1 | −0.8 to 1.6 |
| portable, P-384 | 0.1 to 0.3 | 0.4 to 1.2 | 4.2 to 4.8 | 4.2 to 5.0 | 4.0 to 5.6 | 4.8 to 5.5 | 3.2 to 4.9 | 4.3 to 4.8 |
| portable, P-521 | 1.1 to 1.4 | 1.7 to 2.5 | 4.1 to 11 | 9.4 to 15 | 8.2 to 13 | 8.4 to 9.2 | 8.6 to 9.7 | 6.7 to 7.7 |

The entry below −1 is for mulx on P-521: SSBD makes it faster on Granite Rapids, and the cause is not identified here.

## Limits

The programs for the two effects, `reload.c` and `mxcsr.c`, are isolated loops and were run only on a small number of Intel server hosts. Sizes and signs vary with the distance, the surrounding code and the mix of classes, so the figures should be read as examples, and none of them is a bound. "No difference" means that for the cases above no effect was larger than the stated errors. These machines do not let us set Intel's controls for data-independent timing (DOITM) and predictive store forwarding (PSFD).

- The reload effect occurs over a narrow range of distances, and most forms are run at 16 distances. Distance is counted at four instructions for each of the 12 words: for forms with more instructions it is 12 to 48 below the true count.
- Random words also recur: each word moves one slot further on in the next iteration, and a call passes over its words four times.
- A call counts as late when it takes over 40 cycles (10 in `mxcsr.c`) more than the median for random words, and the mean omits any call that is farther from that median than 6% plus three times that delay. This clips large differences, and for those the medians should be compared.

The lint is syntactic and cannot tell which words are secret. It treats pops of callee-saved registers before `ret` as public, overlooks writes made through another register or by a callee, and trusts indirect calls within the [MXCSR guard](../../writeup/13-constant-time.md#mxcsr-dependent-timing), which executes vector code between two fences while MXCSR is set to 0x1fbf. Branches and addresses that depend on secrets are not checked.

The lint, run over all of the x86-64 text of the [shared assembly](../../code/small/MACHINE.md), finds no plain load, no forbidden instruction (such as a division or a gather) and no multiplication outside the guard on any path from an entry point for secrets ([lint-small.txt](results/lint-small.txt)). It lists 1,471 masked memory operands and cannot follow how the eight entry points restore MXCSR; [lint_small.allow](lint_small.allow) leaves the masked operands to [`make check-steps`](../../code/small/CHECKS.md#rules-of-check-steps) and the restoring of MXCSR to [the proofs](../../code/small/MACHINE.md#assembly-interface).

## Method

`reload.c` stores 12 words, executes other instructions and reloads the words. It does this 40 times in a loop, and a call runs the loop four times. It varies the class of the words, the form of the load and the distance. `mxcsr.c` times eight bursts of sixteen vector multiplications by class of operands and MXCSR value.

To prevent bias, the inputs are generated up front and copied to the same address by the same code, and the class of each call is drawn at random. Calls are grouped by history and by the state of the SMT sibling thread, idle (*quiet*) or busy (*shared*), judged from the rate of additions just before and just after the call.

The comparison of each class with a class of random words uses the median, the mean without outliers and the share of late calls. The negative control is a second class of random words, and the positive control a real branch (`branch` in `reload.c`, `control` in `mxcsr.c`).

Of 4,136 quiet negative controls on Ice Lake, two meet the test for a cell. If some processes find too few quiet calls, a cell is left with fewer than nine (column `processes`), and a cell with two to four processes can meet the test by chance.

## Running it

    sh run.sh out            # build, run nine processes of each part, write out/*.csv; 10 to 20 minutes
    sh run.sh out sweep      # only one part; the parts are sweep ssbd forms loads partial once shared mxcsr small
    SETS="0 1 2" SEEDS="1 2 3 4 5 6" sh run.sh out sweep   # on CPUs 0, 1 and 2, six processes
    python3 lint_loads.py --selftest
    sh lint_small.sh         # the lint on the shared assembly

Building and running the programs requires x86-64 Linux, a C compiler and Python 3. The lint requires objdump.

| file | what |
|---|---|
| `reload.c`, `mxcsr.c` | the two loops, with `mxcsr.c` also timing what it costs to set MXCSR |
| `uarch.h` | the timer, cycles per tick, a test for a shared core, run-time code generation, statistics |
| `aggregate.py` | joins the lines of several processes into one line per cell |
| `lint_loads.py` | reports the plain loads, the multiplications outside the MXCSR guard, the masked memory operands and the forbidden instructions found in an object |
| `lint_small.sh`, `lint_small.allow` | run the lint on the shared assembly and on two copies with a planted fault, each of which the lint is required to report |
| `results/` | the runs above, though the files written by `run.sh` carry no `reload-` prefix in their names |

<details><summary>Columns and result files</summary>

The columns of `reload-*.csv` are processor, form, ssbd (1: bypass disabled), distance (instructions per iteration), call_before (the history), core (quiet or shared), class, processes, calls and base_cycles. After them come the difference and its error for the median, for the mean and for the fraction of calls more than 40 cycles late. Only quiet rows are kept in the sweeps. `mxcsr.csv` is laid out likewise, with kernel (the instruction and its width) and MXCSR value, except that late there means over 10 cycles. The cost of setting and restoring MXCSR and the latencies are in `small.csv`.

- `reload-narrow-loads.csv` holds the extending loads: the output of `reload`, run with their names and the distances 78:240:6 and merged by `aggregate.py`. `reload-loads.csv` holds the `loads` part of `run.sh`, over the same distances. Its forms that load mask registers depend on AVX-512 and are skipped where it is absent.
- For eight forms, `reload-forms.csv` holds the one of two runs that has the smaller errors.
- The `*-granite-rapids.csv` files come from six processes. `*-granite-rapids-2.csv`, taken on a second virtual machine, comes from nine.
- Files whose names contain `-repeat`, `-second-host` or `-third-machine` hold further runs on Ice Lake (`reload-sweep-second-host.csv` from six processes).
- The indexed load shows a difference in no cell of the four sweeps. Public words show one in 3 cells, within 3 cycles.
- The latencies in `small.csv` were measured with the chain incremented by 1, and at that increment the word carried through the chain is constant after eight steps. With the program's increment of 53, on the noisier second host (`small-repeat.csv`), each form of mov needs between 5.9 and 6.8 cycles.

</details>

## Instruction costs on x86-64

`x86_prices.py` writes single-instruction loops, mixes of two or three kinds, and dependent chains; `x86_prices.c` times them on a core with an idle sibling thread and reports the median over 31 runs.

Each cell gives figures for 128, 256 and 512 bits; Zen 3 cells cover 128 and 256. The rows "beyond the sum" report how far a chain through two instructions runs past the sum of their two latencies.

<!-- prices -->
| | Cascade Lake | Ice Lake | Granite Rapids | Zen 3 | Zen 4 | Zen 5 |
|---|--:|--:|--:|--:|--:|--:|
| *per cycle* |  |  |  |  |  |  |
| zeroing xor (issue width) | 4 | 5 | 5.7 | 5.7 | 6 | 6.7 |
| add | 4 | 4 | 4.9 | 4 | 4 | 5.2 |
| mulx | 1 | 1 | 1 | 1 | 1 | 1.5 |
| shlx | 2 | 2 | 2 | 2 | 2 | 3 |
| shld | 1 | 1 | 1 | 0.7 | 0.7 | 1 |
| bzhi | 2 | 2 | 1 | 2 | 2 | 3 |
| adcx, adox and shlx together | 2 | 2 | 2 | 3 | 3 | 3 |
| vpmadd52luq | – | 2, 2, 2 | 2, 2, 2 | – | 2, 2, 1 | 2, 2, 2 |
| vpmuludq | 2, 2, 2 | 2, 2, 2 | 2, 2, 2 | 2, 2 | 2, 2, 1 | 2, 2, 2 |
| vpaddq | 3, 3, 2 | 3, 3, 2 | 2.9, 3, 2 | 4, 4 | 4, 4, 2 | 4, 4, 4 |
| vpsrlq | 2, 2, 1 | 2, 2, 1 | 2, 2, 1 | 2, 2 | 2, 2, 1 | 2, 2, 2 |
| vpshufd | 1, 1, 1 | 2, 2, 1 | 2, 2, 1 | 2, 2 | 3, 3, 1.5 | 4, 4, 4 |
| valignq | 1, 1, 1 | 1, 1, 1 | 1, 1, 1 | – | 2, 2, 1 | 2, 2, 2 |
| vector load | 2, 2, 2 | 2, 2, 1.1 | 3, 3, 2 | 2, 2 | 2, 2, 0.9 | 2, 2, 2 |
| vector store | 1, 1, 1 | 2, 2, 1 | 2, 2, 1 | 1, 1 | 1, 1, 0.5 | 2, 2, 1 |
| vpmadd52luq and vpaddq, one to one | – | 3, 3, 2 | 3, 3, 2 | – | 3.8, 3.8, 1.8 | 4, 4, 4 |
| *latency, cycles* |  |  |  |  |  |  |
| mulx: low word, high word | 3, 4 | 3, 4 | 3, 4 | 3, 4 | 3, 4 | 3, 4 |
| vpmadd52luq | – | 4, 4, 4 | 4, 4, 4 | – | 4, 4, 4 | 4, 4, 4 |
| vpmuludq | 5, 5, 5.4 | 5, 5, 5.4 | 5, 5, 5.5 | 3, 3 | 3, 3, 3 | 3, 3, 3 |
| vpaddq | 1, 1, 1 | 1, 1, 1 | 1, 1, 1 | 1, 1 | 1, 1, 1 | 2, 2, 2 |
| valignq | 1, 3, 3 | 1, 3, 3 | 1, 3, 3 | – | 2, 3, 4 | 2, 3, 5 |
| vpermt2q | 3, 3, 3 | 3, 3, 3 | 3, 3, 3 | – | 3, 4, 5 | 3, 4, 5 |
| vpermq (256, 512) | 3, 3 | 3, 3 | 3, 3 | 6.6 | 4, 4 | 4, 4 |
| beyond the sum: vpmadd52luq, vpaddq | – | 1.4, 1.4, 2.1 | 1.4, 1.4, 3.8 | – | 0, 0, 0.1 | 0, 0, 0 |
| beyond the sum: vpmadd52luq, vpsrlq | – | 2, 2, 2.9 | 2, 2, 3.9 | – | 0, 0, 0 | 0, 0, 0 |
| beyond the sum: vpmuludq, vpaddq | 0.4, 0.4, 0.4 | 0.4, 0.4, 0.6 | 0.4, 0.3, 2.4 | 0, 0 | 0, 0, 0.1 | 0, 0, 0 |
| beyond the sum: vpmuludq, vpsrlq | 1, 1, 1.5 | 1, 1, 1.5 | 1, 1, 2.4 | 0, 0 | 0, 0, 0 | 0, 0, 0 |
| store, then load of the same width | 5, 7.5, 7.1 | 5, 7.5, 7.6 | 6, 7.6, 6.7 | 9, 10 | 9, 10, 12.3 | 9, 9, 11 |
| store, then load of its high half (256, 512) | 7.3, 7.4 | 7.5, 6.9 | 7.5, 7 | 10 | 10, 11 | 9, 11 |
| two stores, then a load across them | 16.2, 17.2, 18.4 | 19, 20, 22 | 20, 20, 22.7 | 20, 21.5 | 21, 22.4, 25.6 | 15.7, 15.7, 17.7 |
| *cycles an instruction* |  |  |  |  |  |  |
| FMA on normal numbers | 0.5, 0.5, 0.5 | 0.5, 0.5, 0.5 | 0.5, 0.5, 0.5 | 0.5, 0.5 | 0.5, 0.5, 1 | 0.5, 0.5, 0.5 |
| FMA with a subnormal factor | 133, 133, 143 | 118, 118, 123 | 122, 122, 131 | 0.5, 0.5 | 0.5, 0.5, 1 | 0.5, 0.5, 0.5 |
| vmulpd with a subnormal result | 134, 134, 139 | 116, 116, 121 | 124, 124, 129 | 0.5, 0.5 | 0.5, 0.5, 1 | 0.5, 0.5, 0.5 |
<!-- /prices -->

The mixes in `results/prices-CORE.csv` show which kinds of instruction share ports. At 128 and 256 bits on the Intel cores, the times of a multiply-add and a shift add up. At 512 bits the same cores run any two register operations in one cycle unless both are shifts or both are permutations. Zen 5 runs two multiply-adds and two additions in one cycle at all three widths. A half-width load that starts one word into the stored value waits, on the Intel cores, 16 to 20 cycles, about as long as a load across two stores (rows `half_at_one_word`).

    python3 x86_prices.py build && cc -O2 -I.. -Ibuild -o build/x86_prices x86_prices.c build/x86_prices.S
    taskset -c 2-5 build/x86_prices > results/prices-CORE.csv      # half a minute
    python3 x86_table.py                                           # writes the table above

## Instruction costs on AArch64

The programs here time the instructions available to the note's AArch64 code, for throughput and for latency, and the design of that code is based on these figures. The loops that `a64_prices.py` writes repeat one instruction, form dependent chains for latency, or mix two kinds of work. `a64_prices.c` runs each loop nine times in a pinned process, for about 1 ms each time, and keeps the fastest run. Without access to the cycle counter, as in the files here, timer ticks are converted to cycles using a chain of one-cycle additions.

    mkdir -p build && python3 a64_prices.py build && cc -O2 -o build/a64_prices a64_prices.c build/a64_prices.S -I build
    taskset -c 3 build/a64_prices > results/prices-CORE.csv

Dense vector work after a pause, and scalar work following vector work, are timed by `a64_wake.c`, with results in `results/wake-neoverse-*.csv`. These results were recorded on Neoverse N1, V1 and V2 running in cloud virtual machines.

### Cost and coverage of DIT

PSTATE.DIT is the mode in which Arm lists instructions as having data-independent timing. A call of the C and Rust implementations sets the bit, runs a barrier so that no later instruction runs ahead of the write (`sb`, or `dsb nsh` and `isb`), and restores the bit at its end ([chapter 13](../../writeup/13-constant-time.md#dit-and-landing-pads-on-arm)). `a64_dit.c` times this sequence around 200 dependent additions and around 1,600 independent ones, without a barrier and with each of the two barriers. It then times whole calls of the [C implementation](../../code/small/C.md) with the bit set and with it left clear, and in both cases the barrier runs. The control is a second [curve structure](../../writeup/A-lifting.md#stored-state) with the bit set ([dit-neoverse.csv](results/dit-neoverse.csv), three processes each on Neoverse V1, V2 and N3). Setting and restoring the bit without a barrier adds at most 1.4 ns. With `dsb nsh` and `isb` it adds 8 to 19 ns, and with `sb`, an instruction that the V1 host does not report, it adds 2 to 8 ns. Key generation, ECDH and signing take the same time to within 0.2% whether the bit is set or clear. This holds both for the backend chosen by detection and for the portable code.

`dit_forms.py` compares every instruction form in the AArch64 text of the [shared assembly](../../code/small/MACHINE.md), whether or not secrets reach it, with [an extract of Arm's pages](../../code/tools/dit_a64.txt). A form is a mnemonic together with its kind of registers and operands, with no distinction between addressing modes. The comparison skips 21 of these forms: the forms of branches, prefetches, barriers, pointer authentication, addresses of code, the accesses to DIT, `bti`, `brk` and `nop`. The requirement that no secret reaches a branch or an address is left to [`make check-steps`](../../code/small/CHECKS.md#rules-of-check-steps). The extract marks none of the other 122 forms as lacking the promise of data-independent timing. It makes the promise for seven SVE forms conditional on SVE2 or on a fixed predicate: the SVE text runs only where SVE2 is reported, and only `ptrue` and `pfalse` write predicates. The extract lacks three forms: `lsl` by a register, which shifts a constant by a public count; the vector `bic` on registers; and the `st1` of a single lane, with which the table scans store what they select ([dit-forms.txt](results/dit-forms.txt)). For the last two we rely on the [timing tests](../ct/README.md).

    make -C ../../code/small OUT=$PWD/build $PWD/build/libfastp.a
    cc -O2 -I../../code/small/c -o build/a64_dit a64_dit.c build/libfastp.a && taskset -c 3 build/a64_dit      # the columns of dit-neoverse.csv after the first two
    python3 dit_forms.py

## The probes of the benchmark program

`probes.c` prints, for a given machine, the readings of the two probes in [the benchmark program](../README.md#shared-cores): the clock probe, which measures the core's frequency, and the window probe, which detects whether another hardware thread shares the core. It also prints the step of the time-stamp counter and the gaps that interrupts and the hypervisor cause in a loop (`results/probes-CORE.csv`).

    cc -O2 -I.. -o probes probes.c && taskset -c 2-9 ./probes 60

## Signal frames

`sigframe.c` prints the size of the register state that Linux saves for a signal, and how far below the stack pointer the state and the full frame extend, which the [clearing of the stack](../../writeup/13-constant-time.md#signal-frames) has to cover. On Granite Rapids the state occupies 2,820 bytes, rising to 11,012 once the thread has used AMX, with the tile data beginning at byte 2,816 ([sigframe-granite-rapids.csv](results/sigframe-granite-rapids.csv)). The state is aligned to 64 bytes, so the distances vary with the stack pointer.

    cc -O2 -o sigframe sigframe.c && ./sigframe
