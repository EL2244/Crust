# Tests for leaks

Taint tracking on the machine code finds no branch, address or instruction of variable time that depends on a secret, apart from the outcomes of checks and the last challenge. Apart from their arguments and results in the caller's frame, the public calls leave no secret in registers, on the stack or, with the allocator of `tmqom`, which wipes what is freed, in freed memory. On nine x86-64 processors, the running time does not track the secrets tried, except in nine cases on Granite Rapids, Zen 3, Zen 4 and Zen 5, none above roughly 0.02% of the operation's time, or 0.05% with speculative store bypass disabled. For 8 of the 468 results, all from calls of 900,000 cycles or more, noise on the machine was too high for a verdict.

The tools and their method are those of [tools/ct](../../../../tools/ct/README.md). This folder holds the [adapter](src/lib.rs) for the [Rust code](../../rust/README.md). It shares its plumbing with [note 000006](../../../000006-faest/bench/ct/README.md), which tests the ciphers, hashes and MPC commands that this code calls. The files and channels of `tmqom` are not tested here.

## What is tested

A *line* is the committed polynomial of a repetition, *batching* combines the equations with the first challenge, ψ is the linear map added to the output of AES at each node, and a *ticket* is the hidden value with its MAC, as a signer is shown them in round 2.

| Group | Operations | Special inputs |
| --- | --- | --- |
| field | embedding of GF(16), products, inner products, scaling, batching, the map ψ on nodes | zeros, ones, single bits, runs, sparse, dense, repeated bytes and words, fixed; both factors zeros, ones or equal |
| trees | one tree, its commitments and line, the selection from the table, the last hash; a party's lines | the same; shares as below |
| equations | one equation on one vector and on all vectors of a signature; a party's part of the same | zeros, ones, sparse, repeated bytes, fixed; shares as below |
| rounds | reading and writing a share, the choice of the quorum, both rounds, refusal of a damaged record and of a forged ticket, splitting, the step after the message | share, pair keys, seed and table as above; a tag that is wrong in its first or last byte |
| long calls | key generation, presigning and signing of the single signer; a party's small trees, with and without masked wires, and its key generation | key, roots and master seed as above; shares all zeros, all ones, sparse or dense |
| system coins | key generation and signing of the single signer with coins from the system | taint tracking only |
| parties | presigning against a stand-in for the MPC; key generation, presigning and signing in 2-of-3 and 3-of-5 groups | taint tracking only |

For a party's own computation, a stand-in answers each command of the MPC with new secret shares and each opening with fixed values. The 2-of-3 and 3-of-5 groups run only party 0, on recorded messages, with both sets on the three-party MPC and the fast set also with fewer rounds and on the Shamir-based MPC. Timed operations keep the last challenge fixed, save for complete signatures, for which messages are picked so that one of the first eight counters is valid. Inner functions run under the MXCSR value that the public calls set. Operations with the same code and sizes in both sets are timed for the fast set.

Each processor has its own build, with its `target-cpu`, the profile `measure` and the wiping allocator. The build uses a copy of the crates in which private functions are public. The compiler can inline that copy differently from `tmqom`. In this copy [public.py](public.py) marks what becomes known: the input of the last challenge, whether a checksum or a MAC is right, and note 000006's list for the MPC, which includes all messages to all parties. Values that the MPC opens to all are also public. The adapter supplies randomness and clocks. For taint tracking and leftovers, the allocator draws its large blocks from `malloc` rather than from its pool.

## Timing

The test compares calls on each *class* of special inputs with calls on random ones, and a *finer test* compares random inputs among themselves. A difference that is flagged but neither confirmed nor excluded when repeated is *open*. The *detection limit* is the shift in time that is flagged nine times out of ten. The table counts the results per processor and gives, for every group, the median and the largest detection limit for a shift of a class, in cycles. An operation whose result was open or noisy was rerun, in some cases twice and for longer (`--seconds 40`), and the last result counts. If the result stayed that way, nothing is claimed. Outside the public calls Zen 2 ran twice; the lower limits count. The limits by operation are in [table.md](results/table.md) and all columns in [cells.csv](results/cells.csv). The machines are shared hosts with a constant-rate clock and speculative store bypass enabled ([processors.txt](results/processors.txt)).

| processor | passed | differs | open or noisy | field | trees | equations | rounds | long calls |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Cascade Lake | 52 of 52 | 0 | 0 | 0.11, 0.37 | 4.9, 81 | 353, 2,278 | 3.8, 615 | 9,516, 49,420 |
| Ice Lake | 49 of 52 | 0 | 3 | 0.095, 0.23 | 4.5, 31 | 342, 683 | 9.6, 360 | 10,940, 34,750 |
| Sapphire Rapids | 49 of 52 | 0 | 3 | 0.099, 0.23 | 2.7, 27 | 192, 1,707 | 2.9, 368 | 12,090, 30,710 |
| Emerald Rapids | 52 of 52 | 0 | 0 | 0.095, 0.22 | 2.9, 23 | 205, 1,408 | 3.2, 524 | 12,455, 24,440 |
| Granite Rapids | 50 of 52 | 1 | 1 | 0.09, 0.33 | 5.5, 92 | 228, 1,390 | 4.2, 1,932 | 12,020, 31,380 |
| Zen 2 | 51 of 52 | 0 | 1 | 0.32, 0.35 | 2.6, 27 | 133, 480 | 5.7, 531 | 11,920, 47,740 |
| Zen 3 | 51 of 52 | 1 | 0 | 0.3, 0.37 | 5.4, 59 | 183, 993 | 3.1, 746 | 5,786, 50,010 |
| Zen 4 | 48 of 52 | 4 | 0 | 0.39, 0.43 | 2.4, 22 | 215, 888 | 3.8, 190 | 5,384, 19,630 |
| Zen 5 | 49 of 52 | 3 | 0 | 0.44, 0.5 | 3.2, 18 | 46, 183 | 3.9, 554 | 3,594, 15,770 |

All nine differences recurred in new processes of their runs; taint tracking traces none of them to a branch or an address. The table below compares them with a separate run ([other-run.csv](results/other-run.csv)) and a run with SSBD, the setting that disables speculative store bypass. Differences are in cycles unless they concern the share of early or late calls; *scatter* is the spread among the random inputs of the main test. The records also contain such runs on Zen 3 for the inner product, which passes, and for reading a share, which passes but for a scatter of 0.49 in the other run.

| Processor | Operation | Cycles | Difference | Other run | With SSBD |
| --- | --- | --: | --- | --- | --- |
| Granite Rapids | one tree, short set | 41,780 | 8.1 among random inputs | open, 5.4 | none; limit 2.4 among random inputs, 22 for a shift |
| Zen 3 | writing a share, fast set | 4,905 | 0.094 among random inputs | 0.051 | none |
| Zen 4 | sum of products, fast set | 254 | 0.025 among random inputs | 0.042 | 0.14 in 305 cycles; 0.09 percentage points, across classes, in the share of early calls |
| Zen 4 | one tree, fast set | 8,766 | 0.14 among random inputs | 0.15; 0.48 by the test of scatter | none; limits 0.093 and 0.49 for these tests, 0.78 for a shift |
| Zen 4 | selection from the table, short set | 1,225 | 0.04 percentage points, across classes, in the share of late calls | none | none |
| Zen 4 | a party's lines, fast set | 16,810 | 1.8 among random inputs | none | none |
| Zen 5 | commitments and line of a tree, fast set | 17,560 | 2.4 among random inputs; up to 3.0 less for leaves with structure | 3.4 among random inputs | 0.6 across classes |
| Zen 5 | the same, short set | 114,900 | 5.5 across classes | open, 5.3 | 5.1 across classes |
| Zen 5 | round 1 with a fixed quorum | 30,220 | 6.3 less for a seed of zeros | 6.9 less | none; limit 4.3 |

On Granite Rapids SSBD removes the difference, in line with the [data-dependent prefetcher](../../../000002-fast-p521-p384/writeup/13-constant-time.md#data-dependent-prefetchers) of this core. The causes on Zen are not isolated here. On Zen 3 and Zen 4, the differences among random inputs follow the pattern that [note 000002 traces to loads](../../../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4) on these cores. On Zen 5, structured leaves and a seed of zeros run faster than random ones. Real leaves are AES outputs; real seeds are uniform. Which results differ at this scale depends on the build. In [other builds](results/other-build.csv), the inner product differed on Zen 3, and the commitments and the lines of the short set on Zen 4.

The field arithmetic multiplies secrets by `vpmullw`, whose time on Ice Lake [depends on its operands](../../../000004-fast-frodokem/writeup/5-constant-time.md#multiplications-and-mxcsr) unless MXCSR is set as the public calls set it. Our operations show no difference there even without the setting, at limits between 0.07 and 0.25 cycles ([bare.csv](results/bare.csv)). The timing test detects planted comparisons that stop early ([planted.txt](results/planted.txt)).

## Taint tracking and leftovers

steptaint follows secrets on the processor itself and Memcheck under Valgrind; scan searches registers, stack and heap after a call.

| Check | Operations | Builds | Reports |
| --- | --: | --- | --- |
| steptaint | 68 | `skylake`, `cascadelake`, `icelake-server`, `znver3`, `znver4`; the first and third also in the profile `release` | none |
| Memcheck | 70 | `skylake` | none |
| leftovers of public calls, by steptaint and by scan | 32 | as for steptaint | none |
| parties, by steptaint with leftovers, one run each | 12 | `skylake`, `cascadelake`, `icelake-server` | none but the outcomes of the MPC's checks |

The output is in [taint.txt](results/taint.txt), with long lines cut. Before it looks for leftovers, the adapter clears its frame, which holds the call's arguments and results. A control build has no clearing, no MXCSR setting, comparisons that stop early and a branch on a node of a tree. The tools report each of these changes ([planted.txt](results/planted.txt)).

## Limits

A pass holds for the named classes, builds and processors, with warm caches, and for the calling process only. Effects of a few cycles are visible only in the short operations: the limits for calls of millions of cycles are too wide for them, and long calls get neither the finer test nor controls in the same run. Presigning in the MPC is timed only in parts, and only the profile `measure` is timed. Taint tracking follows honest runs of party 0 on batches of one and the listed refusals; the builds for Sapphire, Emerald and Granite Rapids, Zen 2 and Zen 5 are timed but not tracked. No test here targets data-dependent prefetchers, power, faults, transient execution or a neighbouring thread. [Note 000002](../../../000002-fast-p521-p384/writeup/A-lifting.md#processors) lists effects on compiled code and says where SSBD helps.

## Running

    pip install -r ../../../../tools/ct/requirements.txt
    bash build.sh out native                               # a minute; any names that rustc takes for target-cpu
    bash run.sh inner out/native runs/NAME --cpus 1,2,3,4 --label NAME    # also rounds, long, bare: 3 to 12 minutes each
    bash run.sh inner out/native runs/NAME-2 --cpus 1,2,3,4 --label NAME --only 'short_ct tree$' --no-controls --finer 6 --ssbd   # second table
    make -C ../../../../tools/ct/steptaint; make -C ../../../../tools/ct/scan
    bash run.sh taint out/native runs/NAME                 # also cleared, scan, party (20 minutes, 10 GB)
    bash run.sh valgrind out/skylake runs/skylake          # after the steps in tools/ct/valgrind
    PLANTED=1 bash build.sh planted native                 # the controls; PROFILE=release gives the other profile
    bash run.sh collect - runs; python3 summary.py         # results/ and the first table
