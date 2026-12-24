# Tests for leaks

These tests look for leaks of secrets in the compiled [Rust code of Potluck](../../potluck/rust/README.md). In builds for ten targets, taint tracking of the machine code finds no branch, address or instruction of variable time that depends on a secret; the calls that clear their traces leave no secret behind. On five of nine processors the running time shows no dependence on secrets. On Zen 3, Zen 4, Zen 5 and Granite Rapids, some operations on bit matrices and shares, and SHAKE on Zen 4, execute the same instructions and run slightly faster or slower on data with many zero or repeated words, by under 0.1% of a call. On Zen 3 and Zen 4 a handful also vary across random inputs, by up to two cycles; two do in the stored run. The timing tests are sensitive to a few tenths of a cycle in a short primitive, up to 22 cycles in a round of signing, and several thousand in a full signature.

The tools and their method are those of [tools/ct](../../../../tools/ct/README.md). This folder holds the adapter for our crates. The code's [glossary](../../potluck/rust/docs/glossary.md) defines the terms. The program `tfaest` with its files and sockets is tested [separately](../../potluck/rust/docs/testing.md#taint).

## What is tested

| Group | Operations | Special inputs |
| --- | --- | --- |
| [primitives](src/primitives.rs) | AES, the stream, Keccak, SHAKE, fields, bit matrices, AES-GCM, ML-KEM | zeros, ones, single bits, runs, sparse, dense, repeated bytes and words, fixed |
| | comparison, rejection of a GCM tag, decapsulation | also equal, or wrong in the first or last byte; a ciphertext of noise or zeros |
| [rounds](src/signing.rs) | key generation, splitting, the encoding of a share, both rounds, rejection of a ticket | key, coins, share, pairs' keys, seed |
| prover | the steps of signing without grinding, four parameter sets | key, root of the tree |
| signer | whole signatures, eight schemes, timed for the fast sets only | key |
| [MPC commands](src/mpc.rs) | random bits, inputs, products, masked products, inversion, chi and products in GF(2¹²⁸) on 1,024 lanes; *wide* products, which go through each king in turn | share, randomness, messages |
| checks | the check of these commands and an opening, in an honest run | one fixed sharing |
| parties | setup, key generation, import, resharing, presigning, v3 signing | taint tracking only |

Outside the primitives the special values are zeros, ones, sparse, repeated bytes, alternating bits and one fixed value. Where an operation has several secrets, they are also all zeros or all ones simultaneously ([classes.py](classes.py)). Public values that steer the code are held fixed, namely the challenge in the prover and the rounds, and the coins in the checks. Complete signatures get fresh public values per input, picked so that grinding stops within eight counters. The last three groups run party 0 alone on given or recorded messages ([replay.rs](src/replay.rs)), for `rep3` and for `shamir` among five parties with seeded and with dealt masks.

Every processor has a separate build, with its `target-cpu`, the profile `measure` and the wiping allocator; the compiler can inline differently than in `tfaest`. The build uses a copy of the crates, in which [public.py](public.py) closes links without threads and marks eleven expressions as public, namely coins and masked openings of the checks, messages to all parties, the answers in the rounds and the input of the last challenge. The adapter marks public keys, openings to all parties and the results of ML-KEM, and supplies randomness and clocks ([system.rs](src/system.rs)). Its link has a fence before it copies a message; the links of `tfaest` have none.

## Timing

For each processor the table counts the operations that pass, differ or are too noisy to judge, and gives, group by group, the median and the largest detection limit (the shift that is flagged nine times out of ten) in cycles. [cells.csv](results/cells.csv) holds every column, and [table.md](results/table.md) lists the limits by operation. The machines are shared hosts with a constant-rate clock and speculative store bypass enabled ([processors.txt](results/processors.txt)).

| processor | pass, differ, noisy | primitives | ML-KEM | rounds | MPC commands | long | signer |
|---|--:|--:|--:|--:|--:|--:|--:|
| Cascade Lake | 68, 0, 1 | 0.099, 4.1 | 14, 19 | 1.2, 14 | 8.5, 26 | 1,670, 11,370 | 780, 828 |
| Ice Lake | 67, 0, 2 | 0.096, 8.4 | 4.4, 11 | 1.8, 22 | 12, 35 | 2,512, 5,594 | 2,915, 6,251 |
| Sapphire Rapids | 69, 0, 0 | 0.24, 3.7 | 5.2, 10 | 1.4, 15 | 19, 49 | 2,681, 11,590 | 1,341, 2,513 |
| Emerald Rapids | 69, 0, 0 | 0.16, 4.1 | 4.4, 9 | 1.4, 15 | 9.9, 23 | 1,988, 6,901 | 1,384, 1,442 |
| Granite Rapids | 67, 2, 0 | 0.17, 7.5 | 5.1, 12 | 1.2, 15 | 13, 41 | 1,511, 7,250 | 230, 293 |
| Zen 2 | 68, 0, 1 | 0.41, 5.5 | 3, 11 | 1.9, 12 | 16, 156 | 6,423, 29,980 | 2,956, 3,940 |
| Zen 3 | 64, 3, 2 | 0.35, 11 | 7.3, 14 | 1.1, 17 | 28, 165 | 2,463, 11,810 | 1,034, 1,700 |
| Zen 4 | 59, 10, 0 | 0.4, 4.5 | 4.9, 8.8 | 1.8, 19 | 6.3, 25 | 2,176, 5,194 | 1,265, 1,497 |
| Zen 5 | 64, 5, 0 | 0.46, 4.4 | 4.2, 8.1 | 1.6, 19 | 6.1, 14 | 1,301, 4,392 | 1,134, 2,599 |
| Ice Lake, AVX2 build | 26, 0, 0 | 0.13, 8.1 | 13, 17 |  |  |  |  |
| Zen 4, AVX2 build | 25, 1, 0 | 0.38, 6.6 | 4.8, 14 |  |  |  |  |
| Zen 3, core cycles | 14, 2, 0 | 0.18, 6.5 |  |  | 19, 62 |  |  |
| Zen 4, core cycles | 10, 6, 0 | 0.49, 6.5 |  |  | 11, 29 |  |  |
| Zen 5, core cycles | 15, 1, 0 | 0.39, 4.8 |  |  | 5.4, 12 |  |  |
| Zen 3, second run | 2, 0, 0 |  |  | 1.4, 1.6 |  |  |  |
| Zen 3, SSBD | 2, 0, 0 |  |  | 1.1, 1.5 |  |  |  |
| Zen 4, SSBD | 2, 4, 0 |  |  |  | 9.5, 25 |  |  |

The column *long* covers the prover, the checks and the wide products. We make no claim for noisy operations, the long ones of more than a million cycles. In the first nine rows, an operation that is noisy or unsettled (a flag neither stands nor clears) runs a second time, and that run is stored; unsettled ones count as differing. The counts include passes for which a limit for late calls is missing; [table.md](results/table.md) marks them. The final rows rerun some operations in a build for `skylake`, with the counter of core cycles (`--options=-a`), a second time, or with speculative store bypass disabled (SSBD, `--ssbd`).

**Special inputs.** [differences.csv](results/differences.csv) lists the shifts of single classes, standing or unsettled; differences across all classes are in cells.csv alone.

- *Zen 4.* All-zero shares and messages shorten six of the MPC commands by up to 24 of 69,000 cycles and the wide products by up to 1,000 of 1.2 million; a seventh command shifts in the short runs of [fences.txt](results/fences.txt). Ones, repeated bytes and fixed inputs show no difference. Shares in an honest run are uniform, and a peer knows the messages it sends. The four shifts that were timed again persist under SSBD, and in core cycles, where one of them is unsettled. Products in GF(16) differ by 0.4 cycle, and eight-way SHAKE in the share of early calls.
- *Zen 3.* On data with many zeros, two operations on bit matrices run faster, by up to 0.6 cycle and by 0.2 in core cycles.
- *Zen 5.* Five primitives run faster on zero or repeated words, by at most 16 cycles out of 33,000. Four of them pass when counted in core cycles, consistent with a clock frequency that varies with the data.
- *Granite Rapids.* A sum and a wipe of 8 KB differ by 0.06 cycle or less.

On Zen 4, random words whose low six bits are zero shift the time as zeros do, which fits the [effect of loaded words](../../../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4) on Zen 3 and Zen 4. The code has a fence after two such loads (`ct::settled`, in sums of matrices and in Keccak without AVX-512), and all other loads are as the compiler emits them. The fences remove two differences at a cost of 1 to 3% of a command. A third goes with them in runs that also add the fence in the adapter's link ([fences.txt](results/fences.txt)).

**Random inputs.** In the finer test of tools/ct, which compares 256 random inputs across processes, random inputs differ among themselves by 0.1 cycle r.m.s. in one operation of the AVX2 build on Zen 4, slices of a matrix. On Zen 3 the random inputs of the main test scatter by 2 of 33,000 cycles in round 1, and neither a second run nor a run with SSBD repeats this. These sizes lie close to the limits; other runs flag other operations. The wiping allocator leaves unused bytes at both ends of the blocks that it takes from `malloc`. In a build without them and without the fences, eight operations differ by up to 0.7 cycle, including MPC commands, and SSBD removes only some of these differences ([unpadded.csv](results/unpadded.csv)). We infer that `malloc` loads words of a neighbouring block before testing whether the block is free, which runs into the same effect. Other builds can show it elsewhere, since compiled code follows no rule against it beyond the two fences.

## Taint tracking and leftovers

| Check | Tool | Operations | Targets | Result |
| --- | --- | --: | --- | --- |
| [taint](results/taint.txt) | steptaint | 69 | ten | no secret in a branch, an address or an instruction of variable time; no vector product of secrets outside the MXCSR setting of the [guard](../../potluck/rust/docs/testing.md#erasure-and-durability) |
| [valgrind](results/valgrind.txt) | Memcheck | 73 | `skylake` | the same for branches, addresses and divisions |
| [cleared](results/cleared.txt) | steptaint | 20 | ten | as for taint, and nothing left on stack or heap |
| [scan](results/scan.txt) | scan | 20 | ten | nothing left in memory or registers |
| [parties](results/parties.txt) | steptaint | 19 | four | as for cleared, nor in registers; 2.3 to 4.3 billion instructions |

The ten targets are those of the nine processors and `skylake`; the four are `skylake`, `icelake-server`, `sapphirerapids` and `znver4`. Nine lines may branch on the outcome of comparing secrets, for example a MAC or a checksum ([public.py](public.py)); any branch in such a line is exempt.

The checks for leftovers, cleared and scan, cover ML-KEM, the group *rounds* and entire signatures. Signatures under the small sets get their taint tracking there, one run apiece. For these checks all blocks come from `malloc` rather than the allocator's pool, and are wiped when freed. Returned values may pass through registers ([left.txt](left.txt)), which scan tells from other bytes. The tests named [residue](../../potluck/rust/docs/testing.md#erasure-and-durability) cover the other guarded calls, and [taint.sh](../../potluck/rust/scripts/taint.sh) the pad of the system's randomness.

As a control, `PLANTED=1` removes the clearing and the MXCSR setting, makes a mask by a branch and lets comparisons stop early ([planted.txt](results/planted.txt)). Then all 20 operations of cleared and scan and the 15 shorter protocols are reported, and the 24 operations of taint that use the planted code. At a limit of 3 cycles, the timing test on Ice Lake detects the branch and the comparisons but not the missing MXCSR setting in encapsulation.

## Limits

A pass holds for the named classes, builds and processors, with warm caches, and solely for the calling process. The limits for calls of millions of cycles are too wide for effects of a few cycles, which only the short operations show. Complete protocols go untimed, along with the circuits above the MPC commands. No operation reaches the two-round opening that larger committees use. Taint tracking follows the paths of honest runs and of the listed rejections. No test here covers data-dependent prefetchers, power, faults, transient execution or a neighbouring thread; [note 000002](../../../000002-fast-p521-p384/writeup/A-lifting.md#processors) lists effects on compiled code and where disabling speculative store bypass helps.

## Running

    pip install -r ../../../../tools/ct/requirements.txt
    make -C ../../../../tools/ct/steptaint; make -C ../../../../tools/ct/scan
    bash build.sh target/out native skylake                 # a minute each; any names that rustc takes for target-cpu
    bash run.sh primitives target/out/native target/zen4 --label "Zen 4" --cpus 1,2,3,4   # also gates, rounds, long, signer: 5 to 15 minutes each
    bash run.sh taint target/out/native target/zen4         # also cleared, scan, parties (20 minutes, 8 GB)
    bash run.sh valgrind target/out/skylake target/skylake  # with the Valgrind of tools/ct/valgrind
    PLANTED=1 bash build.sh target/planted native           # the same checks then have to fail
    python3 summary.py target/zen4 ...                      # writes the three tables in results/; without arguments, prints the one above

`../../check.sh timing` runs the timing groups on the processor at hand and fails where an operation differs; `../../check.sh full` runs the checks by steptaint and scan.
