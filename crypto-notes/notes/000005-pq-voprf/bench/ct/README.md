# Tests for leaks

On six of thirteen processors no case shows a dependence of the running time on secrets, though on four of them a few steps are too noisy to settle. The other seven show small differences, largely of kinds that note 000002 [lists by processor](../../../000002-fast-p521-p384/writeup/A-lifting.md#processors); on four of them disabling speculative store bypass (SSBD) removes the differences. The tests detect about 0.4 cycle in a short call, tens of cycles in a step of the protocol and thousands in the longest steps. Apart from Argon2id and one merged comparison, taint tracking finds no branch, address or division that depends on a secret, and on x86-64 no other instruction of variable time. In the 16 scanned cases of the interface, under `Wiping`, no call leaves a secret in registers, on the stack or on the heap; alternate signal stacks are [not cleared](../../writeup/USE.md#erasure).

The tools and their method are those of [tools/ct](../../../../tools/ct/README.md) at the root of the repository. This folder connects them to the cases of [the note's tools/ct](../../tools/ct/src/cases), which Memcheck also runs. The results are in [results/ct](../../results/ct).

## What is tested

A case builds its secrets from the bytes that a tool supplies, calls the code under test and hands on a result ([src/lib.rs](src/lib.rs)).

| cases | code |
|---|---|
| short calls | arithmetic modulo q at both moduli (31 and 48 bits), transforms, Reed–Solomon encoding, projections, packing, arithmetic modulo p, slots, Keccak-f, hashes, Merkle trees, samplers, comparisons, the MAC and base64 of tokens |
| steps | the parts of BlindEvaluate, Evaluate, Finalize, Blind and the two provers between public decisions; the logic of tokens and passwords over a toy OPRF |
| whole calls | the interface of the four suites, refusals, key generation, tokens, passwords and code/bridge; not timed, since restarts and grinding set their time |

[classes.py](classes.py) compares random secrets with zeros, extremes, sparse, short and repeated values, patterns in the limbs of field elements, tags that are wrong from a chosen byte on, and words that resemble pointers. Short calls and steps run in the processor mode that the library's `guarded` sets for secrets (MXCSR = 0x1fbf on x86-64, DIT on aarch64) and under `Wiping`, the allocator that clears freed memory. The system's random bytes are replaced by constants.

## Timing

The table gives the median and the largest detection limit in cycles, by the length of the call; the limit is the shift that the test flags nine times out of ten. The machines are virtual machines on shared hosts ([machines.csv](../../results/ct/machines.csv)), with a constant-rate clock and speculative store bypass enabled unless a row says otherwise. All timed cases run at the best level of vector instructions, the short calls that have a form for AVX2 also without it, and on three processors some in a whole x86-64-v3 build. The rows with SSBD use the option `--ssbd`, which makes the same system call as the library's `ssbd`. They cover all timed cases, and on the three Intel processors also those of the x86-64-v3 build; on Zen 3 and Zen 4 they cover the best level without the eleven longest steps. On the M2 the classes are the default ones of tools/ct; tokens and passwords are excluded. [cells.csv](../../results/ct/cells.csv) has one line per case.

| processor | passed | under 5,000 cycles | to 50,000 | to 1,000,000 | longer |
|---|--:|--:|--:|--:|--:|
| Cascade Lake | 122 of 122 | 0.23, 1.8 | 1.5, 10 | 53, 2,402 | 1,817, 15,480 |
| Ice Lake | 147 of 164 | 0.44, 2.4 | 2.5, 11 | 85, 617 | 3,723, 9,263 |
| Ice Lake, SSBD | 164 of 164 | 0.32, 1.7 | 1.2, 11 | 32, 1,044 | 1,435, 4,689 |
| Sapphire Rapids | 118 of 122 | 0.34, 3 | 1.5, 16 | 66, 474 | 3,636, 9,534 |
| Emerald Rapids | 109 of 122 | 0.39, 1.4 | 1.2, 9.5 | 73, 369 | 3,689, 8,565 |
| Emerald Rapids, SSBD | 164 of 164 | 0.32, 1.1 | 0.78, 6.3 | 50, 373 | 2,864, 8,580 |
| Granite Rapids | 154 of 165 | 0.44, 2 | 1.8, 9.9 | 215, 763 | 2,481, 14,030 |
| Granite Rapids, SSBD | 164 of 164 | 0.41, 1.9 | 1.4, 5.5 | 76, 6,105 | 1,806, 4,059 |
| Zen 2 | 118 of 118 | 0.4, 1.6 | 0.82, 9.3 | 51, 1,475 | 5,166, 29,990 |
| Zen 3 | 105 of 118 | 0.41, 1.5 | 0.83, 5.3 | 173, 3,296 | 4,088, 34,590 |
| Zen 3, SSBD | 63 of 80 | 0.34, 1.5 | 1.1, 8.6 | 46, 2,364 |  |
| Zen 4 | 143 of 165 | 0.4, 1.5 | 0.6, 5.8 | 50, 545 | 2,140, 21,490 |
| Zen 4, SSBD | 67 of 84 | 0.38, 1.1 | 0.79, 10 | 77, 1,929 |  |
| Zen 5 | 97 of 122 | 0.49, 1.3 | 1.1, 6.3 | 46, 1,973 | 1,560, 3,781 |
| Zen 5, core cycles | 84 of 84 | 0.31, 1.2 | 1.1, 6 | 13, 235 |  |
| Neoverse N1 | 91 of 91 | 0.26, 1.9 | 0.84, 12 | 24, 2,861 | 1,818, 9,000 |
| Neoverse N1, SSBD | 91 of 91 | 0.25, 1.4 | 0.81, 15 | 18, 3,447 | 2,182, 7,453 |
| Neoverse V1 | 89 of 91 | 0.25, 1.4 | 1.2, 7.8 | 41, 311 | 1,719, 7,268 |
| Neoverse V1, SSBD | 91 of 91 | 0.24, 1.4 | 1, 6.7 | 20, 1,083 | 1,585, 3,808 |
| Neoverse V2 | 91 of 91 | 0.25, 1.5 | 1.1, 48 | 30, 351 | 2,409, 10,620 |
| Neoverse V2, SSBD | 91 of 91 | 0.28, 1.4 | 1.1, 55 | 17, 1,261 | 2,433, 6,120 |
| Apple M2 | 77 of 81 | 1.4, 2.7 | 1.7, 4.4 | 14, 407 | 489, 2,591 |

The controls of tools/ct and three planted leaks (an early exit, one branch after a hash and a secret index) are seen on every processor, in separate runs. Of the passes in the table, 396, most of them in steps, lack a limit for the share of late calls or for the scatter among single inputs. A case that is too noisy for the inserted delays to be seen counts as not settled.

### Differences

Each column gives the largest figure in cycles and the largest share of a call: a class of secrets versus random ones, the r.m.s. difference among random secrets, and a single input. The rows with further classes come from runs covering only some classes: pointer-like words, short vectors and equal inputs. [flags.csv](../../results/ct/flags.csv) lists the flagged figures.

| processor | cases that differ | a class | random secrets | one input | not settled |
|---|---|--:|--:|--:|---|
| Cascade Lake, further classes |  |  |  |  | step_commit_v192 |
| Ice Lake | ext_inv_48 ext_mul_48 fp_add fp_inv fp_pow fp_sqr keccak slot_value_31 slot_value_48 step_finalize_p192t step_finalize_v192t step_flat_p192t | 2,224, 0.3% |  | 607, 0.6% | fp_mul |
| Ice Lake, further classes | ext_mul_48 |  |  |  |  |
| Sapphire Rapids |  |  |  |  | step_answer_v192 step_client_v192t step_flat_v192 step_key_p192t |
| Sapphire Rapids, further classes |  |  |  |  | step_answer_v192 step_client_p192t step_key_p192t |
| Emerald Rapids | acc_48 ntt_many_48 shuffle slot_value_31 slot_value_48 zq_add_48 zq_dot_48 zq_mul_31 zq_mul_48 | 15, 0.4% | 4.1, 0.03% | 8.8, 1% | ntt_fwd_31 zq_mul_31 |
| Emerald Rapids, further classes | acc_48 ntt_many_48 rows_48 shuffle slot_value_48 zq_add_48 zq_dot_48 zq_mul_48 | 2.6, 0.4% | 0.65, 0.02% | 10, 2% | zq_centre_48 |
| Emerald Rapids, SSBD, further classes |  |  |  |  | step_client_v192t |
| Granite Rapids | acc_48 ntt_many_48 slot_value_31 zq_add_48 zq_dot_31 zq_dot_48 zq_mul_48 | 23, 0.6% | 1.8, 0.01% | 7.6, 1% |  |
| Granite Rapids, further classes | acc_48 ntt_many_48 zq_add_48 zq_dot_48 zq_mul_48 | 25, 1% |  | 97, 2% |  |
| Zen 2, further classes |  |  |  |  | step_client_p192t step_client_v192t |
| Zen 3 | acc_31 acc_48 fp_pow fp_wide ntt_fwd_48 planes_48 project_48 rs_48 stream zq_centre_48 | 4, 0.03% | 1.8, 0.01% | 10, 0.07% | merkle step_evaluate_v192 |
| Zen 3, further classes |  |  |  |  | step_client_p192t |
| Zen 3, SSBD | acc_31 acc_48 ext_mul_31 fp_fold fp_pow fp_sqr ntt_fwd_31 ntt_fwd_48 ntt_many_31 ntt_many_48 packing_48 planes_48 rows_31 step_client_p192t stream | 1,182, 0.4% | 6.5, 0.05% | 113, 0.4% | ext_inv_31 step_ranges_p192t |
| Zen 4 | fp_mul fp_pow fp_wide merkle ntt_fwd_48 ntt_inv_31 planes_31 planes_48 rows_31 rows_48 rs_48 shuffle stream tok_b64 tok_near zq_add_48 | 4.7, 0.1% | 1.1, 0.05% | 6.7, 0.3% | ntt_inv_31 tok_b64 |
| Zen 4, further classes | shuffle |  | 0.31, 0.005% |  | zq_centre_48 |
| Zen 4, SSBD | fp_fold fp_mul fp_pow fp_wide keccak ntt_fwd_31 ntt_fwd_48 ntt_inv_31 ntt_many_31 ntt_many_48 planes_31 planes_48 rows_31 step_client_p192t stream | 616, 0.2% | 6, 0.04% | 33, 0.2% | packing_48 |
| Zen 5 | ext_inv_31 ext_inv_48 fp_all fp_decode fp_fold fp_inv fp_lanes fp_pow fp_wide gauss ntt_fwd_31 ntt_inv_31 ntt_inv_48 project_48 ring_31 rows_31 slot_lift_31 slot_lift_48 slot_round_31 slot_round_48 slot_value_31 slot_value_48 step_finalize_p192t step_flat_p192t | 91, 0.03% |  |  |  |
| Zen 5, further classes | slot_lift_48 | 0.57, 0.01% |  |  |  |
| Neoverse V1 | slot_value_31 slot_value_48 | 1.9, 0.02% |  |  |  |
| Apple M2 |  |  |  |  | step_evaluate_p192t step_evaluate_v192 step_finalize_b192 step_ranges_v192 |

- *Ice Lake.* Zero, constant and sparse values differ, usually by taking longer. No case differs with SSBD.
- *Emerald Rapids and Granite Rapids.* Pointer-like words of 48 bits are slower, as under a data-dependent prefetcher, which makes random values modulo the 48-bit q differ among themselves. `slot_value` differs likewise among its random words of 48 bits, by up to 4 cycles, and two cases at 31 bits run faster on zeros, by less than 0.3 cycle. No case differs with SSBD.
- *Zen 3 and Zen 4.* The time depends on loaded words, also among random secrets. Compiled code cannot follow note 000002's [rule on loads](../../../000002-fast-p521-p384/writeup/A-lifting.md#rules-on-loads) that avoids this. SSBD enlarges the differences, to up to 0.4% of a call, and `ssbd` leaves it off there.
- *Zen 5.* Constant and sparse values are faster by the clock but not in core cycles, which were counted at the best level.
- *Neoverse V1.* One function is up to 2 cycles slower on one constant value. No case differs with SSBD, here or on N1 and V2.

In use, the class that arises is the zero multiplier of a dummy check slot ([USE.md](../../writeup/USE.md#timing)). The code computes the fraction for its lattice point from 1, and only the last factor, a plain integer, is zero. This step, `step_slot_v192`, shows no difference for a zero multiplier on any of these processors, with limits between 3 and 19 cycles out of 60,000 or more. In its last part alone (`slot_lift_48`), Zen 5's clock shows 0.5 cycle fewer out of 5,800. A dummy also causes one product by zero in the field (two in V192T). `fp_mul` resolves no difference for a zero factor, with limits of 0.2 to 0.7 cycle (about 2 on the M2; not settled in the x86-64-v3 build on Ice Lake), but chains of such products (`fp_pow`, `fp_inv`) differ by some tenths of a cycle per product on Zen 5 (by the clock) and on Ice Lake without SSBD.

[ssbd.csv](../../results/ct/ssbd.csv) has the times of Blind, BlindEvaluate, Evaluate and Finalize in P192T and V192, without and with `ssbd`. It adds up to 6%, and up to 13% to Finalize, of which 1.1 to 1.8 µs are its system calls; the noise is about 1%.

## Taint tracking and what is left behind

These tools run builds in which the marks of code/ct declare values public to the tool ([mark.py](mark.py)). Because a case makes many calls, [src/marks.rs](src/marks.rs) copies the registers and the stack after each call to memory that the scan compares.

| tool | cases | result | planted faults seen |
|---|---|---|---|
| steptaint, x86-64 | 92 timed cases at three levels, AVX-512 included; 28 whole calls in one run each | no report | 8 of 8 |
| Memcheck, aarch64 | 92 timed cases; 29 whole calls on two random inputs each | no report | 7 of 7 |
| scan, x86-64 | 16 cases of the interface at three levels, in five profiles | nothing left | 7 of 7 |
| scan, aarch64 | the same 16 in five profiles | nothing left but one byte of a public challenge | 5 of 5 |

The planted faults are branches, an index and a division for the taint tools, and a missing processor mode for steptaint; for the scan, builds that do not clear the general, vector, AVX-512 or mask registers, the stack or the heap, and a copy in the frame of a call. [accept.txt](accept.txt) lists the accepted exceptions: Argon2id, one merged comparison in desk.rs and, in one profile on aarch64, a digit of a public challenge left on the stack. The scan does not count bytes that equal public ones; it sees the upper parts of SVE registers only after the last call of a case. steptaint omits the passwords and three cases of key generation, which Memcheck runs in the note's tools/ct. The calls of code/bridge are guarded by the case, as code/wasm guards them.

## Floating point and control-flow protection

The release builds of the crates, of the nine examples and of client.wasm have no floating-point arithmetic, apart from the HTTP client that two examples link ([float.txt](float.txt)). Built with landing pads and with the standard library rebuilt, the examples session, privacy_pass and hardening keep the rules of IBT and shadow stacks on x86-64 and of BTI and paired returns on aarch64, followed step by step. They also run with BTI enforced by a processor, and with BTI and pointer authentication under QEMU. In each mode, a build lacking pads is refused.

## Limits

A pass holds for the classes, builds and processors named, with warm caches and only for the calling process. The timed interval includes the copy of a result and the wiping of inputs. Because limits of hundreds or thousands of cycles in the longer steps hide a single branch, the finer evidence comes from the short calls and from taint tracking. The short calls are compiled apart from the callers that may inline them. Power, faults, transient execution and a neighbouring thread are not tested.

## Running

    pip install -r ../../../../tools/ct/requirements.txt
    ./build.sh out release whole marked                # x86-64 or aarch64; whole is for x86-64
    ./time.sh short out/release OUT 1,2,3,4 "Zen 4"    # the groups are listed in time.sh
    ./summary.py collect OUT...                        # results/ct; without arguments, the tables above
    make -C ../../../../tools/ct/scan                  # for scan and faults
    make -C ../../../../tools/ct/steptaint             # x86-64: for step, once and leaks
    make -C ../../../../tools/ct/valgrind              # aarch64: for memcheck and leaks, with the Valgrind of its build.sh on PATH
    ./build.sh out marked+memcheck                     # aarch64: for memcheck and leaks
    ./taint.sh step out/marked                         # also once, memcheck, scan, leaks, faults; build.sh lists the builds
    ./guards.sh float                                  # also landing
