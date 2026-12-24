# Tests for leaks on processors

These tests time the proved binaries of [machine](../../machine/README.md) and calls of the [crates](../../code/README.md) on special secrets versus random ones, with the [shared tools](../../../../tools/ct/README.md), on twelve server cores (the crates also on Apple M2).

- *Binaries.* In the modes set by their calling programs, no complete call of a binary differs (9 of the 826 timings stay undecided); four procedures differ on Zen 5 by up to 1.2 cycles.
- *Crates.* They set no mode. Some of their calls differ on eight of thirteen cores, two thirds of them by under three cycles.
- *Secret words as addresses.* A probe plants addresses in the secret words of a binary. With speculative store bypass enabled, each of eleven cores sometimes uses such a word as an address. With it disabled (SSBD), no call does so on ten of these cores; on Zen 2 most cases persist. Among these cores the calling programs request SSBD only on Ice Lake, Emerald Rapids and Granite Rapids; on the others the operator sets it for the whole process.

Alongside the timing, taint tracking covers the 512-bit code that Valgrind does not run; scans list what calls leave in registers.

| Folder | Code under test | Tools |
|-|-|-|
| [machine](machine) | the binaries of the parties, as whole calls and as single procedures | timing; a probe for secret words used as addresses; floating point and landing pads |
| [crates](crates) | 43 calls of the crates on shares, nonces, keys and coins | timing; taint by single steps and under Valgrind |
| [wide](wide) | the code for AVX-512, VAES and VPCLMULQDQ, whole steps of the engines | taint by single steps; registers after a call |
| [results](results) | a folder for each core ([processors](results/crates-hosts.txt)); [summary.py](summary.py) prints the tables of verdicts below | |

**Verdicts.** The machines are virtual and shared, with a constant-rate clock. Each test compares classes of special secrets with a reference class of random ones. A call *passes* if no class differs and the delays that the tool inserts as a control were seen. It *differs* if a difference recurred in fresh processes, and is *undecided* if the machine was too noisy or if a flag was neither repeated nor cleared. The *limit* is the shift of a class that is found nine times in ten. Undecided calls were rerun, and their runs are merged in the tables, keeping any difference or else the pass with the lowest limit, which replaces a flag only if its limit is as low. Long calls lack a limit for rare late calls, and the longest lack a finer test; the files mark these rows.

## The proved binaries

    bash machine/build.sh BUILD                      # x86-64, ten minutes, 15 GB: links the binaries and records calls
    bash machine/build.sh BUILD link                 # on another machine, with BUILD/calls and BUILD/parts copied
    bash machine/run.sh BUILD OUT GROUP              # parts, sign, sign1, keygen, caller, batch, reshare, long
    bash machine/guards.sh BUILD
    python3 machine/aim.py BUILD CPUS OUT.csv [ssbd] # the probe; up to an hour on four cores
    python3 machine/aim.py join CORE:TRAINING:OUT.csv...   # the stored rows
    python3 machine/stale.py BUILD PROGRAM CALL...   # x86-64, after aim.py; a minute for a million instructions

**Calls.** [record.py](machine/record.py) makes nine honest runs of a committee of five, from the keys through key generation, a batch and signatures to a resharing, storing all calls of one party. A timed call gets the public inputs of the first run. The values it reveals are overwritten with those the first run revealed, which by the theorems makes it take one path on all secrets. The eight entries of the calling program's proved tests that get secrets are recorded in nine runs of its demo ([overhear.c](machine/overhear.c)).

**Procedures.** [capture.c](machine/capture.c) halts a program's calls at the first use of each procedure and saves its arguments across all nine runs. The procedures of quorum-65, one of the four programs, are timed. Afterwards the procedure is called in isolation, which lowers the median limit to roughly one cycle.

**Classes.** The secret bits are taken to be those that differ among the runs; the reference class draws them at random. The classes are the secrets of the first run and of other runs, and these bits all zero, all one, sparse or repeated. In addition, procedures get residues at the end and in the middle of their range. Entire calls also get secret stores of zeros, of ones, of arbitrary bytes and of addresses.

**Controls.** Two calls with no overwriting and a procedure behind a branch on one word have to differ; on every core they do.

**Modes.** Matching the calling programs, x86-64 runs with the vector unit's flags set (MXCSR 0x1FBF), and AArch64 with data-independent timing (DIT) where the core has it. Ice Lake, Emerald Rapids and Granite Rapids run with speculative store bypass disabled (SSBD), as [note 000002 advises](../../../000002-fast-p521-p384/writeup/A-lifting.md#processors). The binaries match [these hashes](results/machine-images.txt).

| Core | Procedures: pass; differ; undecided | Limit, cycles: median; largest | Calls: pass; differ; undecided | Limit, cycles: median; largest |
|-|-|-|-|-|
| Cascade Lake | 112; 0; 0 | 0.88; 2,067 | 71; 0; 3 | 1,864; 124,300 |
| Ice Lake | 112; 0; 0 | 1; 2,661 | 74; 0; 0 | 1,474; 102,400 |
| Sapphire Rapids | 112; 0; 0 | 1.1; 5,472 | 73; 0; 1 | 2,325; 173,200 |
| Emerald Rapids | 112; 0; 0 | 0.75; 5,236 | 74; 0; 0 | 1,860; 107,200 |
| Granite Rapids | 111; 0; 1 | 1.1; 4,997 | 69; 0; 5 | 1,752; 113,200 |
| Zen 2 | 112; 0; 0 | 1; 6,678 | 74; 0; 0 | 2,587; 63,730 |
| Zen 3 | 111; 0; 1 | 1.4; 5,832 | 74; 0; 0 | 2,968; 100,700 |
| Zen 4 | 112; 0; 0 | 0.65; 5,723 | 74; 0; 0 | 601; 25,370 |
| Zen 5 | 108; 4; 0 | 0.76; 5,310 | 74; 0; 0 | 562; 84,940 |
| Neoverse N1 | 112; 0; 0 | 0.86; 1,563 | 43; 0; 0 | 956; 16,070 |
| Neoverse V1 | 112; 0; 0 | 0.72; 1,128 | 43; 0; 0 | 376; 10,090 |
| Neoverse V2 | 112; 0; 0 | 0.63; 2,305 | 74; 0; 0 | 630; 15,680 |

The 112 procedures span 70 to 3.1 million cycles. Each core times the four calls of a signature in all four programs and, for quorum-65, 19 calls of key generation and the eight of the calling program. All but Neoverse N1 and V1 also time its batches, resharing and longer steps. The largest limits belong to calls of 35 to 92 million cycles; limits of calls are about 0.1% of a call in the median and up to 0.55%. The undecided calls are three steps of key generation on Cascade Lake, a step of resharing on Sapphire Rapids and, on Granite Rapids, the longest call of a signature in three programs and two steps of key generation. One procedure each stays undecided on Granite Rapids and Zen 3.

By the constant-rate clock, four procedures on Zen 5 run up to 1.2 cycles in 12,900 faster on small or sparse words. In core cycles all four pass, three of them at a limit above their difference.

**With SSBD on the other cores.** The nine cores that the calling programs leave without SSBD were also timed with it, as [the probe](#secret-words-as-addresses) calls for.

| Core | Procedures: pass; differ; undecided | Limit, cycles: median; largest | Calls: pass; differ; undecided | Limit, cycles: median; largest |
|-|-|-|-|-|
| Cascade Lake | 112; 0; 0 | 0.84; 2,173 | 70; 0; 4 | 1,580; 87,990 |
| Sapphire Rapids | 111; 0; 1 | 1.9; 5,583 | 74; 0; 0 | 1,948; 85,620 |
| Zen 2 | 112; 0; 0 | 1.2; 5,830 | 65; 0; 9 | 2,012; 41,120 |
| Zen 3 | 109; 1; 2 | 1.9; 6,846 | 63; 0; 11 | 2,279; 21,170 |
| Zen 4 | 107; 5; 0 | 0.7; 4,572 | 74; 0; 0 | 2,270; 165,400 |
| Zen 5 | 107; 4; 1 | 0.76; 3,788 | 74; 0; 0 | 513; 31,410 |
| Neoverse N1 | 112; 0; 0 | 1; 1,422 | 43; 0; 0 | 1,007; 10,250 |
| Neoverse V1 | 112; 0; 0 | 0.81; 1,128 | 43; 0; 0 | 459; 9,767 |
| Neoverse V2 | 111; 0; 1 | 0.67; 1,661 | 74; 0; 0 | 295; 16,170 |

Among these 24 undecided calls, 23 run over six million cycles with timings too noisy to judge, including the longest call of a signature on Cascade Lake (three programs) and on Zen 3 (all four); a step of resharing on Zen 2 has an open flag. All 24 pass when SSBD is off.

All ten procedures that differ do so on AMD's cores. Timed by the constant-rate clock, four on Zen 5 run faster on special words, by up to 1.4 cycles in 18,700. One on Zen 3 is 3 cycles in 8,500 faster on small or sparse words. On Zen 4 five vary from input to input, by at most 1.2 cycles r.m.s. and on single inputs by up to 11 cycles in 9,500. Since nine of the ten pass without SSBD, the switch itself appears to bring small differences on these cores, as in [note 000002](../../../000002-fast-p521-p384/writeup/A-lifting.md#processors). We have not traced the causes.

### Loads of words and SSBD

The theorems leave out two measures on x86-64, a rule of the compiler on loads and, on the cores where the calling programs request it, SSBD ([assumptions A3 and A4 on machine code](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller)).

**The rule on loads.** The x86-64 binaries load the 8-byte words of arrays through a vector register, except for tables. Once that rule is removed from the compiler ([hashes](results/machine-direct-images.txt)) and SSBD is left off, 35 timings differ on six cores, in runs covering 106 of the procedures and without the classes of residues ([rows](results/machine-direct-loads.csv)):

- *Emerald Rapids and Granite Rapids.* 15 and 10 procedures that walk over words differ by up to 11 cycles on zeros and by roughly 100 on single inputs; on both, two calls run up to 1.6% longer on stores that hold addresses. This fits the prefetcher that [note 000002](../../../000002-fast-p521-p384/writeup/13-constant-time.md#data-dependent-prefetchers) measures on Granite Rapids.
- *Ice Lake, Zen 3, Zen 4.* On Zen 3, one procedure was faster on zeros by 6 cycles in 9,800, in one of three runs. Three others differ by a tenth of a cycle or less, or in 1% of late calls.
- *Zen 5.* By the constant-rate clock, two procedures run approximately one cycle faster on small words.

Under the rule, again without SSBD, 34 of the 35 pass, and one on Zen 5 still differs. For about a third of them, nearly all under a cycle, the pass does not show that the difference is gone, since the limit lies above it. On Ice Lake, Emerald Rapids and Granite Rapids all 112 procedures and 74 calls pass under the rule without SSBD.

The rule makes some long procedures noisier. [Timed alternately](results/machine-in-turn.csv) with and without it, and without SSBD, two procedures dominated by hashing scatter about equally on Ice Lake, whereas on Sapphire Rapids and Emerald Rapids they scatter up to twice as widely under the rule. Under the rule these runs stay undecided there and on Granite Rapids; the passes without SSBD come from later or longer runs.

**SSBD.** The rule does not replace SSBD, as the next section shows. SSBD lengthens a batch at 17 of 25 by 9% for Moulin on a quorum and 19% for chained Moulin on Ice Lake, by 14% and 28% on Granite Rapids, key generation by 10 to 19% and an online phase by about 1% ([replays](results/machine-ssbd-cost.txt)).

### Secret words as addresses

[aim.c](machine/aim.c) adapts the [pointer probe of note 000002](../../../000002-fast-p521-p384/bench/ct/README.md#the-pointer-probe). It sets each secret word to the address of one cache line that it owns, flushes that line, makes the call and times a load, either from this line or from a second line whose address no word holds. A *run* is a group of between 8 and 64 pairs of calls, and a run *touches* the line if the line is cached after any of them. *Trained* runs first train the prefetcher of Emerald Rapids and Granite Rapids for 16 code offsets and one stride. The probe covers 79 calls (most of those of quorum-65, the eight of its calling program and the calls of a signature in the other programs) and the 445 procedures captured in the four programs. Untrained rows use `STRIDES=0 ROUNDS=4`; trained rows use `STRIDES='8 16 -16 64 -48 2048'`, plus, under SSBD on Emerald Rapids and Granite Rapids, `-8 24 32 -24 128 48 -32 256 -64 1024`. The table counts the runs of calls that touch the line and, in brackets, the calls among the 79 ([rows](results/machine-aim.csv)).

| Core | No SSBD, of 20,224 runs | SSBD, of 20,224 | Trained, no SSBD, of 30,336 | Trained, SSBD |
|-|-|-|-|-|
| Cascade Lake | 21 (3) | 0 | 18 (3) | 0 of 30,336 |
| Ice Lake | 8 (4) | 0 | 13 (6) | 0 of 30,336 |
| Sapphire Rapids | 113 (7) | 0 | 112 (10) | 0 of 30,336 |
| Emerald Rapids | 157 (10) | 0 | 489 (31) | 0 of 80,896 |
| Granite Rapids | 235 (10) | 0 | 541 (30) | 0 of 80,896 |
| Zen 2 | 23 (9) | 16 (5) |  |  |
| Zen 3 | 68 (10) | 0 |  |  |
| Zen 4 | 564 (16) | 0 |  |  |
| Zen 5 | 65 (7) | 0 |  |  |
| Neoverse V1 | 842 (11) | 0 |  |  |
| Neoverse V2 | 1,389 (20) | 0 |  |  |

None of these runs has the second line cached, apart from 72 on Neoverse V2 without SSBD, a core that fetches it after the first. A control that loads the line directly is seen in every run; on Neoverse V2 it also brings the second line. Noise on a shared host can fill the second line, and a set of runs in which this happens often is repeated.

**Store bypass.** Without SSBD and without training, calls touch the line on each of these cores; SSBD ends this on all of them except Zen 2. We traced one case. In the call `begin` of chained-44, `j_form1` stores a pointer in a word of the next frame that still holds a secret word; roughly 40 instructions later `j_otags` loads it and reads through it. On Sapphire Rapids 110 of 2,048 runs touch the line; none does with `lfence` at the entry of `j_otags`, or under SSBD ([rows](results/machine-aim-fence.csv)). [stale.py](machine/stale.py) lists such store–load pairs by stepping a call on two secrets, finding between 9 and 45 in each of 24 calls on x86-64, of which 3 to 20 reach an address and the others a comparison ([list](results/machine-stale.txt), an upper count; the longest call of a signature is not among the 24). [Note 000002](../../../000002-fast-p521-p384/writeup/13-constant-time.md#old-words-in-slots-and-registers) has such pairs in its own code.

**The prefetcher.** Once trained, it follows a control load in 44 runs of 48 processes on Emerald Rapids and in 39 on Granite Rapids. Without SSBD it then reaches secret words also in single procedures, 145 and 68 of the 445, over six strides; otherwise at most two runs of procedures touch the line on a core. On Cascade Lake, Ice Lake and Sapphire Rapids it follows the control in no process.

**Under SSBD** no call touches the line on ten of the cores, whether trained (at 16 strides on Emerald Rapids and Granite Rapids, six on the other three) or not; on Zen 4, one run of a procedure does. The result covers these cores at these counts; on Ice Lake the count without SSBD is also small. There a variant of the probe, one that trains through indirect calls, gave hits in five calls under SSBD, a result we have not traced. Since the count on Zen 2 barely falls, a different kind of transient execution is probably involved there, as with [words left in registers](../../../000002-fast-p521-p384/writeup/13-constant-time.md#old-words-in-slots-and-registers); this too remains untraced.

**Limits.** The probe shows that a planted word is used as an address; it does not show that an observer learns it. Although real words seldom name a mapped line, a core may translate them, and the probe does not count translations. Planted words also pass through copies made by the probe, so single hits need not come from the binary, and there is no check that a call keeps its path on them. The probe does not detect words computed from secrets, old words used as an index, a length or a condition, or lines that a long call evicts again. A guest cannot see whether its host has disabled a prefetcher. Neoverse N1's counter is too coarse for the probe. The probe is not run on the crates or on the printed C and Rust.

### Other checks and gaps

[guards.sh](machine/guards.sh) finds no floating point in the twelve binaries per architecture and landing pads at all their entries. The recorded calls, whose [commits](../../machine/LANG.md#entries-and-events) to the store succeed, run without fault under landing pads and a shadow stack (229 on [x86-64](results/guards-x86-64.txt), 81 on [AArch64](results/guards-aarch64.txt)).

**Not timed:** 19 of the 73 calls of quorum-65, which touch over 1.3 MB of the secret store or run long, including most steps of a batch; around 340 procedures that take all of a store or over 128 kB, or whose first use is on public data; calls that refuse, the entries for ending runs and for disputes, the assembly of signatures, the coordinator and the C text of the calling program. Both an argument that is public at the first use of a procedure and bits that are equal in all nine runs stay fixed.

## The crates

    bash crates/run.sh build OUT [TARGET [CPU]]      # with the toolchain and flags of code/; CPU such as x86-64-v3 (AVX2)
    bash crates/run.sh time OUT [--ssbd]
    bash crates/run.sh taint OUT [CPU]               # on AArch64 with the Valgrind of tools/ct/valgrind on the path
    bash wide/run.sh build|taint|registers OUT CPU

**Timing.** The 43 calls cover the arithmetic, hashes, samplers and signing of mldsa, the samplers of gauss, the products of clmul, ML-KEM, the parts of Rime, Nilas, Glaze, Moulin and Gyre that take shares and nonces, and three steps of Nilas. Each input has a range; [the classes](crates/classes.py) take its ends, zero, small, sparse, equal and fixed values. Signing varies the key under one fixed mask, and the last step of Nilas varies the keys but draws its nonces at random in every class. As controls, two planted leaks differ on each core, as they must; three simple loops show the processor's contribution.

The thirteenth core is an Apple M2 under a virtual macOS. On Zen 5 the tool's leak-free control also differs by the constant-rate clock. Two steps of Nilas and the transforms of Moulin were not timed for x86-64-v3 on Cascade Lake and Zen 3.

| Core | Default build: pass; differ; undecided | Limit, cycles: median; largest | x86-64-v3 | Limit, cycles: median; largest |
|-|-|-|-|-|
| Cascade Lake | 42; 0; 1 | 4.9; 2,502 | 40; 0; 0 | 2.8; 921 |
| Ice Lake | 36; 3; 4 | 6; 7,397 | 39; 3; 1 | 3.1; 4,039 |
| Sapphire Rapids | 42; 0; 1 | 2.2; 8,656 | 42; 0; 1 | 2.5; 7,024 |
| Emerald Rapids | 39; 3; 1 | 3.2; 18,450 | 39; 2; 2 | 2.1; 5,444 |
| Granite Rapids | 39; 3; 1 | 2.8; 17,940 | 39; 1; 3 | 3.2; 2,995 |
| Zen 2 | 43; 0; 0 | 3; 5,199 | 42; 0; 1 | 2.2; 4,955 |
| Zen 3 | 32; 6; 5 | 1.4; 6,611 | 37; 1; 2 | 2; 895 |
| Zen 4 | 36; 6; 1 | 1.5; 5,362 | 38; 4; 1 | 1.4; 4,440 |
| Zen 5 | 30; 12; 1 | 1.6; 10,860 | 28; 13; 2 | 1.5; 2,310 |
| Neoverse N1 | 43; 0; 0 | 2.7; 2,389 |  |  |
| Neoverse V1 | 42; 0; 1 | 3.6; 1,675 |  |  |
| Neoverse V2 | 41; 1; 1 | 2.4; 2,461 |  |  |
| Apple M2 | 37; 1; 5 | 3; 128 |  |  |

[One file](results/crates-differences.csv) lists the calls that differ, with their runs under other settings, among them SSBD. Since taint tracking (below) finds in them no branch or address that varies with the secrets, the causes lie elsewhere; they are not traced.

| Core | Calls that differ, both builds | Largest difference of a class, cycles | With SSBD |
|-|-|-|-|
| Ice Lake | 6 | 88 of 30,450 (172 on one input): products in software on zeros; others up to 5 | all pass |
| Emerald Rapids, Granite Rapids | 5; 4 | 1.4 of 2,250 | all pass |
| Zen 3 | 7 | 2.9 of 10,800: the response of Nilas | 6 pass; KMAC differs in the share of early calls |
| Zen 4 | 10 | 53 r.m.s. of 380,000 and 45 of 337,000: samplers of gauss | 5 pass, both samplers among them; 5 differ, by up to 2.5 r.m.s. of 44,900 in the expansion of masks |
| Zen 5 | 25 | 84 r.m.s. of 1.5 million; about $`10^{-4}`$ of a call, as in the plain loops | 4 tried, 4 differ; all 25 pass in core cycles |
| Neoverse V2 | 1 | 32 of 59,000: Rime's test on a zero nonce | passes; Arm's mode DIT does not remove it |
| Apple M2 | 1 | 4 of 34,800 | not tried |

In 6 of the 27 passes with SSBD the limit exceeds the difference that it is meant to remove. A program that uses the crates can [set SSBD](../../code/common/ct/README.md) for itself.

**Taint.** Single steps on x86-64 ([default](results/steptaint-crates.txt), [v3](results/steptaint-crates-v3.txt)) and [Valgrind on AArch64](results/valgrind-crates.txt) follow 40 of these calls; [ct.sh](../../code/README.md#what-does-verified-mean-here) handles the steps of Nilas. They accept [public verdicts](crates/accept-taint.txt) in signing and in Glaze's pad, and the checks of overflow and bounds that [no call fails](crates/panics.py), which depend on secrets in 11 calls. This list also accepts vector products outside the mode below. Otherwise they report nothing; on x86-64 each call runs one path on its three secrets. Valgrind does not run Arm's SHA-3 instructions, which the outside crate under ML-KEM chooses at run time; that form of Keccak has no taint test.

In the default build and in v3, code for 512-bit registers touches secrets in two places, both chosen at run time: the lists of clmul and the AES streams of seed-engine. A build for x86-64-v4 (AVX-512) has such code throughout. [wide](wide) steps 30 operations, up to entire batches, in builds for [x86-64](results/ice-lake/wide-taint.txt), [v3](results/sapphire-rapids/wide-taint-v3.txt) and [v4](results/emerald-rapids/wide-taint-v4.txt). It [accepts](wide/accept.txt) the public matrix of ML-KEM and, only in v4, six subtractions under a secret mask on an aligned slot of the stack and two loads under a constant mask. These runs start with the control register MXCSR at 0x1FBF, which the crates do not set although they multiply secrets in vector registers.

**Left behind.** The crates do not clear registers. After a party's step, up to 240 bytes of secrets remain in the vector registers visible to Valgrind on x86-64, and 384 on AArch64. Dead stack frames keep up to 480 bytes (1,128 in Rime). [The runs](../../code/common/ct/README.md) list both crate by crate, on x86-64 without frazil; these figures exclude the yardsticks. On an AVX-512 core an operation of wide leaves up to 1,136 bytes in vector registers ([scan](results/sapphire-rapids/wide-registers.txt)).

**Not covered:** timing of the engines, of the proofs of Glaze, of Graupel and of the steps of other designs; single steps of the engine's checks modulo $`2^n`$, of its large, firm, sealed and locked forms and of 256-bit AES.

## Limitations

A pass holds for the classes tried, the core, the build and warm caches. The tests observe only their process; they say nothing about a neighbour probing caches or ports, or about power.
