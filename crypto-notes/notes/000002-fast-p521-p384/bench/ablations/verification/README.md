# Forms of verification

These programs time the methods of [chapter 8](../../../writeup/08-verification.md) of [this note](../../../README.md) on P-384 and P-521. The methods are the [further calls](../../../code/small/C.md#further-calls) of our C implementation, on ordinary and on chosen inputs, and two experiments with forms that no call has: [one chain of doublings](#one-chain-of-doublings) and [square roots that leave carries out](#square-roots). The programs are part of the [ablations](../README.md).

- [Per-key tables](../../../writeup/08-verification.md#per-key-tables) and batches of 64 make a verification three to five times as fast, and five stored multiples of the key make it up to twice as fast.
- One stored multiple and [half-size scalars](../../../writeup/08-verification.md#half-size-scalars) speed a verification up by about a tenth at most, and a [guessed parity](../../../writeup/08-verification.md#half-size-scalars-for-ecdsa) of $R$, which brings them to ECDSA, slows it down. The ordinary call already avoids a long chain of additions, and on some cores it runs as a [routine](../../../code/small/MACHINE.md#routines), a whole scalar multiplication in assembly. On a chain of doublings, a stored multiple and half-size scalars gain a factor of 1.4 to 1.55, and the guessed parity gains 1.2 to 1.4.
- Chosen inputs slow an ECDSA verification by a factor of up to 3.9, and they slow calls with per-key tables and batches by a factor of up to 13.

| program | results | ranges |
|---|---|---|
| [further.c](further.c), [chosen.c](chosen.c), [inputs.h](inputs.h) | further.csv, chosen.csv, thirteen cores | [ranges.txt](ranges.txt), by [ranges.py](ranges.py) |
| [chains.c](chains.c), [chain.h](chain.h) | chains.csv, six cores | [chains.txt](chains.txt), by [chains.py](chains.py) |
| [roots.c](roots.c) | roots.csv, six cores | [roots.txt](roots.txt), by [roots.py](roots.py) |
| [time.c](../../../examples/schnorr/time.c) of the [example Schnorr scheme](../../../examples/schnorr/README.md) | schnorr.csv, six cores | on its page |

    CORES="2 4 6" JOBS=3 PROCESSES=6 sh run.sh my-machine   # Linux; minutes; writes ../results/my-machine/
    python3 ranges.py > ranges.txt; python3 chains.py > chains.txt; python3 roots.py > roots.txt
    sh faults.sh   # wrong changes to the two experiments, which their tests have to notice

Each program first tests its forms, then times them alternately ([turns.h](../turns.h)) in blocks of 3 ms on changing inputs, back to back, and stops at a wrong result. It does this under the CPU feature word that `fastp_cpu` detects, the *detected word*, under which routines may run, and also without routines in each [backend](../../../code/small/MACHINE.md#backends) of the processor ([race.h](race.h)). A row is the median of six processes. The quotients are ratios of times on the Intel cores, whose clock follows the code, and ratios of cycles on the other cores, since the cores of one host can run at different clocks.

On Zen 3 the clocks do differ, and there the columns ns, ratio and spread vary by tens of per cent. Single processes vary as much on Sapphire Rapids and Granite Rapids, and in the rows with 256 keys. Seven calls are timed for both further.csv and chosen.csv, and their quotients agree to within 1.2% on ten cores and to within 3.5 to 4.3% on Zen 2, Sapphire Rapids and Granite Rapids.

## Further calls

Entries are for P-384 / P-521 under the detected word. The first column is the time of `fastp_verify`, in microseconds at the clock speeds that the hosts had during the runs. The last two columns give the time of the slowest chosen input divided by the time of an ordinary input, the first of them without per-key tables and the second with them. The six columns in between give speeds relative to `fastp_verify`:

- *tables*: with the tables of one key;
- *five multiples*, *one multiple*: with [stored multiples](../../../writeup/08-verification.md#a-precomputed-multiple-of-the-key) of the key (the files also count the key, so there the rows are named *6 multiples* and *2 multiples*, respectively);
- *claim*: a claim $[s]G=R+[h]A$ with $A$ and $R$ in full, checked with half-size scalars, which also needs no inversion of $s$ (1 to 4% of a verification);
- *even parity*: `fastp_verify_even` on signatures whose $R$ has the even $y$ that it guesses;
- *batch of 64*: one claim in a batch of 64 under distinct keys.

| | µs | tables | five multiples | one multiple | claim | even parity | batch of 64 | slowest | slowest, tables |
|---|---|---|---|---|---|---|---|---|---|
| [Cascade Lake](../results/cascade-lake/further.csv) | 99 / 172 | 3.31 / 3.50 | 1.45 / 1.71 | 0.87 / 0.98 | 0.86 / 0.97 | 0.77 / 0.86 | 3.23 / 3.64 | 3.1 / 2.9 | 10.1 / 10.1 |
| [Ice Lake](../results/ice-lake/further.csv) | 39 / 65 | 4.04 / 4.32 | 1.58 / 1.69 | 1.07 / 1.08 | 1.04 / 1.06 | 0.75 / 0.79 | 3.80 / 4.21 | 1.6 / 1.7 | 6.7 / 7.1 |
| [Sapphire Rapids](../results/sapphire-rapids/further.csv) | 51 / 75 | 4.81 / 4.13 | 1.53 / 1.56 | 0.97 / 0.95 | 0.94 / 0.93 | 0.68 / 0.70 | 3.73 / 3.90 | 2.8 / 3.0 | 13.4 / 11.9 |
| [Emerald Rapids](../results/emerald-rapids/further.csv) | 43 / 67 | 4.60 / 3.87 | 1.66 / 1.65 | 1.08 / 1.04 | 1.05 / 1.00 | 0.75 / 0.75 | 4.56 / 4.81 | 1.6 / 2.8 | 7.3 / 10.6 |
| [Granite Rapids](../results/granite-rapids/further.csv) | 35 / 54 | 4.51 / 4.74 | 1.67 / 1.66 | 1.08 / 1.04 | 1.05 / 1.01 | 0.75 / 0.75 | 4.66 / 4.71 | 1.6 / 2.8 | 7.3 / 12.5 |
| [Zen 2](../results/zen-2/further.csv) | 72 / 129 | 2.74 / 4.16 | 0.98 / 1.54 | 0.64 / 0.93 | 0.64 / 0.93 | 0.48 / 0.74 | 2.86 / 4.22 | 3.9 / 3.0 | 10.2 / 12.1 |
| [Zen 3](../results/zen-3/further.csv) | 72 / 113 | 3.21 / 4.04 | 1.16 / 1.45 | 0.75 / 0.88 | 0.74 / 0.87 | 0.55 / 0.70 | 3.26 / 4.12 | 3.5 / 3.1 | 10.8 / 12.2 |
| [Zen 4](../results/zen-4/further.csv) | 33 / 55 | 4.30 / 4.63 | 1.62 / 1.79 | 1.08 / 1.09 | 1.05 / 1.07 | 0.75 / 0.79 | 3.99 / 4.45 | 1.6 / 1.6 | 6.9 / 7.4 |
| [Zen 5](../results/zen-5/further.csv) | 21 / 33 | 4.69 / 4.77 | 1.53 / 1.69 | 1.07 / 1.09 | 1.04 / 1.05 | 0.69 / 0.68 | 4.58 / 4.76 | 1.6 / 1.6 | 7.5 / 7.5 |
| [Neoverse N1](../results/neoverse-n1/further.csv) | 188 / 233 | 4.60 / 3.92 | 1.83 / 1.86 | 1.10 / 1.10 | 1.09 / 1.09 | 0.88 / 0.95 | 4.34 / 4.05 | 1.7 / 1.7 | 7.4 / 6.5 |
| [Neoverse V1](../results/neoverse-v1/further.csv) | 103 / 150 | 3.93 / 3.91 | 1.66 / 1.69 | 1.08 / 1.08 | 1.08 / 1.08 | 0.92 / 0.93 | 4.02 / 4.07 | 1.7 / 1.8 | 6.7 / 6.7 |
| [Neoverse V2](../results/neoverse-v2/further.csv) | 74 / 117 | 4.32 / 4.41 | 1.78 / 1.99 | 0.99 / 1.11 | 0.99 / 1.10 | 0.80 / 0.88 | 4.11 / 4.59 | 2.8 / 1.6 | 11.9 / 7.0 |
| [Neoverse N3](../results/neoverse-n3/further.csv) | 89 / 117 | 4.30 / 3.33 | 1.76 / 1.49 | 1.09 / 0.93 | 1.09 / 0.92 | 0.85 / 0.72 | 4.04 / 3.45 | 1.7 / 3.0 | 7.0 / 9.9 |

The further calls are bytecode and call no routine, so wherever routines carry out the verification they gain less, or are slower than `fastp_verify`. Routines verify for both curves on Cascade Lake, Sapphire Rapids, Zen 2 and Zen 3, for P-521 on Emerald Rapids, Granite Rapids and Neoverse N3, and for P-384 on Neoverse V2. Without routines and across all backends, one multiple gives 1.07 to 1.12, two multiples (*3 multiples* in the files) give 1.16 to 1.27, five give 1.54 to 2.11, a claim gives 1.04 to 1.12 and even parity gives 0.68 to 1.02. The figures below are ranges over the thirteen cores under the detected word, unless a paragraph says otherwise.

**Stored data.** With the tables of 256 keys in turn, which exceed the second-level cache, the speed is 2.4 to 4.6 instead of 2.7 to 4.8. Making the tables costs as much time as 5.0 to 7.5 verifications, and this time is recovered after 6.5 to 12 verifications.

**Stages of a claim.** A claim is checked by a comb whose teeth are multiples of $A$ and $R$. Across all backends, the doublings for the teeth take 38 to 49% of the time, the table takes 8 to 13%, the lattice reduction and its check take 0.5 to 5%, and the sum and the comparison take 38 to 48%.

**Roots.** One square root computed by `fastp_decompress` takes 0.11 to 0.49 of the time of a verification. A pair of roots takes about as long as one root in ifma and avx2, about 1.5 times as long in ifma128, and twice as long in the other backends. In a group of sixteen, a root is 1.2 to 11 times quicker than a root computed singly. With a pair of roots added, a claim runs at 0.48 to 0.86 of the speed of `fastp_verify`.

**Batches.** A batch is quicker than single claims from three claims on. Relative to a claim in a batch, a single claim takes 1.4 to 1.7 times as long with batches of four, 2.7 to 3.2 times as long with batches of 16, 3.6 to 4.8 times as long with batches of 64, and 4.0 to 5.2 times as long with batches of 83, the largest group that the call checks with one equation. The time per claim rises whenever a new [table of seven points](../../../writeup/08-verification.md#batch-verification) begins, as it does from six claims to seven. Under one key a batch of 64 runs at 5.6 to 10.6 times the speed of `fastp_verify`.

**Calls on eight.** For keys, a single call takes 0.76 to 1.33 times as long as one of eight calls that share their inversions, and for signatures 0.82 to 1.27 times as long. Without routines, the ratios are 1.03 to 1.35 for keys and 1.02 to 1.33 for signatures.

## Chosen inputs

The table states the time of a chosen input as a multiple of the time of an ordinary input to the same call, and the last row of each call is the slowest input that we know for it. The figures are not upper bounds. Most inputs are explained in [verification-cases](../../../writeup/arguments/verification-cases/README.md#slow-inputs), and their paths are [counted](../../../writeup/arguments/verification-counts/README.md#slow-paths) for the portable backend.

| call | input | detected | without routines |
|---|---|---|---|
| verification | sum at infinity | 1.3 to 3.4 | 1.3 to 1.5 |
|  | equal multiples | 1.0 to 2.7 | 1.0 to 1.1 |
|  | every path | 1.6 to 3.9 | 1.6 to 1.8 |
| per-key tables | sum at infinity | 6.5 to 13 | 6.5 to 8.6 |
| one stored multiple | sum at infinity | 2.5 to 3.6 | 2.5 to 2.6 |
|  | every path | 2.7 to 3.9 | 2.7 to 3.0 |
| five stored multiples | sum at infinity | 3.1 to 5.5 | 3.1 to 3.9 |
|  | every path | 3.5 to 5.9 | 3.5 to 4.5 |
| even parity | odd $y$, or a false signature | 1.5 to 2.0 | 1.7 to 2.0 |
|  | every path | 2.1 to 3.5 | 2.1 to 2.8 |
| claim | $R=\pm A$ | 2.0 to 2.1 | 2.0 to 2.2 |
|  | $R=A$ and $[s]G=[-h]A$ | 2.25 to 2.4 | 2.25 to 2.5 |
| batch of 64 | one claim twice | 4.7 to 5.8 | 4.4 to 6.1 |
|  | the same, and every claim slow | 9.2 to 12 | 9.2 to 13 |

A call is *inconclusive* when its fast path cannot decide, for example after a failed incomplete addition, and a slower path has to decide. Where routines run, such a call spends the time of the routines, then the time of the comb, and then the time of the complete path, which computes the multiples of $G$ and of the key separately and adds them. *Equal multiples* has $[e/s]G=[r/s]A$. *Every path* is a valid signature with odd $y$ under a key made for it: a column of $G$ meets a column of the key, and the two multiples are equal. A *slow* claim has $R=A$ and $h=-1/2$, so that the complete path has to double.

With per-key tables, the slowest input takes as long as 1.6 to 3.7 ordinary verifications without tables. A false signature or claim that is not chosen further takes the ordinary time in verification, in claims and in batches. The test of chosen.c makes sure that the comb of `fastp_verify`, the claim and the batch are inconclusive on the inputs meant for them and on no other inputs, and that for a chosen challenge on each curve the lattice reduction yields no short pair. For the other paths, the times show this.

## One chain of doublings

The C and Rust implementations verify with a [run-time comb](../../../writeup/04-variable-base.md#one-sign-per-base) or with routines. The classical form is one chain of doublings and mixed additions, and several methods of [chapter 8](../../../writeup/08-verification.md) aim to shorten it. [chain.h](chain.h) runs that form on the [bytecode interpreter](../../../code/small/MACHINE.md#bytecode-programs), and [chains.c](chains.c) tests and times it. On the chain, either one stored multiple of the key or half-size scalars speed up a verification by a factor of 1.4 to 1.55. In the comb they save a fifth of the doublings for the teeth but no column step, and there the factor is about 1.1. The comb starts from a lower time: it takes 0.27 to 0.98 of the time of the full chain, which has no handler for its doublings.

Each entry is a quotient of times without routines, over both curves on Cascade Lake, Ice Lake, Granite Rapids, Zen 3, Zen 4 and Neoverse V2 ([chains.txt](chains.txt)). Unless a row says otherwise, the multiple of $G$ comes from its comb and not from the chain.

| time of | over | portable | mulx, words | neon, sve | avx2, ifma128, ifma |
|---|---|---|---|---|---|
| chain | chain with $G$ on it | 0.95 to 0.98 | 0.94 to 0.95 | 0.93 to 0.95 | 0.89 to 0.93 |
| chain in constant time | chain | 1.09 to 1.15 | 1.07 to 1.10 | 1.07 to 1.09 | 1.04 to 1.08 |
| `fastp_verify` | chain | 0.85 to 0.98 | 0.68 to 0.81 | 0.65 to 0.79 | 0.27 to 0.47 |
| chain | with a stored multiple | 1.41 to 1.43 | 1.41 to 1.48 | 1.44 to 1.47 | 1.48 to 1.55 |
| chain | claim by half-size scalars | 1.41 to 1.45 | 1.40 to 1.47 | 1.43 to 1.46 | 1.47 to 1.54 |
| chain | ECDSA with even parity, root included | 1.25 to 1.29 | 1.25 to 1.27 | 1.18 to 1.27 | 1.20 to 1.37 |
| digits at fixed positions | sliding windows, half size | 0.99 to 1.03 | 0.99 to 1.03 | 0.97 to 1.02 | 0.92 to 0.97 |
| third-size scalars | half-size scalars | 0.84 to 0.87 | 0.85 to 0.87 | 0.85 to 0.87 | 0.84 to 0.86 |
| claim by half-size scalars | `fastp_check_claim` | 0.79 to 0.91 | 0.96 to 1.12 | 0.97 to 1.16 | 1.52 to 2.59 |
| ECDSA with even parity | `fastp_verify` | 0.80 to 0.92 | 0.98 to 1.17 | 0.99 to 1.27 | 1.68 to 2.85 |

The last two rows compare the designs. The half-length chain is quicker than the comb in the portable backend, about equal to it or somewhat slower in general registers and on Arm, and slower in lanes, where working on one point at a time leaves the lanes half empty and each sum is a separate instruction.

**The chain.** Doublings are [dbl-tangent-uvf-4m3s](../../../formulas/catalogue/doubling/dbl-tangent-uvf-4m3s.formula), and additions are [madd-tangent-neg-7m4s](../../../formulas/catalogue/addition/madd-tangent-neg-7m4s.formula) with a multiplication for $Z$. Both formulas negate the point, and the signs of the entries follow. Tables of odd multiples come from [co-Z additions](../../../writeup/03-addition.md#tables-of-odd-multiples) and remain over a common denominator. A failed addition leaves that denominator or $Z$ zero, and `fastp_verify` or `fastp_check_claim` decides.

**Steps.** An untrusted recoder slides windows from the low end: windows of six bits for points given in the call (16 entries), and of nine bits for $G$ and $[2^h]G$ (128 entries, $h=192$ or $261$). It lists the steps, each with a position, a table, an index and a sign. The check is the one in [Steps.lean](../../../proofs/NistP/Protocol/Steps.lean): positions never decrease, each index is within its table, and the digits add up to the scalars. The bytecode is then written from the list. Recoding and checking take 1 to 2% of the time of a claim.

**Forms.**

- *Stored multiple*: $A$ and $[2^h]A$.
- *Half size*: $A$ and $R$, after the lattice reduction of [public.h](../../../code/small/c/public.h), whose result is checked by one multiplication. When $G$ is on the chain, the sum should vanish, and a [comparison with the negative of the last point](../../../formulas/catalogue/public/test-opposite.formula) replaces the last addition. When the comb of $G$ is used, the sum is compared with $A$, $R$ or $G$.
- *Fixed positions*: an odd digit of each scalar at every fifth position. The 39 or 53 columns are summed over one denominator before the chain, and the program is fixed.
- *Third size*: $A$, $R$ and the stored $[2^{128}]A$ or $[2^{174}]A$, with tables of eight entries.
- *Constant time*: six-bit windows at fixed positions, a table of 32 entries read by scans, and the comb of $G$ for secret scalars. It is meant for timing: its last additions are incomplete. The complete call, which uses combs, is in [double-base](../double-base/README.md).

**Tests.** `chains test` runs each form on the ECDSA vectors of [testdata](../../../code/small/testdata/README.md), and [follow.h](../../../code/small/tests/follow.h) checks the interpreter's bounds on every program. The four forms with short scalars are also compared with `fastp_check_claim` on up to 1,200 true and false claims with related points, and are run on claims aimed at the last comparison. No proof covers this code.

**Controls.** In each form that has the check, faults are planted in the parts that are not trusted: two steps swapped, an index beyond its table, a wrong digit, a wrong short pair, too many steps, and pairs that are too long or both even. Each fault must leave 64 calls of 64 inconclusive, and for each of the first four faults, with its check removed, all 64 true inputs have to be refused. If the test of the denominator is removed, the forms for ECDSA refuse true signatures, and where the sum should vanish, a false claim passes. As [faults.sh](faults.sh) shows, the test notices seven wrong changes to chain.h.

**Limits.** The tables of chain.h take 187 multiplications for 16 entries and 379 for 32, including the test that the point is on the curve and the common denominator (`chains test` prints the counts), while [levels](../../../writeup/03-addition.md#tables-of-odd-multiples) take 119 and 215 respectively. By this count the row on constant time is about 0.02 too high. The claims contain $R$ in full and no hash, and unlike ECDSA they need no inversion modulo $n$, which costs 1 to 4% of a verification. A routine in general registers would remove the cost of bytecode from the chain; these timings do not show that saving. Between processes, times scatter by up to 11% on Granite Rapids and by up to 37% on Zen 3, where cycles are quoted.

## Square roots

[roots.c](roots.c) decompresses points with squarings that drop rare carries ([chapter 8](../../../writeup/08-verification.md#fast-path-and-complete-path)). It accepts a root if $y^2=f(x)$, refuses the point if $y^2=-f(x)$, and otherwise calls `fastp_decompress`, whose carries are exact. On P-384, dropping these carries shortens a squaring by 12 to 18%, or by 11 to 30% when two squarings run side by side. An exact form with branches gains 8 to 18% on one squaring and 4 to 23% on two side by side. For one root, this exact form is as fast as the lossy form on every core except Granite Rapids. On P-521, using ten limbs instead of eleven shortens a squaring by 16 to 27%; in [a second program](../methods/roots.c), it shortens a squaring in four lanes by 5 to 19%. Neither is enough for a guessed parity to save time overall.

The squarings are compiled C (clang 18), with the instructions in the order that the compiler chose, and `fastp_decompress`, the *further call* of the table, is bytecode. One, two, four or eight roots are each set against the further call on as many points. Rows that compare with the further call should therefore be read together with the rows for the exact forms, which show what is not due to the carries.

- **P-384** ([squarings384.h](squarings384.h)): six words in general registers, with the products and folds of [p384.c](../../../code/small/c/p384.c) and no reduction below $p$. *Exact* propagates every carry, *branch* branches on the carry out of the top word, and *lossy* drops that carry and the carry into the top word. The code computes one root, or two roots side by side.
- **P-521** ([squarings521.h](squarings521.h)): 52-bit multiply-adds in two, four or eight lanes. *Eleven limbs* of 48 bits are exact (132 multiply-adds). *Ten limbs* of 52 bits iterate $y\mapsto\pm2y^2$ with one parallel carry step (110 multiply-adds). *Halves* puts the two halves of such an element [in adjacent lanes](../../../writeup/10-field-vector.md#p-521-with-limb-windows) (60 multiply-adds, for half as many elements).

| time of | over | Ice Lake | Granite Rapids | Zen 4 | Cascade Lake | Zen 3 | Neoverse V2 |
|---|---|---|---|---|---|---|---|
| P-384 squaring, branch / lossy | exact | 0.88 / 0.85 | 0.92 / 0.83 | 0.82 / 0.86 | 0.85 / 0.82 | 0.84 / 0.83 | 0.87 / 0.88 |
| the same, two side by side | exact | 0.86 / 0.80 | 0.77 / 0.70 | 0.96 / 0.87 | 0.85 / 0.80 | 0.91 / 0.86 | 0.96 / 0.89 |
| P-384, one root / a pair, exact | further call, detected backend | 0.79 / 1.23 | 0.69 / 1.22 | 0.80 / 1.42 | 1.03 / 0.89 | 0.39 / 0.67 | 0.73 / 0.55 |
| the same, lossy | further call, detected backend | 0.66 / 1.00 | 0.57 / 0.90 | 0.69 / 1.20 | 0.85 / 0.73 | 0.33 / 0.57 | 0.67 / 0.49 |
| the same, exact | further call, mulx or words | 1.06 / 0.81 | 0.99 / 0.74 | 1.07 / 0.91 | 1.03 / 0.89 | 1.00 / 0.86 | 0.92 / 0.69 |
| the same, lossy | further call, mulx or words | 0.89 / 0.65 | 0.80 / 0.55 | 0.92 / 0.76 | 0.85 / 0.73 | 0.84 / 0.73 | 0.84 / 0.61 |
| P-521 step in four lanes, ten limbs (four elements) / halves (two) | eleven limbs (four) | 0.73 / 0.55 | 0.77 / 0.58 | 0.82 / 0.59 | | | |
| P-521, one root / a pair in four lanes, eleven limbs | further call, ifma | 0.84 / 0.93 | 0.91 / 1.00 | 0.77 / 0.89 | | | |
| the same, ten limbs | further call, ifma | 0.62 / 0.69 | 0.71 / 0.79 | 0.64 / 0.75 | | | |
| the same, halves | further call, ifma | 0.47 / 0.54 | 0.53 / 0.61 | 0.47 / 0.55 | | | |
| P-521, four / eight roots, ten limbs in as many lanes | further call, ifma | 0.75 / 0.69 | 0.83 / 0.60 | 0.81 / 0.88 | | | |
| the same, eleven limbs | further call, ifma | 0.98 / 0.87 | 1.04 / 0.74 | 0.95 / 1.02 | | | |

On P-384, a pair of lossy roots takes 1.2 to 1.8 times as long as one root with branches. On P-521, a step in halves takes 1.0 to 1.2 times as long per element as a step on eleven limbs. A pair of roots in halves takes 1.06 to 1.07 times as long as one root and 0.44 to 0.60 of the time of a single root in mulx. Four roots in halves, in eight lanes, take 0.76 of the time of the further call on the two Intel cores and 1.02 times that time on Zen 4.

From the times of the parts, we estimate the speeds that whole calls would reach with the quicker roots, relative to `fastp_verify`. [roots.py](roots.py) computes all quotients ([roots.txt](roots.txt)).

| call | new root | without the change | with it (estimate) |
|---|---|---|---|
| `fastp_verify_even`, P-384 | by branches | 0.55 to 0.81 | 0.66 to 0.86 (0.96 to 1.00 in mulx and words) |
| `fastp_verify_even`, P-521 | in halves | 0.75 to 0.80 | 0.85 to 0.91 |
| a claim with a pair of roots, P-521 | in halves | 0.78 to 0.83 | 0.85 to 0.92 |

The test compares every form with `fastp_decompress` on points, on random $x$, on values near 0 and $p$, on wrong first bytes and on a [chosen point](../../../writeup/arguments/rare-carries/README.md#chosen-inputs) whose root has to fail its check in the lossy forms and in none of the other forms. It also tests single steps on words and limbs at their edges: the exact forms have to be right, the lossy form on P-384 may lack only the carries that it drops, and the forms in lanes have to agree with plain C. [faults.sh](faults.sh) shows that the test notices ten wrong changes to the squarings. The [rates](../../../writeup/arguments/rare-carries/README.md) of lost carries on random values are $2^{-32.3}$ on P-384 and $2^{-45.3}$ on P-521 per squaring. Times vary between processes by up to 13% on Granite Rapids and by up to 19% on Zen 3.
