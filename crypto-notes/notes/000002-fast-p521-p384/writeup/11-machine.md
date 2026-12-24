# 11. Microarchitecture

The vector width that runs fastest in back-to-back calls on Intel's server cores can be the costliest one in a program that does other work between calls. Vector code that is wide, or dense (its weighted count of operations per cycle passes a [threshold](#a-rule-for-frequency-transitions)), can lower the clock frequency, slowing down whatever work follows the call for up to a few milliseconds. Ice Lake and Cascade Lake additionally power down wide units that sit idle, leaving an infrequent call to start at a fraction of its normal speed. Once these effects are taken into account, the width that is best [varies with the core and with the interval between calls](#choosing-a-register-width). A wrong choice on Ice Lake can multiply the cost of an ECDH by more than four and the cost of a $[k]G$ by twenty.

| core | clock frequency under wide vector code | idle wide units |
|---|---|---|
| Cascade Lake | [lowered](#frequency-levels) by dense 256-bit multiplications and by any 512-bit instruction, until 0.67 ms after the code ends | [powered down](#power-down-and-warm-up-of-wide-units) after 0.65 to 0.7 ms; short warm-up |
| Ice Lake | lowered by any 512-bit instruction, until 1.1 ms after, and by 256-bit code [above a threshold](#a-rule-for-frequency-transitions) | powered down after 0.65 to 0.7 ms; warm-up of about 0.12 ms |
| [Sapphire Rapids](#sapphire-and-emerald-rapids) | lowered by dense code; on a host at 3.2 GHz, 3% lower for 4 ms after a dense call | no power-down within 5 ms |
| [Granite Rapids](#granite-rapids) | lowered by 512-bit multiplications and by dense code of any width, for 6 µs to 4 ms | no warm-up after pauses of up to 1.5 ms |
| [Zen 3 to 5](#zen) | does not follow the code of one core; can fall with vector code on many other cores | no power-down within 5 ms, but infrequent calls can be throttled on Zen 3 |

Three results are useful beyond P-384 and P-521. The first and third come from test loops of chosen instructions. The second comes from calls of our [C implementation](../code/small/C.md), which shares its assembly with the Rust implementation.

- [An empirical rule](#a-rule-for-frequency-transitions) describes when short, evenly paced bursts of vector code lower the frequency of Ice Lake and Cascade Lake. The rule is a weighted count of operations per cycle; its weights for loads and stores are fitted. Real routines obey it only approximately.
- [Code kept below the threshold of such a count](#staying-below-the-threshold) can avoid the loss. [Fences between the multiplications](#effect-of-the-fences) cut the cost of ECDH on P-521 in the bytecode programs by two fifths to a half on Sapphire, Emerald and Granite Rapids, when calls are 3 ms apart. In calls that come back to back they cost up to a quarter more time, and whether the fences are a net gain depends on the core, the curve and the sibling thread.
- Even on a mispredicted path, [a single 512-bit instruction](#unintended-512-bit-instructions) is enough to lower the frequency of Ice Lake and Cascade Lake, at a distance of up to a few hundred instructions.

The same effects govern [the choice of variants for FrodoKEM](../../000004-fast-frodokem/writeup/2-x86-64.md#variant-selection-and-clock-frequency) in note 000004, which picks among versions of its routines according to the processor. Smaller effects within a call, namely [instruction decoding](#instruction-decoding), [cold code](#cold-code), [instruction scheduling](#instruction-scheduling) and [the second hardware thread](#smt-sibling-threads), are the subject of later sections. The settings used by our implementations are listed in the [final section](#implementation).

Nothing in this chapter is proved. Its rules and causes are our inferences from timings on one to three hosts per processor, and a host's power settings may influence those timings. Levels and durations vary from part to part, not only from core to core.

The programs in [bench/clock](../bench/clock/README.md) provide the measurements of frequency and warm-up, made on loops of single instructions and on calls with pauses between them. A timed call is a call of the C implementation unless the text names AWS-LC, our [Go implementation](../go/README.md) or a [test kernel](01-problem.md#implementations). Except where stated, the SMT sibling thread (the core's other hardware thread) is idle; the [experiment](../bench/clock/README.md#calls-with-pauses) behind the files `hold-*.csv` does not check this.

## Server cost by backend

The cost of a call in wide registers grows with the time between calls on Ice Lake and Cascade Lake. On Sapphire, Emerald and Granite Rapids, under the settings chosen for those cores, the growth is small. Figure 11.1 shows this for ECDH. Each line plots the server cost. For a loop that runs one call plus some other work, the server cost is the loop's time minus the time of the same loop without the call. The length of that other work, termed the pause between calls, is measured along the horizontal axis.

Each line is a [backend](../code/small/MACHINE.md#backends) (the arithmetic code for one kind of multiplier) or a setting of a backend, forced through the [CPU feature word](../code/small/C.md#choosing-the-backend), in which the caller passes the processor's features as bits. mulx multiplies in general registers, and avx2 multiplies with the 32-bit multiplier of AVX2. ifma and ifma128 use the 52-bit multiply-add of AVX-512. ifma128 uses it on two elements at a time in 128-bit registers, and ifma uses it on four in 256 bits and, if a setting allows it, on eight in 512 bits. The *selection* is the choice that detection makes for the core: a backend, its [widths and fences](#implementation) and, on some cores, a [routine](../code/small/MACHINE.md#routines) that carries out the whole scalar multiplication. The fences are `lfence` instructions that [space out the multiplications](#staying-below-the-threshold) to keep the clock from dropping.

<img src="../figures/11-pauses.png" width="540" alt="Ten small charts on logarithmic axes, covering five processors and two curves: thousands of cycles per ECDH, including the slowdown of later work, against 0.03 to 3 ms between calls. Ice Lake, P-384 then P-521: ifma128 is flat at about 201 and 326, and AWS-LC at 531 and 772. The selection, which is ifma at 256 bits, is the lowest line up to 0.5 ms: it is flat at 122 on the left and rises from 205 to 254 on the right. At 0.7 ms it jumps to 460 on the left and 759 on the right. Kept warm, it stays flat on the left and on the right falls back to 369 at 3 ms. With 512 bits, the cost climbs from 180 on the left and 273 on the right to the level of AWS-LC. On the right, mulx and avx2 peak near 1,400 at 0.7 ms. Cascade Lake: the selection is flat at 265 on the left and steps up from 458 to 529 on the right. avx2 rises to about 830 on both sides and goes above AWS-LC. Sapphire, Emerald and Granite Rapids: the selection and ifma128 are nearly flat. The programs of ifma without fences rise to about 340 on Sapphire Rapids on the left and to about 400 on all three on the right. The selection without fences rises to 355 and 394 on Sapphire Rapids and to 255 on Emerald Rapids on the right. On the left, avx2 exceeds AWS-LC at 3 ms on Sapphire and Emerald Rapids, and on the right, mulx reaches the level of AWS-LC on Granite Rapids.">

*Figure 11.1. [Server cost](01-problem.md#timing-settings) of ECDH in the C implementation with scalar work between calls, in cycles at the scalar clock (the time multiplied by the clock frequency of scalar code). The solid black line is the selection, and the dashed line is the selection with its pacing fences replaced by no-ops. The dotted line, on Ice Lake, is the selection with a copy of 1 KiB every 0.4 ms.*

With the selection, a pause adds less than 20 thousand cycles to a $[k]G$ or an ECDH on Sapphire, Emerald and Granite Rapids. Where the 256-bit unit powers down, at 0.7 ms, the cost steps up by 53 to 505 thousand cycles on Ice Lake and, on Cascade Lake, by about 70 thousand for P-521. The figures below are in thousands of cycles; each is a median over processes on one shared host per core ([hosts, table and data](../bench/clock/README.md#calls-with-pauses), which also include $[k]G$).

*Ice Lake.* The power-down and the lower clock are the two effects that shape the lines. Up to a pause of 0.5 ms, ifma at 256 bits gives the cheapest ECDH. At 0.7 ms its unit has been powered down, and its cost jumps from 123 to 460 on P-384 and from 254 to 759 on P-521, against 202 and 326 in ifma128. The pause has only a small effect on ifma128 and on mulx on P-384, because in both cases the assembly executes no instruction wider than 128 bits. On P-521, mulx adds and carries in 256-bit registers, and its ECDH rises from 490 to 1,397 at 0.7 ms and to 842 at 3 ms. The copy of 1 KiB removes the jump for a call that does not lower the clock. For a call that [lowers the clock](#scope-of-the-rule), the copy shrinks the jump for ECDH but not for $[k]G$. The lower clock at 512 bits also slows down the work between calls, so the cost grows with the pause. At 0.5 ms, $[k]G$ on P-384 costs 469 with 512 bits, whereas it costs 27 at 256 bits, 23 with the routine of the selection and 192 in AWS-LC.

*Cascade Lake.* This core lacks IFMA, and the selection is mulx with its routines. It costs less than AWS-LC at every pause, and less than avx2 at pauses of 0.1 ms and longer. Back to back, however, avx2 (here with the routines of Zen 3) costs less than the selection on P-521: it costs 418, and the selection costs 456. AVX2 multiplications lower the clock, and ECDH in avx2 costs as much as AWS-LC at a pause of 0.3 ms on P-384 and more than AWS-LC by a pause of 0.7 ms on P-521. On this core the Go implementation multiplies with AVX2. Called from C, its ECDH rises from 439 at 0.03 ms to 837 at 3 ms on P-384 and from 674 to 1,080 on P-521, against 557 and 771 for AWS-LC.

*Sapphire and Emerald Rapids.* On Sapphire Rapids at 3 ms, ECDH on P-521 costs 214 in the selection and 394 in the selection without its fences, while it costs 636 in mulx and 698 in AWS-LC. On Emerald Rapids the figures are 190, 255 (with a wide spread), 493 and 700.

*Granite Rapids.* The routine for $[k]P$ on P-521 does not change the clock when it runs without fences (188 at 3 ms), but the programs without fences do change it (433). The selection uses 512 bits for $[k]G$ on P-521. They reduce the cost when calls come back to back (34 instead of 38) but not at 0.3 ms (45 instead of 40), unless the sibling thread is busy (59 instead of 62 when it runs AWS-LC, 55 instead of 81 when it runs an empty loop in bash).

<details><summary>Conditions of Figure 11.1</summary>

The coloured lines and mulx run the bytecode programs without routines and without pacing fences, so that backend and width are the only differences between them. The exception is avx2 on Cascade Lake, which runs the routines of Zen 3. The line for 512 bits uses them in runs of eight independent products and keeps the loops of doublings and [column steps](04-variable-base.md#one-sign-per-base) at 256 bits. As a control, a scalar loop of 60 thousand cycles is timed at the point where the call would be, and at every pause its medians are within 6% of that. The uncertainty at long pauses is given in [bench/README](../bench/README.md). Costs after a power-down vary from run to run: in [another run](../bench/results/SUMMARY.md#work-between-calls), the selection on Ice Lake costs 368 and 570 at 3 ms.

</details>

## Choosing a register width

Choosing wrongly can undo the whole speedup. An ECDH on P-384 that uses 512 bits and runs on Ice Lake with 3 ms of scalar work between calls costs 570 thousand cycles. That is more than AWS-LC takes (530) and nearly three times what ifma128 takes (204).

On Ice Lake the cheapest backend for ECDH is ifma at 256 bits as long as calls follow each other closely enough to keep the 256-bit unit active, and ifma128 otherwise. On Cascade Lake it is mulx, which on P-521 combines [256-bit vectors](09-field-scalar.md#vector-assisted-multiplication-for-p-521) with the scalar multiplier and leads from 0.1 ms on. On Sapphire, Emerald and Granite Rapids, using 512 bits for runs of eight products changes the time of ECDH back to back by about 1%, and with pauses between calls it brings no gain. The [integration guide](A-lifting.md#register-width-and-call-rate) sets out the choice for these cores and others, and the conditions on which the choice depends.

For ECDH on Ice Lake, the narrow backend gives the best worst case to a caller that does not know its call rate, as measured with an idle sibling thread. The cost of ifma128 stays within 1.65 times that of the cheapest backend at the same pause, while ifma can cost 2.3 times as much as the cheapest at 256 bits and 4.6 times as much with 512 (P-384, at 0.5 ms). Detection cannot know the call rate and selects ifma; the bit `FASTP_NARROW` in the CPU feature word selects ifma128. The same bit is the better choice on Emerald Rapids for ECDH and verification under [loads on both threads of a core at which the clock falls](#effect-of-the-fences), such as TLS records, and the worse choice when the clock holds.

A $[k]G$ is shorter and saves fewer cycles through width, which moves to shorter pauses the point where narrow code becomes preferable. Even with pauses as short as 0.03 ms on Ice Lake, $[k]G$ on P-384 costs 2.2 times as much with 512 bits as with 256, and $[k]G$ on P-521 is cheaper in ifma128 than in ifma for pauses of 0.3 ms and longer. Running [pauses.sh](../bench/clock/pauses.sh) repeats these measurements on any other core.

## Warm timings by register width

Wide registers fare best with warm calls made one after another, with no other work to slow down. Even then, they gain less than the number of lanes would suggest. The timings below are for ECDH on P-521, with the same bytecode programs run without pacing fences. In the last two columns, the runs of eight independent products use 512 bits. In the last column, the loops of doublings and column steps also use 512 bits.

| thousand cycles at the scalar clock | ifma128 | ifma, 256 bits | 512 bits in runs of eight | 512 bits in the loops too |
|---|---|---|---|---|
| Ice Lake | 324 | 201 | 241 | 225 |
| Sapphire Rapids | 312 | 218 | 215 | 210 |
| Emerald Rapids | 312 | 196 | 194 | 186 |
| Granite Rapids | 311 | 194 | 193 | 195 |
| Zen 4 | 306 | 189 | 188 | 229 |
| Zen 5 | 289 | 176 | 172 | 123 |

On all six cores ifma128 takes 1.4 to 1.6 times as long as ifma at 256 bits, not twice as long. Going to 512 bits saves at most about 5% on Intel's cores, and on Ice Lake, where the clock is lower under 512-bit code, it is slower. Only Zen 5 gains much ([data](../bench/clock/README.md#calls-with-pauses)). On P-384 the loops in 512 bits, [padded for Zen 5](#zen), make ECDH take 1.5 to 1.8 times as long on Intel's cores.

Counts of core cycles are misleading here. On Ice Lake P-521's $[k]G$ takes 41 thousand core cycles and 12.0 µs at 256 bits, but 35 thousand core cycles and 12.4 µs with 512.

The shortfall at 512 bits has three causes. The chain of doublings and additions in $[k]P$ offers too little independent work to occupy more lanes. At 512 bits Intel's cores close [one of their three vector ports](01-problem.md#execution-ports-and-latency). And Ice Lake gives up a fifth of its clock frequency. Key generation $[k]G$ does better, since its sums are independent of each other. With 512 bits its time relative to 256 bits is 0.90 on Granite Rapids, about three quarters on Zen 5 and 1.03 to 1.05 on Ice Lake.

## Frequency levels

The core runs at one of a small number of frequency levels, chosen according to how wide and how dense its recently executed code is. On the Ice Lake host of our test loops (3.4 GHz), any 512-bit instruction lowers the clock to 0.94 of its full frequency, and dense 512-bit multiplications lower it to 0.79. The reduced level lasts 1.1 ms after the code that triggered it. Cascade Lake switches at lower densities and to lower levels. Dense 256-bit multiplications already drop it to 0.85, so avx2 is affected on that core.

The table lists the levels for three processors ([Cascade Lake and Ice Lake](../bench/clock/results/levels.txt), [Granite Rapids](../bench/clock/README.md#granite-rapids)). Multiplications here include IFMA, FMA and the 32-bit multiplier.

| clock, relative to scalar code | Cascade Lake | Ice Lake | Granite Rapids |
|---|---|---|---|
| scalar and 128-bit code; 256-bit additions | 1 (3.4 GHz), [one exception](#unintended-512-bit-instructions) | 1 (3.4 GHz) | 1 (3.9 GHz), [unless dense](#granite-rapids) |
| dense 256-bit multiplications | 0.85 | 1 or 0.94, [by a rule](#a-rule-for-frequency-transitions) | 1, 0.97 or 0.90, [by load](#granite-rapids) |
| any 512-bit instruction | 0.85 | 0.94 (0.97 on another host) | 1; a multiplication 0.97 (0.92 on another host) |
| dense 512-bit multiplications | 0.73 | 0.79 (0.80) | 0.90 or 0.82 |
| stays low after the code ends | 0.67 ms | 1.1 ms | 6 µs to 4 ms, [by density and spacing](#granite-rapids) |

<img src="../figures/11-start.png" width="540" alt="Five strips on a common time axis, each plotting speed as a fraction of full speed, from 0 to 1, over the first 0.5 ms of a stream of vector multiplications and over 1.25 ms of the scalar work that follows it. Ice Lake: 128 bits is flat at 1. 256 bits runs at 0.22 for 0.12 ms, then at 1, and the scalar work after it is not slowed. 512 bits runs at 0.22 for 0.12 ms, at 0.53 until 0.35 ms, then at 0.79, and the scalar work after it runs at 0.79 for 1.1 ms. Cascade Lake: 256 and 512 bits reach 0.85 and 0.73 within 0.075 ms, and the scalar work after them runs at those frequency levels for 0.67 ms. A short black bar shows that one ECDH, which takes 57 microseconds, lasts less than half of the warm-up period of Ice Lake.">

*Figure 11.2. How fast a stream of multiplications runs at its start (left, the [warm-up period](#power-down-and-warm-up-of-wide-units)) and how fast the scalar work following it runs (right). For scale, a black bar marks a warm ECDH on P-521 in ifma.*

Full speed in Figure 11.2 means the scalar clock and, for the stream, two multiplications per cycle at each width. The curves plot medians over bins of 25 µs. The earliest bins on Cascade Lake hold few samples.

A transition (a drop to a lower level) is not immediate. The core first requests the new level, throttles wide vector code while it waits, and only then changes frequency, as [Downs](https://travisdowns.github.io/blog/2020/01/17/avxfreq1.html) demonstrated on Skylake. A short call ends before the clock has changed, which means the slowdown hits the work that comes after it. On Ice Lake, a single 512-bit addition adds about 195 thousand cycles to the scalar work that follows. On the other host in the table, a Xeon 8375C, it adds around 100 thousand, which is nearly as many cycles as one ECDH on P-384 in ifma needs. On Cascade Lake, the penalty is around 330 thousand cycles.

### Cost of the lower frequency

The rising lines of Figure 11.1 come from this loss. Let calls come often enough to keep the clock at a fraction $\rho$ of its full value. A pause of length $T$, spent on other work, then stretches to $T/\rho$, and a call whose own time is $c$ costs

```math
c+\left(\frac1\rho-1\right)T ,
```

with every quantity in cycles at the scalar clock. For ECDH on P-384 with 512 bits on the Ice Lake host of Figure 11.1 (the Xeon 8375C at 3.5 GHz), $c=148$ thousand and $\rho=0.80$. A pause of 0.1 ms is $T=350$ thousand cycles. For that pause the formula predicts 235 thousand, and the measurement gives 242. A wide backend that saves $s$ over one at the full clock stays ahead only while $`T<s/(1/\rho-1)`$. The 512-bit setting saves 52 thousand cycles over ifma128, and a pause of 0.06 ms is enough to cancel that saving. The two lines in Figure 11.1 cross near that point.

Up to 0.3 ms, the formula matches the rising lines of Ice Lake and Cascade Lake, but it lies up to 3% below them (the Cascade Lake host in the figure, not the one in the table, drops from 3.1 to 2.7 GHz). Beyond 0.3 ms, the power-down described in the next section also plays a part: at the lowered clock, 0.5 ms of work takes about 0.63 ms, which is close to the idle time after which the unit is powered down. A call that runs largely within the warm-up period triggers only the first of the two transitions of 512-bit code: at 1 ms, the clock after calls in 512 bits reads 0.97, not 0.80 ([hold-calls.csv](../bench/clock/results/ice-lake-8375c/hold-calls.csv)). This explains the dip in the P-384 line at 0.7 ms, where the cost of the short $[k]G$ falls from 469 to 132 thousand.

Intel documents the levels as licences, and [Gottschlag and Bellosa](https://arxiv.org/abs/1901.04982) (section 2) give a lucid description of them. What the levels cost a server is shown by [Krasnov](https://blog.cloudflare.com/on-the-dangers-of-intels-frequency-scaling/) and by [Gottschlag, Brantsch and Bellosa](https://doi.org/10.1145/3383669.3398282). The authors of HACL×N ([2020/572](https://eprint.iacr.org/2020/572)) came across a library with its AVX-512 code turned off, apparently for this reason. The clock frequency falls outside the constant-time claim of [chapter 13](13-constant-time.md#assumptions-about-instruction-timing).

## Power-down and warm-up of wide units

Ice Lake powers down its 256-bit unit once no 256-bit instruction has run for 0.65 to 0.7 ms. The 256-bit code that follows then runs at 0.22 of its normal rate for approximately 0.12 ms (second strip of Figure 11.2), and scalar instructions interleaved with the wide ones slow down alongside them. This slowdown, and not the clock frequency, causes the jump in the cost of ifma on P-384 in Figure 11.1. On P-521 [the transition probably adds to it](#scope-of-the-rule). The idle time is no guarantee: on the shared host of the [experiment on power-down and warm-up](../bench/clock/results/ice-lake/), 7 to 23% of 256-bit bursts that followed shorter pauses ran for more than twice their usual time, whereas at most 4% of 128-bit bursts did.

Measured against a call, this warm-up period is long. A call short enough to fit inside it (up to about 30 µs when warm) lasts three to four times its usual length. The server cost of $[k]G$ on P-384 in the selection, for example, is 23 thousand cycles at a pause of 0.5 ms and 78 thousand at 0.7 ms. Calls that outlast the period lose a quarter of a million cycles or more; the cost of ECDH on P-521 rises from 254 thousand to 759.

Cascade Lake powers down after the same idle time and returns to full rate inside 25 µs, or inside 75 if a frequency transition has to occur in addition. Granite Rapids shows no warm-up period after [pauses of up to 1.5 ms](../bench/clock/README.md#granite-rapids).

[Fog](https://www.agner.org/optimize/microarchitecture.pdf)'s manual (11.9) reports this power-down on a Skylake at 4 GHz, with a matching idle time and a warm-up period of 14 µs. It is an [open question](15-worth.md#open-questions) why the period is seven to nine times as long on our Ice Lake hosts (0.10 and 0.12 ms, in virtual machines).

### Avoiding the warm-up

A first remedy is to use no wide instructions at all. The assembly of ifma128, and that of mulx on P-384 with its two routines, [executes none](#implementation), not even in table lookups, in inversion or in the [clearing](13-constant-time.md#clearing-secrets) of registers and stack after work on secrets. Their cost depends only slightly on the pause. When calls on Ice Lake are separated by 0.7 ms or more of scalar work, ECDH costs about half as much in ifma128 as in ifma (0.43 to 0.58 over two runs).

A few 256-bit stores in the caller do not disturb ifma128. Key generation right after a pause and a wipe of 256 bytes with such stores takes as long as after 128-bit stores, and fences at the entry that are meant to wait for the unit change nothing ([wait.csv](../bench/results/tuning/wait.csv)). The same should hold for the copy of constants at the start of every call, which a compiler may pass to the C library's `memcpy`, as long as that function uses no 512-bit moves.

A second option is for other code to keep the unit active. One 256-bit instruction every 0.6 ms kept it active in 94% of the trials on the host of the experiment on power-down and warm-up, and glibc's `memcpy` issues such instructions when it copies 1 KiB. A copy of this kind every 0.4 ms keeps ECDH on P-384 in ifma at its warm cost, which is the lowest cost at every pause (dotted lines in Figure 11.1). On P-521, where calls lower the clock, ifma128 remains cheaper at pauses of 0.7 ms and longer. When AWS-LC's ECDH runs on the sibling thread, the jump disappears on both curves. Whether a given workload issues wide instructions often enough to keep the unit active has to be measured. As an idea, a long scalar call whose few wide parts are so far apart that the unit can power down between them could keep the unit active in the same way.

The unit can also be warmed up beforehand. A 256-bit addition issued 0.25 to 0.65 ms before the call spares it the warm-up period in nine cases out of ten, and purely scalar code loses no speed in the interval. A server that is expecting a handshake is in a position to do this. On Ice Lake a call cannot warm the unit itself, because the wait is longer than one ECDH in ifma128 takes. Ice Lake's 512-bit unit is not warmed up by a 256-bit instruction; a 512-bit instruction lowers the frequency whether or not the call follows. On Cascade Lake, early warming only halves the delay of 256-bit multiplications, since these wait for the frequency transition in addition. When no wide instruction multiplies, as in mulx on P-521, a call could begin with one 256-bit instruction, and the short warm-up of that core could then overlap the scalar part at the start of the call.

A library could, as an idea, sense the state of the unit and choose the width per call: a short chain of dependent 256-bit additions, timed against a scalar chain, could tell a powered-down unit from an active one. The catch is that a code path that depends on when a call starts can magnify a small timing difference in earlier secret-dependent work into a large one, so the idea suits only programs whose data are all public. Even without a probe, the power-down itself magnifies timing differences in this way. Near a pause of 0.65 to 0.7 ms, a small delay decides whether 256-bit code finds its unit active.

## A rule for frequency transitions

In our model the level tracks a weighted count of operations per cycle, whose load and store weights are fitted to timed mixtures of instructions. An Ice Lake core with an active unit lowers its frequency under 256-bit code when its counts of operations per cycle satisfy

```math
\mathrm{mul}_{256}+0.65\,\mathrm{mul}_{128}+0.35\,\mathrm{load}+0.7\,\mathrm{store}+0.2\,\mathrm{store}_{\mathrm{scalar}}\ \ge\ 2.20 .
```

The loads and stores here are 128 or 256 bits wide. Weight zero goes to integer additions, shuffles, 64-bit broadcasts and scalar loads, and purely 128-bit code with clean upper halves lowered the frequency in at most 3% of the trials at any count. We call code dense if it exceeds this threshold.

At best the ports start two 256-bit multiplications per cycle, just short of the 2.20 threshold, leaving memory traffic to decide whether it is crossed. Two multiplications and half a load per cycle total 2.18, and the frequency holds. Raising the loads to three quarters per cycle brings the total to 2.26, and the frequency falls by 6%.

[Intel's manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel64-and-ia32-architectures-optimization.html) (2.6.3, with one mixture over 65 cycles) and [Downs](https://stackoverflow.com/questions/56852812/simd-instructions-lowering-cpu-frequency) both formulate the principle that the level is governed by the density of heavy instructions.

<img src="../figures/11-rule.png" width="540" alt="Top: bars for the fitted weights on Ice Lake, multiply 1, store 0.74, load 0.35, add and shuffle 0. Middle: nine mixtures as stacked bars of weighted 256-bit operations per cycle against a vertical line at 2.20; filled circles mark mixtures after which the frequency drops. Two multiplications per cycle end short of the line; with half a load or an eighth of a store they stay short and the frequency holds, with three quarters of a load or three eighths of a store they cross it and the frequency drops; likewise for mixtures with 1.75 and 1.5 multiplications. Bottom: the fraction of bursts followed by a frequency drop against the weighted count: 171 mixtures on Ice Lake jump from 0 to 1 at 2.20, and 114 on Cascade Lake, with weights fitted to that core, rise from 0 to 1 between 0.6 and 0.75, with the line at 0.72.">

*Figure 11.3. Instruction mixtures by weighted count, each run with the unit active as a burst of 17 µs at an even pace, and the fraction of bursts that lowered the frequency.*

On Ice Lake, the mixtures whose outcome differs from burst to burst, with either result in between 20% and 80% of the bursts, are at most 0.03 away from the threshold.

Cascade Lake obeys a rule of this form, with threshold 0.72, approximately a third of the multipliers' rate, and with weights of 0.13 per load, about 0.3 per vector store, 0 per scalar store, and 0 per 128-bit multiplication (0.58 with [nonzero upper halves](#unintended-512-bit-instructions)). That threshold is soft: within 0.08 below it, mixtures with stores lower the frequency in a third to two thirds of the bursts.

A count of the same shape also governs the second transition of 512-bit code, the one to 0.79 on Ice Lake and to 0.73 on Cascade Lake. [bench/clock](../bench/clock/README.md#results) collects every fit and its range. Figure 11.3 is drawn with the [unrounded fit](../bench/clock/results/weights.txt) (0.74 for a 256-bit store).

### Scope of the rule

The rule is fitted to evenly paced bursts and holds for real routines only roughly. The core appears to count over a short window, so the densest part of a call should be what matters, for instance a field multiplication right after a series of additions with many loads and stores. A routine that keeps both multipliers busy sits close to the threshold, and its count must be estimated from a timing model. The [schedule search for test kernels](../bench/ablations/search/README.md), which orders instructions by a model of the core and by timing ([chapter 12](12-search-measure.md#searching-for-instruction-schedules)), can aim this estimate at a chosen share of the threshold (option `--heat`), but the final judgement comes from measurements of complete calls.

We tried the count on 40 schedules per core, which the schedule search found for five test kernels in IFMA-256. Sapphire and [Granite Rapids](#granite-rapids) also follow a weighted count that includes additions, and with the [weights fitted for them](../bench/clock/README.md#thresholds-on-sapphire-and-granite-rapids) it predicts well on these cores. With the weights fitted on the Ice Lake host of our test loops (3.4 GHz), it predicts poorly on the Xeon 8375C.

| core | schedules under the threshold | schedules over it |
|---|---|---|
| [Sapphire Rapids](../bench/ablations/results/sapphire-rapids/heat.csv), one long call every 5 ms | 11 of 12 do not lower the clock | 27 of 28 lower it for 4 ms |
| [Granite Rapids](../bench/ablations/results/granite-rapids/heat.csv), likewise | 26 of 27 run within 1.2% of their rate in a long loop | all 13 take 7 to 14% longer |
| [Ice Lake](../bench/ablations/results/ice-lake/heat.csv) (Xeon 8375C), bursts of 17 µs or more with the unit active | the clock falls after 20 of the 26 between 0.84 and 0.98 of the threshold, and after 1 of the 8 below 0.74 | the clock falls after all 6 |

On Sapphire Rapids the two exceptions are within about 2% of the threshold, and all schedules searched without an aim are over it. When the search aims at 0.92 of the threshold, three of the five kernels get under it, and their calls take 0.90 to 1.04 of the time of the calls from schedules searched without an aim, which the core throttles. For the two densest kernels the search finds no schedule under the threshold, probably because the calls that it times are throttled. On Granite Rapids, the count separates the throttled schedules from the others, while only one kernel leaves the clock low for 4 ms. On the Xeon 8375C, the mean count does not separate the schedules across kernels.

The rule describes short bursts, and long ones are outside its scope: in a pure stream of 256-bit multiplications, a quarter of the clock samples taken after the first millisecond read 0.94. While a transition is pending, the core throttles execution. During that time, 256-bit code above the threshold manages about 1.4 multiplications per cycle on Ice Lake, and between its two transitions dense 512-bit code runs at 1.13 multiplications per cycle, a rate at the edge of the density that triggers the second transition.

Some complete calls are under the threshold and some are over it. On a Xeon 8375C with the unit active, the clock does not drop after $[k]G$ and ECDH in ifma on P-384. After the same calls on P-521 it reads 0.97, the first lower level of that host. With avx2 the roles of the two curves are reversed ([hold-calls.csv](../bench/clock/results/ice-lake-8375c/hold-calls.csv)). Evicting the caches before each ECDH does not change these readings for ifma ([data](../bench/results/ice-lake/summary.csv)). The difference becomes visible when [a copy of 1 KiB](#avoiding-the-warm-up) runs every 0.4 ms. In that setting, the cost of the calls that do not change the clock is stable: ECDH in ifma on P-384 stays within 2% from 0.5 to 3 ms. ECDH on P-521 still costs 622 thousand cycles at 0.7 ms and 369 thousand at 3 ms, compared with 254 thousand at 0.5 ms ([pauses.csv](../bench/clock/results/ice-lake-8375c/pauses.csv), scenario `copy`), probably because such a call must wait for the transition again once the clock has recovered.

The count of a call may also depend on where its data are placed. Loads are delayed when their address matches that of a recent store modulo 4,096. If such loads add to the count, the placement of the caller's stack could shift a call across the threshold. An idea for preventing this is to place the working memory at the start of a page and the constants in the upper half of one, in such a way that stores to the former and loads from the latter never agree modulo 4,096. The same placement would avoid the delay itself. The handlers of mulx on P-521 avoid it by [keeping their constants in registers](../code/small/gen/mulx521.go).

## Staying below the threshold

Code held under the threshold spends more cycles inside the call and can escape the whole transition that follows. That transition costs about 390 thousand cycles on [Sapphire Rapids](#sapphire-and-emerald-rapids), two to three times as much as a whole ECDH. This approach does not always help, as the [timings with and without fences](#effect-of-the-fences) show.

Lowering the count comes first. That means fewer multiplications ([Karatsuba](10-field-vector.md#karatsuba-multiplication)), fewer register spills, smaller tables to scan, and constants loaded by broadcast. Broadcasts and integer additions weigh nothing on Ice Lake. On Sapphire and Granite Rapids, an addition weighs about as much as a load, and a broadcast weighs 0.6 to 0.7 times as much as a load ([fits](../bench/clock/results/fits.txt)). Past that point the code must be paced, spreading its dense parts over more cycles. Mixtures padded evenly with no-ops hold the frequency, but we expect little from a handful of no-ops: an out-of-order core runs past them, and the multiplications bunch up again. Four methods can keep the multiplications apart:

- Other work on the multiplier ports. Shifts or dummy operations between the multiplications take up the ports those multiplications need. This lowers the count only where such work weighs less than a multiplication; on Sapphire and Granite Rapids a shift weighs about as much as a load, and a multiply-add [1.26 and 1.07 times as much](../bench/clock/README.md#thresholds-on-sapphire-and-granite-rapids).
- A fence. An `lfence` at the dense location drains the pipeline.
- A false dependency. $x\wedge\neg x$ is zero yet depends on $x$. Or-ed into a few limbs of the next multiplication, it holds back the start of that multiplication.
- A second copy of the routine, used only at the few dense locations. Should enough other code run between its uses, it is out of the [micro-op cache](#instruction-decoding) by the time it is called again and is delivered at the rate of the decoders.

The C, Rust and Go implementations use only [fences](#implementation). The other three methods are offered as ideas. A schedule [searched under the threshold](#scope-of-the-rule) lowers the count and spreads it out without any of them.

Worst of all is code that these measures bring to just above the threshold: it takes the extra cycles and lowers the frequency all the same. Pacing is not worthwhile when the threshold is far below the rate of the multipliers. The [thresholds](../bench/clock/README.md#density-threshold) imply that a stream of 256-bit multiplications on Cascade Lake would have to be held to 0.36 of its rate to stay clear of a level of 0.85, and a 512-bit stream on Ice Lake to 0.58 to stay clear of 0.79.

### Effect of the fences

The table gives the cost of ECDH in the programs of ifma, without routines, once with the fences that the selection sets for the core and once with no fences. Entries are in thousands of cycles at the scalar clock and come from the runs of Figure 11.1. In the last two columns the sibling thread runs AWS-LC's ECDH or an empty loop in bash ([ratios and data](../bench/clock/README.md#fences)).

| with fences; without | back to back | server cost at 3 ms | at 3 ms, beside AWS-LC | at 3 ms, beside bash |
|---|---|---|---|---|
| Sapphire Rapids, P-384 | 151; 120 | 163; 343 | 235; 322 | 206; 344 |
| Sapphire Rapids, P-521 | 245; 218 | 255; 409 | 402; 454 | 578; 555 |
| Emerald Rapids, P-384 | 124; 120 | 131; 126 | 190; 185 | 183; 295 |
| Emerald Rapids, P-521 | 203; 196 | 224; 381 | 425; 405 | 323; 535 |
| Granite Rapids, P-384 | 123; 116 | 128; 120 | 196; 220 | 275; 406 |
| Granite Rapids, P-521 | 194; 194 | 218; 433 | 396; 506 | 550; 542 |

When the sibling thread is idle, the fences reduce the cost of P-521 at 3 ms by 38 to 50% on all three cores, and the cost of P-384 on Sapphire Rapids by more than half. The fences are densest on Sapphire Rapids, and back to back they cost the most there: ECDH without them needs 0.79 of the time on P-384 and 0.89 of the time on P-521. On Emerald and Granite Rapids the fences in the doublings of P-384 cost 4 to 7% at 3 ms when the sibling thread is idle, and save about a third when it runs the loop in bash. In calls of P-521 that use stored tables, the fences add 0.5 to 1.2 µs on Sapphire Rapids and 0.8 to 2.2 µs on Emerald Rapids ([ratios](../bench/results/ratios-more.txt)).

The routines behave in the same way. On Sapphire Rapids, replacing their fences with no-ops raises the cost of ECDH at 3 ms from 145 to 355 thousand cycles on P-384 and from 214 to 394 thousand on P-521, and the cost of $[k]G$ on P-521 from 46 to 220 thousand. Back to back, ECDH without the fences needs 0.9 of the time that it needs with them. On Granite Rapids the routine for $[k]P$ on P-521 stays below the threshold with no fences at all.

A fence pays where the call would lower the clock without it and does not with it. That depends on the host, whose power settings may keep the fall from occurring at all, and on the sibling thread, whose operations seem to count towards the same threshold. When the sibling thread is busy, the gain on P-521 shrinks or vanishes in most cases. A call near the threshold can fall on either side of it. In [another run](E-results.md#cold-and-spaced-calls), with bash on the sibling thread of Sapphire Rapids, ECDH on P-384 costs 64 to 93 µs at 3 ms with its routine, varying from process to process, and 64 to 66 µs in the programs. The fences do not always hold the clock. While the same empty loop runs in the shell dash on the sibling thread, the clock of Emerald Rapids falls both with and without fences, and at 3 ms ECDH in the selection costs 207 µs on P-384 and 238 µs on P-521. These costs are still below AWS-LC's 256 and 312 µs, but far above the 58 and 92 µs that ECDH costs with bash on the sibling thread ([data](../bench/results/loaded.csv)). Some falls of the clock remain [among ordinary work](../bench/clock/README.md#calls-among-other-loads) on both threads. Calls of the selection lower the clock by up to 2% on Granite Rapids, by up to 3% on Sapphire Rapids (7.5% under one load on a busy host) and by up to 5% on Emerald Rapids. Over 4 ms, such a fall costs more than the call. Among TLS records on Emerald Rapids, ECDH on P-521 then costs the calling thread up to 304 µs (and up to 306 µs on a second host), close to AWS-LC's 323 µs, while ifma128 costs 134 µs. A sibling thread that makes no calls loses a further 230 µs, and nothing beside the other two. Verification with per-key tables on P-384 avoids the fall. Its fences add 2 thousand cycles back to back, and under loads with TLS records or dash the verification costs 15 to 21 µs with the fences and 27 to 88 µs without them.

On Ice Lake servers the handlers and the routine for $[k]G$ run without such fences: on these servers, most of the cost of a spaced call comes from the warm-up. Other losses remain there too. When both threads compress data and make calls, a call on P-384 costs up to 85 µs more than its median time, and a call on P-521 costs up to 164 µs more. On P-384 these losses come with the [stored orders](12-search-measure.md#schedules-on-other-cores). In the generator's order, which is up to 8% slower back to back, they are at most 9 µs ([data](../bench/clock/README.md#calls-among-other-loads)).

## Unintended 512-bit instructions

Since a single 512-bit instruction suffices to trigger a transition on Ice Lake and Cascade Lake, at a [penalty](#frequency-levels) of 100 to 330 thousand cycles, code that is narrow or below the threshold must contain none at all.

The compiler is one source of stray instructions. When compiling with `-mavx512f`, clang 18 emits 639 512-bit moves and vectorized operations in the C files of the C implementation, and gcc 13 emits 163. Under each of six AVX-512 targets, clang also zeroes 512-bit registers in the clearing function. The attribute `target("no-avx512f")` on every function would remove them all ([counts](arguments/wide-builds/out/wide.txt)). Portable code should be built for a target that excludes AVX-512, even though such a build then leaves [registers 16 to 31](13-constant-time.md#vector-registers-and-remaining-data) uncleared.

The instruction does not have to retire. Entering the pipeline on a mispredicted path is enough, and [NetSpectre](https://arxiv.org/abs/1807.10535) activated the 256-bit unit in just this way. Figure 11.4 comes from an experiment that measures how far the core executes along a wrong path. Between a mispredicted return and a 512-bit instruction it inserts no-ops in steps of eight, looking for the number at which the slowdown disappears. Provided the instruction falls inside that distance, scalar work lasts 1.15 times as long on Cascade Lake (on the host whose clock drops from 3.1 to 2.7 GHz), 1.06 times on Ice Lake, and 1.045 and 1.008 times on the two Granite Rapids hosts.

<img src="../figures/11-reach.png" width="540" alt="Top: a return, a run of no-ops on the mispredicted path, and a 512-bit FMA behind them. Below, for three processors, the slowdown of scalar work, normalized to 1, against the number of no-ops. It stays at 1 up to 216 no-ops on Cascade Lake, 344 on Ice Lake and 496 on Granite Rapids, then drops to 0. On Ice Lake with the SMT sibling thread busy the drop comes after 176.">

*Figure 11.4. Slowdown of scalar work against the number of no-ops before the 512-bit instruction, with one return mispredicted every 100 µs ([program](../bench/clock/reach.c)).*

The distance amounts to 216 no-ops on Cascade Lake, 344 on Ice Lake and 496 on Granite Rapids. A [busy sibling thread](../bench/clock/results/ice-lake/reach-busy.csv) halves it on Ice Lake, as it halves the reorder buffer. A library with several backends should keep 512-bit code at least eight instructions farther than this from every branch in narrow code, or precede it with an `lfence` and four other instructions. With two instructions or fewer after the fence, the wide instruction [still takes effect](../bench/clock/results/cascade-lake/reach-fenced.csv) at some alignments on Cascade Lake, and likewise on [Ice Lake](../bench/clock/results/ice-lake-8375c/reach-fenced.csv). On Granite Rapids the fence suffices without further instructions.

The common pitfall is register clearing: a branch that skips the clearing instructions does not stop them from executing speculatively. Registers 16 to 31 can be [cleared with 128-bit instructions](13-constant-time.md#clearing-secrets).

If the caller has left the upper halves of the vector registers nonzero, even 128-bit multiplications lower the frequency on Cascade Lake, from 1.25 per cycle upward ([Downs](https://travisdowns.github.io/blog/2020/01/17/avxfreq1.html), note 8). Issuing `vzeroupper` on entry eliminates this cause. It offers no protection from the wide vector code of a [sibling thread](#smt-sibling-threads).

## Granite Rapids

Granite Rapids shows [no warm-up period](#power-down-and-warm-up-of-wide-units), and frequency transitions slow the selection only slightly. The black lines in the bottom row of Figure 11.1 are therefore nearly flat. A busy sibling thread can change that. With an empty loop of bash on the sibling thread, ECDH in the selection costs 288 (P-384) and 500 (P-521) thousand cycles at 3 ms, against 172 and 257 back to back ([data](../bench/clock/results/granite-rapids-counted/pauses.csv)).

This core, too, sets its frequency from a weighted count, but here additions and scalar work are counted as well. At 256 bits a load, a store, an addition and a multiply-add each weigh roughly one, a scalar addition weighs one half, and the first transition comes at around 3.5 per cycle. The weights were [fitted](../bench/clock/results/fits.txt) to 298 mixtures measured with performance counters, and other weights separate these mixtures too.

Code adapted to Ice Lake's threshold has fewer multiplications and more of all other work, and on Granite Rapids this makes it denser. Scalar work also counts, so code without wide multiplications is not exempt. In mulx, whose vector instructions do not multiply, ECDH on P-521 costs 491 thousand cycles when calls are 0.03 ms apart and 716 when they are 3 ms apart.

Beyond the threshold the core throttles first and, should the load persist, then lowers the frequency. Forms of a call are best compared by the time they take, since a call that keeps the higher frequency can need more cycles and take no less time. The time spent at the lower level varies with code density ([counters, bare metal](../bench/clock/README.md#granite-rapids)). After a dense stream of 3 ms, and after some single dense calls, the clock does not return to its full value until roughly 4 ms after that code started. A $[k]G$ on P-384 in avx2 holds the clock at 0.97 for 4 ms, a loss of about 400 thousand cycles ([hold-calls.csv](../bench/clock/results/granite-rapids-counted/hold-calls.csv)); it costs 60 thousand at 0.03 ms and 289 at 3 ms. Two calls, ECDH on P-384 in avx2 and on P-521 with the loops in 512 bits, both run at the lower level of 0.90 back to back but leave no such period behind when spaced; we do not know why.

Code with 512-bit multiplications that is not dense runs at 0.97. If it runs seldom, the clock returns to its full value within about 6 µs after that code ends, and this return causes a halt of 1.4 µs (5,400 cycles). Even one 512-bit multiplication triggers a halt of this length, including on a mispredicted path, while a 512-bit addition triggers none. On Skylake-X, [Downs](https://travisdowns.github.io/blog/2020/01/17/avxfreq1.html) reports a halt at each transition.

The halt at the clock's return comes after the call, so a timer placed around the call fails to capture it. A call that starts at the full clock is itself lengthened: a $[k]G$ with 512 bits takes 7 thousand more cycles on P-384 and 11 thousand more on P-521.

The clock never leaves 0.97 during pauses of up to 0.2 ms between such calls, and it returns after each call when the pauses last 0.3 ms or longer. The cost therefore peaks in between: a $[k]G$ on P-521 with 512 bits costs 40, 48 and 45 thousand cycles at 0.03, 0.1 and 0.3 ms, and one at 256 bits costs 40 thousand throughout.

## Other cores

Since behaviour differs again on other cores, widths, fences and routines are [chosen for each core](#implementation). ECDH on Ice Lake takes 1.83 (P-384) and 1.11 (P-521) times as long with the settings for Zen 5 as with its own settings, and ECDH on Zen 5 takes 1.28 (P-384) and 1.42 (P-521) times as long with the settings for Ice Lake as with its own ([Ice Lake](../bench/ablations/results/ice-lake/orders.csv), [Zen 5](../bench/ablations/results/zen-5/orders.csv)). Most figures in this section come from one host per core ([machines](../bench/RESULTS.md#machines)).

### Sapphire and Emerald Rapids

Sapphire Rapids powers down no unit within 5 ms. Still, its frequency remains 3% lower for 4 ms after a dense call when scalar code runs at 3.2 GHz, as on our Xeon 8488C ([hold-calls.csv](../bench/clock/results/sapphire-rapids/hold-calls.csv), pauses of 5 and 7 ms). This happens after calls in avx2, after ECDH in ifma without fences, and after calls on P-521 in the programs of mulx. ECDH at 3 ms then costs two to three times what it costs back to back in ifma. Code that [stays below](#staying-below-the-threshold) the threshold of this core has a flat cost but is slower for back-to-back calls. The entries below give ECDH in ifma in thousands of cycles at the scalar clock, each with P-384 before P-521.

| Sapphire Rapids | back to back | server cost at 3 ms |
|---|---|---|
| programs, 512 bits, no fences | 119; 215 | 338; 426 |
| programs, 256 bits, no fences | 120; 218 | 343; 409 |
| programs with fences | 151; 245 | 163; 255 |
| routines, no fences | 120; 188 | 355; 394 |
| routines with fences (the selection) | 133; 207 | 145; 214 |

Emerald Rapids lowers its clock by the same step and for the same time, but after fewer calls. ECDH on P-384 in ifma does not lower the clock at 256 bits or with 512 bits in runs of eight, and it is at the threshold with the loops in 512 bits, whereas ECDH on P-521 in the programs without fences does lower it ([hold-calls.csv](../bench/clock/results/emerald-rapids/hold-calls.csv)). The selection costs 132 and 190 thousand cycles at 3 ms, against 124 and 185 back to back. The routine for $[k]G$ on P-521 is paced on this core too, so that it does not lower the clock together with an ECDH that follows it. Back to back, the paced routine costs 40 thousand cycles and the routine without fences costs 35 ([data](../bench/clock/results/emerald-rapids/pauses.csv)). Key generation followed by ECDH costs 235 thousand cycles once every 3 ms and 227 back to back, and 275 and 253 in the programs ([data](../bench/results/headline.csv)).

On both cores, for pauses of 0.1 to 0.15 ms or longer, a call with IFMA at 256 bits or more takes 3 to 4 thousand cycles longer, with the clock unchanged. The cause has not been isolated ([measurements](../bench/clock/README.md#sapphire-rapids)).

### Zen

Register width triggers no frequency transition on AMD's Zen 3 to 5. They power down no unit within 5 ms, and a core's frequency does not follow what that one core runs. This means that on Zen 4 and 5 a single backend is appropriate for every call rate, as long as code and tables remain in cache. The load on the chip as a whole does matter. When 46 of the 96 cores of a Zen 5 run ECDH, their largely shared clock is unchanged under AWS-LC, while under IFMA it falls to 0.99 to 1.00 of its value at 128 bits, to 0.98 to 0.99 at 256 bits and to 0.93 to 0.97 at 512 bits ([measurements](../bench/clock/README.md#zen)).

Zen 2 and 3 lack IFMA and can throttle infrequent calls with the clock unchanged or nearly so. On a busy Zen 3 host, ECDH in the selection takes 278 thousand cycles back to back on both curves, and at 3 ms it costs 346 thousand on P-384 and 301 thousand on P-521. From 0.7 ms upward, mulx with its routine is cheaper on P-384, at about 305 ([data](../bench/clock/results/zen-3/pauses.csv)). On another host, an EPYC 7R13 in a virtual machine, the same call on P-384 rises from 274 to 364 at 0.3 ms and to 508 at 3 ms ([data](../bench/results/headline.csv)). The slowdown grows as other cores run dense code. On a third host, ECDH on P-521 called once per millisecond takes 78 µs if no other core runs such code and 119 µs if twenty-five other cores do ([measurements](../bench/clock/README.md#zen)).

Zen 4 takes two cycles for a 512-bit instruction and Zen 5 takes one. Two of the four vector pipes multiply and additions proceed in parallel with them, which means that [reducing the number of products](10-field-vector.md#karatsuba-multiplication) saves time at 512 bits as well.

On Zen 5, ECDH runs the shared method, a comb with [one sign per base](04-variable-base.md#one-sign-per-base). It has two loops: one doubles $P$ up to the bases of the comb, and the other takes a column step per column. Both loops run in 512 bits ([chain.go](../code/small/gen/chain.go)). The doublings that produce the bases run in the [slope plane](02-doubling.md#the-slope-plane). Its formula has two [rounds](01-problem.md#cost-of-a-formula) of four independent multiplications, and on P-521 these are computed two at a time, with the limbs across the lanes. The loop of doublings on P-384 includes *idle instructions*, [copies of a register to itself](../code/small/gen/README.md#orders), which are meant to keep the core from taking in work ahead of time. A doubling has 320 of them among its 720 instructions ([counts](arguments/executed-counts/out/counts.txt)). If ECDH uses 256 bits throughout, it needs 1.27 times as long on P-384 and 1.42 times as long on P-521 ([small.csv](../bench/results/small.csv), run *builds*). A pause of 3 ms adds little ([data](../bench/clock/results/zen-5/pauses.csv)).

### Neoverse

On the Neoverse cores we measured, vector code did not lower the frequency. General-purpose and vector registers have separate pipes, so the backends use both, in proportions that follow the speed of the scalar multiplier (chapters [9](09-field-scalar.md#64-bit-arm) and [10](10-field-vector.md#neon-and-sve2)). Each word product needs two instructions. On N1 they occupy the multiplier for seven cycles, but V1 and V2 complete a product every cycle, according to the [timing loops](../bench/uarch/README.md#instruction-costs-on-aarch64). In most loops, general-purpose and vector instructions combined are limited to roughly six per cycle, and to four on N1 and in long loops on V1. A 3 ms pause raises the cost of ECDH on V1 and V2 by about 3% at most, and the cost of the shorter $[k]G$ on V2 by up to a sixth ([V1](../bench/clock/results/neoverse-v1/pauses.csv), [V2](../bench/clock/results/neoverse-v2/pauses.csv)). When nearly all cores of a V2 host are busy and the clock is the same, ECDH takes 15 to 17% longer back to back, while AWS-LC and $[k]G$ change by no more than 3%, and the pause adds 11 to 20 thousand cycles to a call ([data](../bench/clock/results/neoverse-v2/pauses-busy.csv)). The cause is not known.

## Instruction decoding

This section and the next three deal with the time spent within a call. The busiest execution port sets a lower bound on that time, called the port bound. The first thing that keeps code from reaching this bound is instruction supply: the decoders can limit long straight-line vector code before the execution ports do. A small micro-op cache in the core holds recently decoded instructions. Code not found in that cache goes through the decoders, which on Cascade Lake and Ice Lake handle 16 bytes each cycle.

A group of two multiplications and an addition with a memory operand can be 20 bytes long (6, 6 and 8) in the AVX-512 encoding. At widths of 128 and 256 bits the ports take all three in one cycle, but delivering them costs the decoders 1.25 cycles. At 512 bits it is the ports that need 1.5 cycles, and the decoders keep pace. In Figure 11.5 such a group is repeated in loops of growing size. At 128 and 256 bits, a long loop of this kind takes [1.25 times as long](../figures/src/data/11-decode.csv) per group as a short one.

<img src="../figures/11-decode.png" width="540" alt="Two charts of loop time relative to the port bound against loop size from 1 to 64 KiB, for Cascade Lake and Ice Lake. At 128 and 256 bits the time rises gradually from 1, passes 1.05 near 6 KiB on Cascade Lake and 8 KiB on Ice Lake, and reaches 1.25, the rate of 16 bytes/cycle, at 32 KiB. With the SMT sibling thread active, at 128 bits, it jumps at 4 KiB on Cascade Lake and at 6 KiB on Ice Lake, and ends at 1.3 and 1.4. At 512 bits it stays at 1 for every size.">

*Figure 11.5. Time, relative to the port bound, of a loop that repeats two multiplications and an addition with a memory operand. The solid lines have the sibling thread idle and the dashed lines have it active ([program](../figures/src/experiments/decode/)).*

Solid lines show medians, and the curves for 128 and 256 bits coincide. Dashed lines show the fastest 2% of samples taken with the sibling active, for 128 bits (the 256-bit curve of this kind ends at 1.34 on Ice Lake).

Besides arithmetic, real routines load, store and copy. Whole calls of ECDH in 128 and 256 bits execute between 8.2 and 10.2 bytes per operation on a vector port ([counts](arguments/executed-counts/out/counts.txt)). Eight multiplications in 512 bits execute 8.7 (P-384) and 9.5 (P-521) bytes per operation, which at two operations per cycle is enough to reach the decoder limit. The chains of the vector code therefore loop over one doubling, or a pair of doublings, and do not unroll windows. Chung et al. ([2020/1397](https://eprint.iacr.org/2020/1397)) observe this limit in AVX2 code.

The [bytecode interpreter](../code/small/c/machine.h) pushes this reuse of code furthest. Most of its instructions have one handler per backend and curve, and in ifma a separate one for each width; a loop that decodes the program calls these handlers. On x86-64, except in the loops for Zen 5, the [two instructions that repeat a formula](../code/small/MACHINE.md#bytecode-programs), one for the doublings and one for the column steps, call the same multiplication code as the others. The routines with IFMA contain the multiplications of their doubling loops in place, but their straight parts are lists of calls, and [steps with the same instructions call one copy of them](../code/small/gen/lanes.go).

The decoders work through instructions in groups. An instruction that splits into two micro-operations, as `mulx` does, must come first in its group. In large scalar code this means a cycle or more for every multiplication, plus the groups in between. The routine for $[k]P$ on P-521 in general registers [fills these groups](../code/small/gen/open521.go) with its vector instructions.

Once other code has run, the decoders may keep supplying a long loop body even though it would fit in the micro-op cache. A jump to the next instruction apparently makes the cache take over delivery. The [schedule search for test kernels](../bench/ablations/search/README.md) includes such jumps among the moves it tries, and on Ice Lake, 17 of 24 searches on doublings keep between 2 and 13 of them. Replacing the kept jumps with no-ops of the same length makes short calls that follow other code take 1.00 to 1.30 times as long, with a median of 1.03. A long loop changes by at most about 1% in 14 of the 17 searches and slows by 12 to 29% in the other three ([jumps.csv](../bench/ablations/results/ice-lake/jumps.csv)). On [Sapphire](../bench/ablations/results/sapphire-rapids/jumps.csv) and [Granite Rapids](../bench/ablations/results/granite-rapids/jumps.csv) 4 and 5 of 24 searches keep one, and a no-op in its place changes the time by no more than a second copy of the same code does. The shared assembly has no such jump; the nearest thing is a jump over the padding before a loop.

## Cold code

Code size also matters for a cold call, one whose code and tables other work has evicted from the nearer caches. A $[k]G$ runs through tens of KiB of code, about as much as it reads from its [tables](05-fixed-base.md#table-size). Instruction fetch seems to overlap few misses, and the call waits on both its code and its tables.

For this reason the shared assembly requests code before it is used, at fixed addresses.

- *At the entry.* On x86-64, the first program that a call runs [issues loops of prefetches](../code/small/gen/x86.go) for the handlers that calls of its kind will use. With IFMA, these are mostly the handlers of the width in use and one form of the inversion; if a routine multiplies, the list is shorter.
- *Along the way.* A routine requests its own text, and some routines request their constants; the routines with IFMA make these requests a few cache lines at a time from inside their multiplications and lookups. The bytecode instruction ASK requests the code of the division that ends such a call. On AArch64 the requests are spread over the table lookups and the inversion.
- *By loads.* Some cores apparently drop prefetches that arrive in a long run. On Zen 4, Zen 5 and Neoverse V1, V2 and N3, the instruction BASE, which calls the routine for $[k]G$, loads the first 10 to 57 KiB of that routine's text as data ([x86-64](../code/small/gen/routines.go), [AArch64](../code/small/gen/a64routines.go)).
- *Data.* The compiled C and Rust request the start of each stored program of the main calls and, in verification, the entries to be read from stored tables. With IFMA, the inversion requests the stack that the call will clear.

Each entry of the table is the time of a call without these measures divided by the time of the same call as built, in the selection; the entries give P-384 before P-521 ([ahead.csv](../bench/results/tuning/ahead.csv)). When code and tables come from main memory, a second build of the same code differs by up to about 3%, so differences below about 5% are not resolved in that setting.

| | $[k]G$ from main memory | ECDH from main memory | $[k]G$, two cache levels displaced | $[k]G$, warm |
|---|---|---|---|---|
| Cascade Lake | 1.07; 1.02 | 1.08; 1.03 | 0.95; 1.00 | 0.97; 1.00 |
| Ice Lake | 1.78; 1.04 | 1.02; 1.02 | 1.15; 1.01 | 0.97; 1.01 |
| Sapphire Rapids | 2.07; 1.95 | 1.55; 1.34 | 1.19; 1.18 | 0.98; 0.99 |
| Emerald Rapids | 1.17; 1.91 | 1.07; 1.33 | 1.03; 1.16 | 1.01; 0.99 |
| Granite Rapids | 2.34; 1.33 | 1.08; 1.55 | 1.30; 1.09 | 0.97; 1.01 |
| Zen 4 | 1.97; 1.05 | 1.02; 1.03 | 1.02; 1.00 | 0.95; 0.99 |
| Zen 5 | 1.19; 2.21 | 1.08; 1.07 | 0.98; 1.03 | 0.98; 0.92 |
| Neoverse V2 | 1.42; 1.25 | 1.07; 1.04 | 0.94; 0.99 | 0.95; 0.99 |
| Neoverse N3 | 1.49; 1.25 | 1.06; 1.09 | 0.96; 0.99 | 0.90; 0.98 |

Routines with IFMA gain most, as their straight code is long and runs once: from main memory, such a routine for $[k]G$ takes 1.8 to 2.3 times as long without the measures. The programs, which reuse their handlers, gain at most a third. On Cascade Lake and Zen 3, $[k]G$ and ECDH gain at most 8%; on Ice Lake, $[k]G$ in ifma128 gains 1 to 2%. The cost falls on warm calls: up to 4% of a $[k]G$ on Intel's cores, and at most about a tenth where the text is loaded. On some cores there is also a cost when only two cache levels are displaced. The loads matter on the cores that use them: if prefetches replace them, $[k]G$ from main memory takes 1.72 times as long for P-521 on Zen 5, 1.36 times as long for P-384 on Neoverse V2, 1.33 times as long for P-384 on Neoverse N3, and 1.07 times as long on Zen 4. A call from main memory still takes 5 to 32 µs longer than a warm one ([appendix E](E-results.md#cold-and-spaced-calls)), so the measures remove only part of the wait.

The Go implementation has no prefetch instructions; in verification a [short loop of loads](../go/comb.go) reads ahead from the table entries. The point beyond which larger tables lose their advantage is traced in [chapter 5](05-fixed-base.md#table-size).

Two further points concern code that starts after other code. First, arranging code in the order in which it is used should also shorten a cold call. The shared assembly lays out the shared steps of its routines with IFMA in this way, and it does not place the parts for routines or for 512 bits on the lines that other calls fetch. Second, a small loop that runs after tens of KiB of other code starts with a micro-op cache and predictors that hold what that code put in them. So the order of an inversion loop is best chosen inside complete calls. The [order search](../code/small/tools/order/search.c) finds the stored orders of the shared assembly and takes each sample of the paired inversions from one run right after a key generation. In addition, inside a virtual machine `cpuid` traps to the hypervisor, so features should be detected once.

## Instruction scheduling

Even when warm code is delivered in time, it runs above the bound imposed by the ports and by the issue width, the number of micro-operations the core can start per cycle. Merely reordering independent instructions changes the gap. We observe three causes.

One is early port assignment. When an instruction that can run on several ports enters the core, it is bound to one of them according to slightly outdated counts of pending work. Instructions enter in groups as wide as the issue width, and the port an instruction receives depends on its position in the group. A single added no-op is enough to change every later assignment. A schedule found by timing is good only at its alignment relative to these groups, and whether it is good can also depend on its address within a cache line. The searches for [vector](../bench/ablations/search/README.md) and [scalar](../bench/ablations/scalar/anneal.c) test kernels vary both the alignment and the address.

Another is that a chain through a multiply-add and another instruction lasts longer than the sum of the two latencies. On Ice Lake and Granite Rapids, at 128 and 256 bits, the excess over that sum is 1.4 cycles for an integer addition and 2 for a shift. At 512 bits it is 2 and 3 on Ice Lake and around 4 on Granite Rapids, while on Zen 4 and 5 there is none ([timing loops](../bench/uarch/README.md#instruction-costs-on-x86-64)). When these delays are counted, a routine can be bound by its ports and by its critical path at the same time, and then there is little to gain from removing operations.

The last is that results of short latency wait behind long ones. An addition assigned to a multiplier's port cannot write back in any cycle in which a product finishes on that port. A carry chain that begins with `add` can be assigned to that port, but one beginning with `clc` and `adc` cannot, because `adc` executes on [other ports](01-problem.md#execution-ports-and-latency). A 6 × 6 word product runs in 49 cycles on Ice Lake with the first form and in 42 with the second. The order is reversed on Granite Rapids, with 37 cycles for the first form and 41 for the second ([rows](../bench/clock/README.md#other-processors)), so the search for scalar test kernels chooses the form for each sum and each core. The shared assembly fixes the start of each chain for all cores, and no chain starts with `clc`.

[Intel's manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel64-and-ia32-architectures-optimization.html) outlines these effects. For four-wide cores with eight ports, such as Skylake and Cascade Lake, [Abel and Reineke](https://doi.org/10.1145/3524059.3532396) (4.1.2) determine the port assignment rule. The search for vector test kernels has a [core model](../bench/ablations/search/model.c) that captures a simple form of the first two effects, and the measurements in [chapter 10](10-field-vector.md#measured-cost-per-multiplication) show how close the field multiplications come to their bounds.

Store-to-load forwarding can stand in for vector permutations. A store and subsequent loads at other offsets move limbs between lanes without touching a vector port. Forwarding supplies the data in around 7 cycles at 256 and 512 bits on the Intel cores and in 9 to 12 on Zen, provided every load is an aligned part of a single store. A load that straddles two stores stalls for 16 to 26 cycles ([timing loops](../bench/uarch/README.md#instruction-costs-on-x86-64)).

## SMT sibling threads

Often a virtual CPU is one of a core's two hardware threads, and the other thread may belong to a different tenant. An idle sibling leaves the whole core to our thread. As soon as the sibling becomes active, the reorder buffer is split into two halves and our thread receives less of the micro-op cache (Figure 11.5). While the sibling computes, it also occupies ports and takes its share of the issue width. When the sibling is busy, as it is at times on a shared host, the median time of key generation on P-384 in mulx with its routine rises on Ice Lake from 51 to 79 thousand cycles ([data](../figures/src/data/12-null.json), [chapter 12](12-search-measure.md#timing-on-a-shared-machine)). The frequency level and the wide units are shared at the level of the core as well ([Gottschlag, Khalil and Bellosa](https://arxiv.org/abs/2005.01498)), which exposes each thread to the transitions of the other.

The sharing bears on which optimizations are robust. When nothing else runs on the core, unused issue slots look free, and a search on hardware fills them with no-ops, copies and scalar work. All of these take time once the sibling is busy. An optimization that removes work, for instance the [eight-way batch](05-fixed-base.md#eight-way-batches), does not rest on idle slots and should retain its benefit, and one that fills idle slots may lose it. The searches for test kernels therefore [assign a cost to every instruction](12-search-measure.md#timing-whole-calls). The order searches of the shared assembly reorder the instructions already present, and add only spills on AArch64 and the idle instructions for Zen 5.

## Alternatives

| approach | drawback | might win if |
|---|---|---|
| 512 bits as the default | slower than 256 bits on Ice Lake and hardly faster for ECDH on Intel's later cores, while the reduced frequency slows other work | nothing else runs on the core and products come in runs of eight (Granite Rapids), or the core is a Zen 5 |
| avoiding a transition with a few no-ops or reordering alone | the core can execute past them, and the dense part remains (by argument) | the loop is latency-bound |
| pacing 512-bit code, or AVX2 on Cascade Lake | the threshold lies well below the rate of the multipliers, so pacing would slow the code more than the lower frequency does | vector and scalar products are finely interleaved (an idea) |
| code fitted to Ice Lake's threshold, run on Granite Rapids | there, loads and additions count as much as multiplications | the code is also below that core's threshold |
| AVX-512 build targets, vectorized loops | wide instructions in narrow code | calls are back to back |
| unrolled windows, inlined multiplications | the decoders deliver 16 bytes per cycle, and more code must be fetched when cold | the micro-op cache is larger, or the limit is issue width (the x86-64 routines for $[k]P$ in general registers inline their doublings) |
| no-ops, jumps and starts of carry chains chosen on an idle core | each takes up issue width, and a busy sibling shares it | no other thread uses the core |

## Implementation

The C, Rust and Go implementations choose widths and fences from the kind of core, the curve and the kind of call. The load affects this choice only through `FASTP_NARROW`, which the caller sets in C or Rust.

On x86-64 the C and Rust implementations choose their [backend](A-lifting.md#choice-of-backend-in-c-and-rust) according to the core. They select ifma on cores with AVX-512 IFMA. On AMD's remaining cores they select avx2, whose multiplications do not lower the clock on [Zen 3](#zen), and on Intel's remaining cores they select mulx. The Go implementation has no backend for `mulx`, and uses AVX2 multiplications on Cascade Lake too. All of these use 256-bit registers, except mulx on P-384, and are exposed to the warm-up period on cores that power down their wide units. After 1 ms of sleep, key generation on P-521 needs 53 µs on Cascade Lake, compared with 34 µs back to back, and ECDH on P-384 needs 103 µs on Ice Lake, compared with 35 µs ([data](../bench/results/small.csv)).

On cores with IFMA, all three implementations multiply four elements in parallel within 256 bits. Each also has a second form for runs of eight in 512 bits, and paces the multiplications with an `lfence` that is enabled by a flag. The flags follow from the model number that CPUID reports, which a hypervisor [may change](../bench/results/SUMMARY.md#hosts-and-processes), and from the kind of call ([cpu.c](../code/small/c/cpu.c), [curve.c](../code/small/c/curve.c), [ifma_amd64.go](../go/ifma_amd64.go)). The settings are given in the two tables below, which use the following terms:

- A *block* is one run of the multiplication code. In C and Rust its fence is placed [before the multiplications on P-384 and after them on P-521](../code/small/gen/ifma.go), and in Go it is placed after them.
- The *calls on stored tables* are ECDH with [stored peer tables](04-variable-base.md#stored-peer-tables) (comb tables kept for a peer's point), verification with [per-key tables](08-verification.md#per-key-tables), and key generation and signing where no routine computes $[k]G$.
- *V* is verification with per-key tables on P-521.
- *F*, in C and Rust, is two of the [further calls](../code/small/C.md#further-calls): decompression of sixteen points at a time, and most of a batch of claims.
- *D* is a fence in the doubling loop. In C and Rust it is placed at [the head of the loop](../code/small/gen/ifmaloops.go), in every turn on P-384 and in every second turn on P-521. In Go it is used only on P-521 and is placed at the end of both blocks of every fourth doubling, which gives one fence for every two doublings.
- A routine with IFMA has a part *in lanes*, in which it performs its steps on four or eight points in parallel, and its last part is a *chain* of doublings and additions on one point. The table lists the main fences of each such routine.

| C and Rust | 512 bits | fences in handlers | routines with IFMA, and their fences |
|---|---|---|---|
| Zen 4 | the paired inversions of signing | none | $[k]G$ on P-384: none |
| Zen 5 | runs of eight, the loops of doublings and of 16 or more [column steps](04-variable-base.md#one-sign-per-base), and the paired inversions | none for the clock; one at the start of each of the two loop handlers | P-521: none in $[k]G$ in 512 bits |
| Granite Rapids | P-521's calls on stored tables; F | D; every block in V | $[k]G$ on P-384, $[k]P$ on P-521: none |
| Emerald Rapids | P-384's calls on stored tables; F | D; every block in P-521's calls on stored tables and in P-384's verification with per-key tables | P-521: in $[k]G$ as on Sapphire Rapids; in $[k]P$ every second block before the chain |
| Sapphire Rapids | no | D; every block, except in P-384's calls on stored tables | P-384: none in $[k]G$; in $[k]P$, two in each doubling that makes the bases, every third step in lanes, and one in each doubling and each addition of the chain. P-521: every block in lanes and each doubling of the chain that is not followed by an addition; in $[k]G$ also every sixteenth step |
| Ice Lake servers | no | none | $[k]G$ on P-384: none |
| other Intel cores | no | D | $[k]G$ on P-384: none |

The assignment of routines to cores, with or without IFMA, is listed [with the routines](../code/small/MACHINE.md#routines). On Sapphire and Emerald Rapids, verification on P-521 computes $[k]P$ with its routine and the multiple of $G$ with the comb, because running the two routines with nothing between them would lower the clock. The settings of the Go implementation are given below.

| Go | 512 bits | fences |
|---|---|---|
| Zen 4, Zen 5 | yes | none |
| Granite Rapids | yes | D; every block outside the loops in V |
| Emerald Rapids, Ice Lake, other Intel cores | no | D; every block outside the loops in P-521's calls on stored tables |
| Sapphire Rapids | no | P-521: every block; P-384: the blocks of every second doubling and column step |

These settings were found by timing this code and need to be determined again if it changes. The rows for other Intel cores give a default.

A [mispredicted path](#unintended-512-bit-instructions) could still lead to a 512-bit instruction when 512 bits are switched off. The shared assembly branches past the wide handlers, but they are placed close enough that they can be executed speculatively when that branch is mispredicted. Only the two loops in 512 bits begin with a fence, and the fence is followed by four or more other instructions. However, when the 512-bit instructions are replaced by no-ops on Ice Lake, neither the time of $[k]G$ and ECDH nor the clock after them changes ([hold-blank.csv](../bench/clock/results/ice-lake-8375c/hold-blank.csv)). The ifma128 backend has a separate interpreter, which has no branch to a 512-bit handler. Runs that clear nothing exit through a branch that skips clearing code in 256 bits, and a mispredicted call by address can still end up in another backend. The Go implementation makes the choice in Go, through a function value that is nil when 512 bits are off.

With IFMA, both the shared assembly and the Go implementation zero registers 16 to 31 using 128-bit instructions; under [`GOEXPERIMENT=runtimesecret`](../go/README.md#clearing) the Go runtime (1.27) clears them with 512-bit moves at the end of a call.

Many straight pieces of the shared assembly run in [orders found by timing](../code/small/gen/README.md#orders), described in [chapter 12](12-search-measure.md). All cores that run a piece share one order; alignment and padding are not searched for speed.
