# 8. Signature verification

Because verification handles only public data, it may branch, read tables by address and run in variable time. Its cost is dominated by the doublings for the multiple of the public key. There is one doubling for each bit of the scalar, and each depends on the one before it. Dropping constant time saves none of them. The larger gains come from fewer doublings. Fewer doublings need either data stored for a recurring key or the full point $R$, which Schnorr signatures carry and ECDSA signatures do not. Under a new key, ECDSA verification performs the full number of doublings unless the signer fixes the parity of $R$.

The gain from a method depends on where the doublings are. A *chain* is a single run of doublings with additions of table entries in between, and on a chain scalars of half the length halve the number of doublings. For a new key, our [C and Rust implementations](../code/small/README.md) and our [Go implementation](../go/README.md) instead build a [comb with six teeth](04-variable-base.md#one-sign-per-base), except on cores where the C and Rust implementations verify with [routines](#variable-time-double-scalar-multiplication) (whole scalar multiplications in assembly). On P-384, 320 doublings produce the teeth and 64 column steps $R\leftarrow2R+T$ follow. On P-521 the counts are 435 doublings and 87 column steps. When two points share the six teeth, as the key does with the point $R$ of a signature or with a stored multiple of the key, each point is doubled for its own three teeth, one after the other. This leaves 256 doublings on P-384 and 348 on P-521, while the column steps are unchanged.

For the comb this means that half-size scalars and one stored multiple give small gains, and that a guessed parity of $R$ gives none once the cost of its square root is included. The large gains come from five stored multiples, which remove the doublings for the teeth, and from per-key tables and batches, which remove nearly all doublings. An [experiment](../bench/ablations/verification/README.md) runs the chain forms on the same arithmetic. For each method, the table states where it runs (in [the terms of chapter 1](01-problem.md#implementations)) and its speedup on the comb and on a chain.

| method | needs | runs in | over the comb | over the call as detected | on a chain |
|---|---|---|---|---|---|
| [variable time](#variable-time-double-scalar-multiplication) | tables of $G$ read by address | main calls; sparse windows: experiment | 1.03 to 1.08 | | 1.04 to 1.15 |
| [precomputed multiple of the key](#a-precomputed-multiple-of-the-key) | one point stored beside the key | further call | 1.07 to 1.12 | 0.64 to 1.11 | 1.41 to 1.55 |
| five precomputed multiples | five points stored beside the key | further call | 1.5 to 2.1 | 0.98 to 1.99 | |
| [per-key tables](#per-key-tables) | 96 to 220 KiB for the key (Go: 192 to 440 KiB) | main calls | 3.9 to 5.4 | 2.7 to 4.8 | |
| [half-size scalars](#half-size-scalars) | $R$ in the signature, here in full | further call | 1.04 to 1.12 | 0.64 to 1.10 | 1.40 to 1.54 |
| [half-size scalars for ECDSA](#half-size-scalars-for-ecdsa) | a signer who fixes the parity of $R$ | further call | 0.68 to 1.02 | 0.48 to 0.95 | 1.18 to 1.37 |
| [batch of 64](#batch-verification) | $R$ in the signatures, here in full; fresh random weights | further call | 3.7 to 5.6 | 2.9 to 4.8 | |

*Speedups over an ordinary ECDSA verification in the C implementation, in warm calls on thirteen server cores ([measurements](../bench/ablations/verification/README.md)). "Over the comb" covers every backend of each core with [routines](../code/small/MACHINE.md#routines) switched off. "As detected" uses the backend and the routines selected by detection. The further calls and per-key tables use no routine, so the low ends of the ranges are cores on which routines speed up the ordinary call. The last column compares the forms of the experiment with its full-length chain, each with $G$ added by its comb, on six of the cores. The first row compares constant with variable time, for the comb on Ice Lake, Granite Rapids and Zen 4 ([measurements](../bench/ablations/double-base/README.md)).*

All of these methods use [a fast path and a complete path](#fast-path-and-complete-path). The fast path skips tests wherever a cheap check can expose a wrong result afterwards. If that check fails, slower exact code takes over. For a batch, that code checks each of its signatures separately.

Two limits follow for a caller. Stored points and tables are not checked against the key, and incorrect ones let invalid signatures through. A malicious sender cannot alter the verdict (for a batch, except with a small probability), but [can force a call to take](#worst-case-inputs) longer: an ECDSA verification in C can take 1.6 to 3.9 times as long as a typical one. Calls with stored data and batches suffer a larger relative slowdown, since their normal time is shorter; the same is true of the Go implementation, whose complete path is `crypto/ecdsa`.

Most of this is not specific to P-384 and P-521. A checked fast path works for any computation on public data whose result is faster to check than to compute exactly. Half-size scalars, column sums (sums of the points added at one doubling), batches and [a recoding](#column-sums-off-the-critical-path) that places the digits of $G$ at columns already occupied all apply to [any Schnorr-type signature](#signatures-that-include-r) in a group of prime order. That recoding is a [count only](01-problem.md#implementations).

If no other implementation is mentioned, timings are warm timings of the C implementation on the server cores of the table, taken in [bench/ablations/verification](../bench/ablations/verification/README.md). They are as detected unless the text says "without routines", which covers all backends ([chapter 1](01-problem.md#timing-settings)). A check or an equation with a Lean proof carries a link to that proof under the mark Lean, which refers to a theorem that Lean's kernel accepts on the standard axioms ([chapter 1](01-problem.md#notation-and-conventions)). The [last section](#proofs-of-the-code) states the theorems about the code.

## ECDSA

An ECDSA signature under the key $A$ on the digest $e$ consists of a pair $(r,s)$ of non-zero residues modulo the group order $n$. Let $k_1=e/s$ and $k_2=r/s$. The signature is valid if

```math
R=[k_1]G+[k_2]A \ \text{ is finite and }\ x(R)\equiv r \pmod n .
```

An ECDSA verification comprises a double-scalar multiplication, an inversion modulo the group order and a comparison. With the generator $G$ fixed, $[k_1]G$ draws on precomputed tables and gets by with few doublings. The key $A$ is usually new, in which case $[k_2]A$ needs the full number of doublings.

The remaining work of verification is light. Verification inverts $s$ modulo $n$ once, by [divsteps](07-inversion.md#divsteps), and never inverts modulo the field prime $p$. The inversion and the two products take 0.9 to 4.0% of a verification by the comb. In Jacobian coordinates $R=(X,Y,Z)$ has $x$-coordinate $X/Z^2$. For $Z\ne0$ we compare $X$ with $rZ^2$ and, when $`r+n<p`$, with $(r+n)Z^2$, and accept on a match with either ([Lean](../proofs/NistP/Protocol/Compare.lean)). The verifier must hash the message itself, for the reason set out in [appendix A](A-lifting.md#caller-responsibilities).

The simplest way to compute $R$ is the constant-time double-scalar multiplication of [chapter 4](04-variable-base.md#double-scalar-multiplication), whose running time is independent of the input. As an [experiment](../bench/ablations/double-base/README.md), a verification that uses it takes 1.01 to 1.08 times as long as the ordinary call, with or without routines. The implementations use the same parts (a comb for $G$ and a table built for $A$) but add the points of both in [one sum](#variable-time-double-scalar-multiplication), which may fail. On some cores, C and Rust compute the two multiples by routines and add the results.

In elapsed time, verification in the C implementation is 1.3 to 5.5 times as fast as in AWS-LC on Ice Lake and 1.2 to 4.0 times as fast on Zen 3, depending on the backend (Figure 8.1; both run in the same processes). On Ice Lake, the variable-time double-scalar multiplication in AWS-LC takes 609 thousand cycles on P-384 and 888 thousand cycles on P-521, excluding the rest of the call ([results](../bench/results/headline.csv)).

<img src="../figures/08-verify.png" width="540" alt="Bars of microseconds per ECDSA verification, back to back, for P-384 and P-521, on one scale; the speedup over AWS-LC is 1.2 to 5.5. Ice Lake: AWS-LC 208 and 346, portable 160 and 235, mulx 105 and 156, ifma128 62.8 and 102, avx2 93.7 and 129, ifma 38.2 and 63.0. Zen 3: AWS-LC 197 and 342, portable 162 and 232, mulx 111 and 162, avx2 82.0 and 108, with routines 56.2 and 86.4. On Zen 3 the routines find both multiples in floating point on P-384, and on P-521 they find [k]P by paired windows.">

*Figure 8.1. ECDSA verification in AWS-LC 5.12 and in [backends](../code/small/MACHINE.md#backends) of the C implementation, whose calls also decode and validate the key, on Ice Lake and Zen 3 ([results](../bench/results/small.csv), rows of the run *builds*). No routine takes part on Ice Lake.*

## Fast path and complete path

The fast path evaluates incomplete formulas and calls untrusted procedures, then checks what they produce. Whenever a check fails, exact code redoes the step or the call. The verdict depends on the checks, the formulas and the complete path, and on nothing else. The untrusted procedures only have to halt and stay inside their arrays. Proofs at the level of scalars and points cover the fast path on a chain ([Lean](../proofs/NistP/Protocol/Vartime.lean)) and the way the two paths combine ([Lean](../proofs/NistP/Protocol/VartimeApi.lean)). For the comb, the cases are those of [the implementations](#implementation). Theorems about the code proper come [at the end of the chapter](#proofs-of-the-code).

The incomplete addition formulas fail when their inputs have the same $x$-coordinate. [Chapter 6](06-exceptions.md) excludes this for multiples of one point, with a choice of digits and a proof. No such proof exists when one chain adds multiples of both $G$ and $A$, since $A$ is chosen by the sender ([Lean](../proofs/NistP/Scalar/WindowDouble.lean)). A failure can be detected, though. Each addition multiplies $Z$ by the difference of the two $x$-coordinates. A failed addition thus sets $Z$ to zero, and because every later step multiplies $Z$ by some value, [it stays zero](06-exceptions.md#public-inputs). The chain needs no tests along the way: if $Z\ne0$ at the end, every step was correct ([Lean](../proofs/NistP/Protocol/Sticky.lean)). In a comb the [common denominator](03-addition.md#scales-and-isomorphic-curves) $F$ has the same role. Every [level](03-addition.md#levels-and-trees) of additions and every column step multiplies $F$ by its differences.

Nothing follows from $Z=0$. As a result the fast path has three outcomes: accept, reject and inconclusive. An inconclusive call is settled by the complete path. The complete path is code that is correct on every input, such as the constant-time double-scalar multiplication or [two separate multiples and one tested addition](#implementation). The comparison must come after the test $Z\ne0$, because the mixed addition of a point to itself returns $(0,0,0)$, and this triple satisfies $X=rZ^2$ and every other comparison by cross-multiplication.

For other steps, too, a check is cheaper than exact computation. One multiplication suffices to check an inverse that a fast heuristic has returned ([chapter 7](07-inversion.md#square-roots-and-public-values)). Scalar recoding and carry propagation get the same treatment.

A comb reads its digits at fixed places, but a chain with sparse windows needs a recoder. From the scalars, the recoder produces a list of steps for the chain, and every step is a bit position, a table, an index and a sign. Walking the list once confirms that the positions are in order, that each index lies within its table, and that the digits add up to the scalars. The chain then computes the correct sum no matter how the list came about, a fact proved in [Lean](../proofs/NistP/Protocol/Steps.lean), so the recoder is not required to be correct. As long as the recoder is correct, tests on values cannot reveal a missing check, so the [experiment](../bench/ablations/verification/chain.h) that runs such chains is [tested](../bench/ablations/verification/chains.c) with a spoiled list for each part of the check. A spoiled list makes the call inconclusive, and with that part of the check switched off, valid inputs are refused, which shows that the part is needed.

The final carries and the final correction of a field multiplication sit on the critical path of every squaring, but on random operands they rarely change the result. A square root (one is needed for a compressed point) can omit them, since the root is squared as a check anyway. In an [experiment](../bench/ablations/verification/squarings384.h) for P-384 on six words, the carries omitted from a squaring matter roughly once in $2^{32}$ squarings. Where no later check applies, as on the chain, the carry out of the top word can become a branch, taken roughly once in $2^{64}$ squarings, or a flag that forces $Z=0$ and renders the call inconclusive (count only; [derivations and counts](arguments/rare-carries/README.md)). On six cores, omitting the carries shortens a squaring by 12 to 18%, and branching shortens it by 8 to 18% ([measurements](../bench/ablations/verification/README.md#square-roots)). The C, Rust and Go implementations propagate carries exactly, even on public values.

Each untrusted step is paired with its check in the table, where $f(x)=x^3-3x+b$ is the right side of the curve equation. The last two rows are taken up under [signatures that include R](#signatures-that-include-r), where $c$ is the challenge.

| assumption of the fast path | check | runs in |
|---|---|---|
| no addition runs into an exceptional case | $Z\ne0$ at the end | main calls, further calls |
| points over a common denominator differ in $x$ | the product of the differences is nonzero, or is multiplied into $Z$ | main calls, further calls |
| the recoder finds the digits | the digits sum to the scalars | experiment |
| a fast heuristic finds an inverse | a single multiplication | [experiment](../bench/ablations/divsteps/README.md) |
| no carry was lost in a square root | $y^2=f(x)$ | experiment |
| an approximate Euclidean algorithm finds short scalars $u$, $v$ | $vc\equiv u$, $v\ne0$, lengths | further calls |

The experiments recompute exactly any square root that lost a carry and any inverse that fails its check. Every other failure leads to an inconclusive outcome and a run of the complete path. Figure 8.2 shows the checks for [a signature that includes R](#signatures-that-include-r): the further call `fastp_decompress` completes the points $A$ and $R$, and `fastp_check_claim` then checks the *claim* $[s]G=R+[c]A$. These roots are exact, so a failed check there rejects. Plain ECDSA uses no roots or short scalars. The complete path is drawn after the last check, the costliest case.

<img src="../figures/08-paths.png" width="540" alt="A time axis from 0 to 2.25, in units of a verification on an ordinary input on Ice Lake. The fast path is a grey bar from 0 to 1 in four segments: square roots for A and R (0.23), checked by y squared = f(x), else reject; doublings and a table over one denominator (0.41), whose differences are multiplied into Z; lattice reduction (0.04), checked by v c = u and the lengths; the sum with incomplete additions (0.32), checked by testing that Z is non-zero. The bar ends in accept or reject. A red line labelled inconclusive leads down from the last two checks to a red bar, the complete path, which starts at 1 and ends between 1.9 and 2.25. It too ends in accept or reject. Below, ten dots give the slowest input tested for each backend, from 1.9 to 2.2 on P-384 and from 2.0 to 2.25 on P-521.">

*Figure 8.2. Checks in a verification with [half-size scalars](#half-size-scalars), on Ice Lake, with segments measured on P-521 in the backend ifma, together with the [slowest inputs](#worst-case-inputs) found for each backend. All times include the two roots.*

<details><summary>Carries in square roots and on the chain</summary>

IFMA multiplies limbs of 52 bits, and ten of them come to 520 bits, one bit short of what P-521 requires. Even so, this [experiment](../bench/ablations/verification/squarings521.h) computes a square root with no eleventh limb. Signs do not matter in a chain of squarings, and flipping every bit of a value negates it modulo $2^{521}-1$, so when bit 520 is set the value can be complemented.

When terms of a square wrap around they pick up the factor $2^{520}=1/2$, and we iterate $y\mapsto2y^2$ to clear the half. For the root of $f=f(x)$ the starting value is $2f$, and the power of two left after 519 steps is 1: its exponent $2^{520}-1$ is a multiple of 521, and 521 is the order of 2. On ten limbs, a squaring is 55 limb products, down from 66, plus one carry step applied to all limbs in parallel. That step overflows once in about $2^{45}$ squarings on random values, but [chosen values](arguments/rare-carries/README.md#chosen-inputs) force an overflow. In four lanes, such a step takes 0.73 to 0.82 of the time of an exact step on eleven limbs (Ice Lake, Granite Rapids, Zen 4), and [a second program](../bench/ablations/methods/roots.c) measures 0.81 to 0.95 on these cores and on Zen 5.

A chain can make the same kind of guess. The top limb can take its carry before the full carry chain below it has finished. A flag records a wrong guess and makes the call inconclusive. The guess is exact for a product on ten limbs unless the low 53 bits of the top column are within 36 of $2^{53}$ ([Lean](../proofs/NistP/Field/Variants.lean)). This is a count only.

When $y^2=f$ the root is accepted. Since $p\equiv3\pmod4$, the equality $y^2={-f}$ certifies that there is no root ([Lean](../proofs/NistP/Formulas/PublicInput/Root.lean)), so such an $x$ is refused immediately. Any other outcome means that a carry was lost, and the [experiment](../bench/ablations/verification/roots.c) then recomputes the root with exact carries. If the root is [combined with an inversion](#point-decompression), $y=0$ signals a zero denominator and the outcome is inconclusive.

</details>

## Variable-time double-scalar multiplication

Variable time yields only a modest gain, since the doublings get no fewer. With public scalars, three classical savings become available. Interleaving the multiples of $G$ into the chain that computes $[k_2]A$ removes the need for separate doublings for them (Straus; Möller's interleaving). Sliding windows skip over zeros, which cuts the number of additions. Table entries can be loaded directly by address rather than through a scan of the table. None of this removes the doublings for $A$, and the $G$ part is already the smaller share.

The shared method adopts the first and the third saving. The comb for $G$ has a [public layout](05-fixed-base.md#c-rust-and-go-implementations) of 6 or 8 columns in C and Rust, with tables of 128 or 256 points, far more than a scan could read at an acceptable cost. Its entries are read by address and summed in trees, and one more level adds these column sums to the lowest columns of the comb for $A$, so that both scalars share the column steps. The table of $A$ has 32 entries. C and Rust scan it as they do in their ECDH, while Go reads it by address. The inversion of $s$ stops as soon as it is done.

On cores that have a [routine](../code/small/MACHINE.md#routines) for $[k]P$, or the two routines [in floating point](#floating-point), C and Rust verify with routines. They compute $[k_2]A$ and $[k_1]G$ independently, $[k_1]G$ either by a routine or by the comb for $G$, and then add the two results with one incomplete addition. The routines on integers are the same constant-time routines that ECDH and signing run, so on this path variable time enters only in the lookups for $G$ and in the inversion.

The constant-time double-scalar multiplication takes 2 to 8.5% longer than the sum formed in verification, with the largest differences in portable and ifma ([measurements](../bench/ablations/double-base/README.md) on Ice Lake, Granite Rapids and Zen 4). In mulx and avx2, a verification in constant time and the ordinary one differ in time by at most 5%, a margin that we [treat as equal](12-search-measure.md#comparing-forms). There constant time would do just as well, while variable time needs more programs and a second set of tables for $G$. A larger gain comes from [floating point](#floating-point), arithmetic that secrets may not use.

The [experiment](../bench/ablations/verification/chain.h) carries out verification with a chain, and in it fixed windows read by scans take 1.04 to 1.15 times as long as sliding windows (about 0.02 of this is due to how the experiment builds its tables). A chain can draw sparse odd digits from a wide table of odd multiples of $G$, or it can leave $G$ to its comb and add the result once. The experiment runs both, with 128 odd multiples, and the second form takes 0.89 to 0.98 of the time of the first. The table of $A$ is left at its [scale](03-addition.md#scales-and-isomorphic-curves) $F$, while the entries for $G$ are affine. The experiment spends two multiplications to rescale each entry that it adds, so no table is inverted. A single multiplication suffices if the mixed addition scales the entry by powers of $ZF$ instead of $Z$, which is how libsecp256k1 does it (count only).

Only ratios between chains measure a method. The chain is a program of the [bytecode interpreter](../code/small/MACHINE.md#bytecode-programs) in which each product and sum is an instruction, while the comb runs its doublings as single instructions, and in every backend except portable runs its steps the same way. For the ordinary call `fastp_verify` without routines, the ratio of its time to the time of the chain that leaves $G$ to its comb is 0.85 to 0.98 in portable, 0.27 to 0.47 in avx2, ifma128 and ifma, and 0.65 to 0.81 in the other backends.

Three more ways to incorporate $G$ are counts only:

- As the windowed counterpart of the shared columns above, a chain can add the eight column sums of a comb for $G$ during its last eight doublings.
- A [run-time comb](04-variable-base.md#run-time-comb) with wider digits can include $G$ in each of its columns, from tables with teeth at the bit positions of a column. On P-384, with eight bases $[2^{48i}]A$ and 24 columns of two bits, there are two such tables, with the eight teeth $192j+(0,1,48,49,96,97,144,145)$.
- With four bases and four-bit digits, two such tables give each column two affine points in addition to the four points of $A$. The level that adds the first two sums for $A$ can add these points too, [directly at its scale](../formulas/catalogue/shipped/minus-twelve-sums-six-affine.formula).

The inversion of $s$ could be hidden as well. A run-time comb needs the scalar only after the doublings for its teeth, and during those doublings the general-purpose registers are free in vector code. The inversion could run in that gap, using fewer divsteps than the worst case needs and checking the inverse with a multiplication. If it used 816 divsteps on P-384, about two random inputs in a million would fail the check ([count](arguments/divstep-rules/out/tail.txt)). No code does this, since the interpreter runs a single instruction stream. The share of the inversion given [above](#ecdsa) is an upper bound on the gain.

<details><summary>Window recodings</summary>

Okeya, Schmidt-Samoa, Spahn and Takagi ([2004/195](https://eprint.iacr.org/2004/195)) write $k=2k-k$ bit by bit, and windows taken over the resulting signed bits are as sparse as a non-adjacent form. The recoder of the experiment starts its sliding windows at the low end. Two refinements are only counted. Taking the windows from the top, as their paper does, makes the first window full and saves about three doublings with tables of 16 entries for $A$ and 256 for $G$ on P-384, or of 32 for $A$ and 128 for $G$ on P-521 ([counts](arguments/verification-counts/out/chains.txt)). Möller's fractional windows ([ICISC 2002](https://doi.org/10.1007/3-540-36552-4_21), [ICISC 2004](https://doi.org/10.1007/11496618_11)) admit any odd digit bound, letting a table grow to the size of its memory budget: on P-521, 32 KiB hold [227 entries](arguments/verification-cases/out/cases.txt) of 144 bytes, and the largest digit becomes 453 rather than 255.

</details>

### Floating point

Public values may pass through instructions whose time depends on their operands. On Zen 2 and Zen 3, which lack IFMA, [two routines](../code/small/gen/open384.go) compute both multiples on P-384 [in doubles](10-field-vector.md#double-precision-floating-point), using eight limbs of 48 bits in four lanes and fused multiply-adds. Each routine sums table entries in columns, four columns in parallel, with digits as indexes, and then runs $R\leftarrow4R+T$ from the top column down. Each has a single base point, so no step can fail ([Lean](../proofs/NistP/Routines/Doubles/Main.lean)). Verification by the comb in avx2 takes 1.67 times as long on Zen 2 and 1.46 times as long on Zen 3 ([results](../bench/results/small.csv)). The two routines run in a separate interpreter, and [no entry for secrets reaches them](../code/small/MACHINE.md#verification-in-floating-point).

## A precomputed multiple of the key

For a reused key, a single stored point cuts a chain in half, and a few stored points replace the doublings for the teeth of a comb. The verifier must derive the points itself: the code checks only that they lie on the curve, and [an incorrect one](arguments/verification-cases/README.md#a-wrong-precomputed-multiple) lets false signatures pass.

Here $h$ is roughly half the bit length, and $k_2=\ell+2^h\ell'$ is split into a low part $\ell$ and a high part $\ell'$. If $A'=[2^h]A$ is stored, then

```math
[k_2]A=[\ell]A+[\ell']A' .
```

Both parts are half as long as $k_2$ and share a single chain of doublings. Splitting $k_1$ likewise, with a second constant table for $G'=[2^h]G$, gives four half-length scalars on a chain of half the length. Since the number of additions hardly changes, the speedup falls short of a factor of two. The [experiment](../bench/ablations/verification/chain.h) runs this form; it is 1.37 to 1.47 times as fast as its full chain, or 1.41 to 1.55 times as fast when $G$ still uses its comb.

In a comb the stored points are teeth. The [further call](../code/small/C.md#further-calls) `fastp_verify_multiples` accepts 2, 3 or 6 points, with the key as the first point, and each point supplies its share of the six teeth. With two points, $h$ is 192 on P-384 and 261 on P-521. The doublings for the teeth fall from 320 to 256, 192 or 1 on P-384, and from 435 to 348, 261 or 1 on P-521; the one that remains gives the [start](06-exceptions.md#starting-from-2p) $2A$ of the column steps. The table, the column steps and the comb for $G$ are unchanged ([Lean](../proofs/NistP/Small/Extra/Bases.lean) for the verdict). Relative to the comb, the speedup is 1.07 to 1.12 with two points, 1.16 to 1.27 with three points and 1.5 to 2.1 with six points. The six points occupy 576 bytes on P-384 and 792 bytes on P-521. Where routines verify, a call with two or three points, and on Zen 2 even one with six, can be slower than the ordinary call (Figure 8.3).

<img src="../figures/08-stored.png" width="540" alt="Two dot charts, P-384 and P-521, with a row for each of thirteen cores, on a logarithmic axis from 0.5 to 2 relative to an ordinary ECDSA verification on the same core, with a dark line at 1. Green squares for five stored multiples are at 0.50 to 0.69, except for P-384 on Zen 2 (1.02) and Zen 3 (0.86). Green squares for two stored multiples are at 0.80 to 1.03 and those for one at 0.90 to 1.15, with the same exceptions (1.42 and 1.56 on Zen 2, 1.22 and 1.34 on Zen 3). Orange dots for a correctly guessed sign of R lie to the right of the line everywhere, at 1.05 to 1.47, and at 2.07 on Zen 2 and 1.82 on Zen 3 for P-384.">

*Figure 8.3. Verification with stored multiples of the key and with [a correctly guessed sign of R](#half-size-scalars-for-ecdsa), as a ratio to ordinary ECDSA verification as detected, timed by [further.c](../bench/ablations/verification/further.c).*

The signer needs no changes. A point of this kind is cached by Möller and Rupp ([2007/470](https://eprint.iacr.org/2007/470)).

## Per-key tables

When more memory is available, comb tables let a reused key be treated like $G$, eliminating almost all doublings. Each entry of a [comb](05-fixed-base.md#signed-combs) holds a sum of widely spaced multiples and thereby covers many bits of the scalar. One doubling separates adjacent columns, and a larger table has fewer columns. [Lim and Lee](https://doi.org/10.1007/3-540-48658-5_11) (section 4) use a single comb for both $G$ and the key in the same way.

In the C and Rust implementations, key preparation ([`fastp_prepare_key`](../code/small/c/curve.c) in C) writes a comb in the [public layout](05-fixed-base.md#c-rust-and-go-implementations), which is the same layout $G$ uses for verification. It consists of six or eight tables across 6 or 8 columns and holds between 768 and 1,280 points. The caller supplies 220 KiB of storage, sized for the largest backend. The Go implementation chooses [its layouts](../go/ecdsa.go) based on the backend, with between 4 and 8 columns and between 1,536 and 3,328 points.

In C, with tables of 96 to 220 KiB, verification is 2.7 to 4.8 times as fast when every call uses the same key, and 2.4 to 4.6 times as fast when each call uses one of 256 keys, whose tables together exceed the second-level caches. Building the tables takes the time of 5.0 to 7.5 verifications, and that time is recovered after 6.5 to 12 verifications ([ranges](../bench/ablations/verification/ranges.txt)). The Rust implementation gains similarly ([measurements](../bench/results/small.csv); [times of building](E-results.md#building-tables)). In Go, building the tables of a key takes the time of [10 to 42 verifications](../go/README.md#memory) that do not use tables.

Like the key, the tables must be trusted. The C implementation checks only a stamp that identifies the backend and the layout, and the Rust implementation only the backend, the layout and the number of words. The tables need integrity protection, or must be recomputed from the key and compared: with wrong tables false signatures can pass, and the tables of another key let every signature under that key pass.

A column is a tree over one entry from each table of both combs, and so over 12 or 16 points in the C and Rust implementations. The scalars are public, so entries are read by address. The [column steps](04-variable-base.md#one-sign-per-base) combine the columns. Points of $G$ and of $A$ meet from the first level on, and they can collide, because the key may be any multiple of $G$. The proofs of [chapter 6](06-exceptions.md) do not cover this case, but the final check does. Every denominator divides the final $Z$, so a collision results in $Z=0$, and the complete path decides. The C and Rust implementations then run their verification without tables, and the Go implementation passes the signature to `crypto/ecdsa`. An addition or a step that fails gives a relation $[a]G+[b]A=O$ in which $a$ and $b$ follow from the two scalars and are not zero modulo $n$, so whoever reaches this case can compute the private key (Lean for a model of the Go implementation, [overview](../proofs/NistP/GoSmall/README.md)).

Smaller tables need less memory but more columns. The following layout has been counted but not implemented. A table of $t$ teeth spans $t$ bits of the scalar and stores $2^{t-1}$ points. With two tables for $A$ and two for $G$ in the same layout, every column is a sum of four points. For P-384 the layout uses 24 columns and tables of 8 and 8 teeth, which together hold 256 points, or 24 KiB. For P-521 it uses 36 columns and tables of 8 and 7 teeth, which hold 192 points, or 27 KiB. When the columns are joined by [doubling as two sums](03-addition.md#doubling-as-two-sums), the P-384 sum needs 917 multiplications: 13 for the first column, [39 for every subsequent column](../formulas/catalogue/common/column-4-prepared-31m8s.formula) and 7 at the end. A model of this sum over 24 columns, each made of four given points, uses [a column formula with the same 39 multiplications](../formulas/catalogue/shipped/offset-column.formula) ([Lean](../proofs/NistP/Cores/KeyOffset/Model.lean)). In vector code, which the count and the model do not cover, each lane can handle a run of neighbouring columns, and a short chain joins the sums of the lanes at one scale. A lane that is one column short finishes with a column $S,T,-S,-T$ of fixed points, which only doubles its sum.

## Worst-case inputs

A sender can steer a call onto the complete path on purpose. The verdict is still correct, but the time of the call is then the sum of the times of all its paths.

In the ECDSA case the sender generates its key $A=[d]G$ itself and sends $r=-e/d$, a value for which the sum $R$ vanishes. The C and Rust implementations bound the work. They run the routines on a core that has them, then the comb, then the two multiples apart, each at most once (the multiple of the key twice if the two are equal). A call with stored data or short scalars first runs a fast path specific to such calls. A valid signature under a key made for it goes down every path: a column of $G$ meets one of the key, and the two multiples are equal. The table gives the slowdowns in C.

| call | without routines | as detected |
|---|---|---|
| ECDSA, vanishing sum | 1.34 to 1.45 | 1.3 to 3.4 |
| ECDSA, every path | 1.58 to 1.77 | 1.6 to 3.9 |
| [half-size scalars](#half-size-scalars) | 2.2 to 2.5 | 2.25 to 2.4 |
| [a guessed parity](#half-size-scalars-for-ecdsa) | 2.1 to 2.8 | 2.1 to 3.5 |
| one precomputed multiple | 2.7 to 3.0 | 2.7 to 3.9 |
| five precomputed multiples | 3.5 to 4.5 | 3.5 to 5.9 |
| per-key tables | 6.5 to 8.6 | 6.5 to 13 |
| [batch of 64](#batch-verification) | 9.2 to 13 | 9.2 to 12 |

*Time of a chosen input relative to an ordinary one; in the rows after the first, the chosen input is the slowest found ([inputs and measurements](../bench/ablations/verification/README.md#chosen-inputs)).*

These are the slowest inputs that we know, and the ratios are not upper bounds. The complete path does not change, so the faster the fast path, the higher the ratio: without routines, the slowest input for per-key tables takes 1.55 to 1.71 times as long as an ordinary verification without them, and a claim in the slowest batch takes 2.3 to 2.7 times as long. A verification by the constant-time double-scalar multiplication has a single path. Signatures that are merely false cost no more than valid ones, except under a guessed parity.

After an inconclusive comb, the code [sums the two multiples separately](#implementation) and does not repeat the doublings that build the table of $A$. In an operation count, such a call does 1.35 times as many multiplications as a regular one, or 1.6 times as many if the two multiples are equal. A call with per-key tables that ends inconclusive falls back to a verification without them, and the same $r=-e/d$ leaves that one inconclusive. The total is 1.5 regular calls without tables, and the sum over all paths is 1.8 ([counts](arguments/verification-counts/out/paths.txt) without routines). The slowdown is much larger in the Go implementation, which falls back to `crypto/ecdsa`: in warm calls, verification by `crypto/ecdsa` takes 6 to 40 times as long as the Go implementation's verification without tables, and 25 to 168 times as long as its verification with tables ([ratios](../bench/results/ratios-more.txt), [measurements](../bench/results/small.csv)).

In the main calls, and with stored multiples, anyone who forces the complete path can derive the private key of $A$ from a relation [as above](#per-key-tables); the routines also give way for a digest that is zero modulo $n$. Signatures that include $R$ offer one more opening: for $R=[i/j]A$ with small $i$ and $j$, multiples of $A$ and of $R$ can coincide or be negatives of each other. For $R=\pm A$, a signed sum of the teeth of $A$ meets the same sum for $R$ while the table is built, and every claim ends up on the complete path, at 2.0 to 2.1 times the usual cost; for a false claim this needs no private key. The same happens when $i/j$ is the ratio of the scalars of two such sums. The other ratios that were tried, such as 2, 3 and $1/3$, lead to the complete path for under 1% of challenges ([counts](arguments/verification-cases/out/shares.txt)). On a chain with [columns](#column-sums-off-the-critical-path) of five bits, $R=\pm A$ collides for nearly every challenge, and $R=[3]A$ collides for two challenges in three ([counts](arguments/verification-cases/out/cases.txt)).

Heuristic steps add [slow inputs](arguments/verification-cases/README.md#slow-inputs) that work with any key. A crafted $s$ outlasts [a shortened inversion](#variable-time-double-scalar-multiplication). A crafted $x$ can make a root [lose a carry](arguments/rare-carries/out/chosen.txt), which costs one exact root. Similarly, rates for carries guessed on the chain are valid only for random values, and there a wrong guess leads to the complete path. The calls of the implementations have none of these three steps. Their one heuristic is the [lattice reduction](#half-size-scalars) of the further calls: a chosen challenge can cause it to return a pair that is too long, and the check is then inconclusive. On P-384, where the comb has no spare bit, a wrong quotient can add one bit too many. On P-521 the challenge $2^{270}$ gives a quotient so long that the reduction exhausts its 400 iterations ([test](../bench/ablations/verification/chosen.c) of both cases).

Rarely taken paths are also hard to test ([chapter 14](14-assurance.md#variable-time-code)), which is one more reason to keep few forms of verification, prove a small core of checks, and leave the rest untrusted.

<details><summary>Cheaper fallbacks (ideas that no call uses)</summary>

Outside a batch, a verification can keep its short scalars and test each addition: $Z=0$ after a step signals equal $x$-coordinates, $y$ tells a doubling from a cancellation, and after a cancellation the next point starts the sum again. This decides every input. A batch is more exposed: one colliding pair [zeroes a whole level](06-exceptions.md#reduction-to-integers). It can set a colliding operand aside ([Lean](../proofs/NistP/Protocol/Batch.lean)), write its doubling [as a chord](../formulas/catalogue/public/double-as-chord.formula), or make collisions harder to arrange, by shuffling the points with the batch's random bytes or by starting from a random multiple of $G$. [2012/549](https://eprint.iacr.org/2012/549) deals with batches that contain forgeries.

</details>

## Signatures that include R

To save doublings, the methods above store points for the key. For a key that is seen only once, the chain can nonetheless be shortened, provided the verifier knows the point $R$: half-size scalars cut it in half, and signatures in a batch share a single chain. Standard ECDSA provides only $x(R)$; [little of what follows applies to it](#half-size-scalars-for-ecdsa).

A Schnorr-type signature under the key $A$ consists of a point $R$ and a scalar $s$. EdDSA ([2011/368](https://eprint.iacr.org/2011/368)) has this form. The challenge $c$ is obtained by hashing $R$, $A$ and the message. The signature is valid if

```math
[s]G=R+[c]A .
```

This is the ECDSA equation with $s$ in place of $k_1$ and $-c$ in place of $k_2$, except that here $R$ is known in full. Verifying amounts to testing a linear relation among three known points. A relation of this kind may be multiplied by a scalar or added to other relations.

The methods of this section apply to any signature of this kind in a group of prime order. The C and Rust implementations check the equation as a *claim*: $A$ and $R$ are given in full, and the caller computes the challenge ([further calls](../code/small/C.md#further-calls)). [An example scheme on P-521](../examples/schnorr/README.md) is built on these calls. It compresses both $A$ and $R$ to $x$ plus the parity of $y$, so decoding either of them needs a square root. The scheme is not a standard, and its [security bound](../examples/schnorr/SPEC.md#security) applies only to it.

[Hashing](../examples/schnorr/README.md#hashing) with SHAKE256 accounts for a noticeable part of the signing cost. The example therefore stores the key in expanded form and can hold a single Keccak state in vector registers; the registers shorten signing by 4 to 7% on four cores with AVX-512. [Note 000003](../../000003-fast-mlkem-mldsa/writeup/keccak.md) treats fast Keccak in detail.

### Half-size scalars

Multiplying the equation by a well-chosen scalar yields half-length scalars and hence a half-length chain. The gain from halving the chain is well under a factor of two. This is because the method needs a square root to decode $R$, whereas the usual check only compares the bytes of $R$, and the number of additions does not change. The gain is smaller still in the comb, in which $A$ and $R$ take three teeth each.

| check by half-size scalars | compared with | speedup |
|---|---|---|
| claim on the chain of the experiment, $A$ and $R$ in full | ECDSA on the full chain | 1.40 to 1.54 |
| claim in the comb, $A$ and $R$ in full | ECDSA without routines | 1.04 to 1.12 |
| the same with the roots for $A$ and $R$ | ECDSA without routines | 0.70 to 0.97 |
| example scheme, with hash and roots | ECDSA as detected | 0.71 to 0.82 |
| the same | ECDSA with a compressed key, as detected | 0.88 to 1.07 |
| the same | ECDSA with a compressed key, without routines | 0.90 to 1.08 |

*ECDSA with a compressed key does about as much work as the usual check. The first row and the last three rows are for six cores, the last three on P-521 ([example scheme](../examples/schnorr/README.md#cost-of-verification)).*

The pairs $(v,u)$ with $u\equiv vc\pmod n$ form a lattice of determinant $n$. The usual check takes the pair $(1,c)$. The lattice contains a non-zero vector whose entries are both at most $\sqrt n$ in size. Run on $(n,c)$, Euclid's algorithm arrives at it halfway through (Figure 8.4; [Lean](../proofs/NistP/Protocol/Lattice.lean)). As the group has prime order $n$ and $v\not\equiv0$,

```math
[s]G=R+[c]A \iff [vs]G-[u]A-[v]R=O .
```

The scalar of $G$ keeps its full length. On a chain, this scalar is split at bit $h$ between $G$ and $G'=[2^h]G$, as it is with a precomputed multiple. The result is four half-length scalars ([Lean](../proofs/NistP/Protocol/HalfSize.lean)) that share a chain, with no inversion at its end ([Lean](../proofs/NistP/Protocol/Vartime.lean)). In [`fastp_check_claim`](../code/small/c/public.h), $G$ keeps its comb, and the columns of that comb join the columns of $A$ and $R$ ([Lean](../proofs/NistP/Small/Extra/Half.lean) for the equation).

<img src="../figures/08-lattice.png" width="540" alt="Top: the lattice of integer pairs (v, u) with u congruent to 33 v modulo 53. A zigzag of Euclid's algorithm starts at the orange point (1, 33), passes (−1, 20) and the green point (2, 13), and ends at the blue point (−3, 7) inside a pale square of half-width root n. Dashed hyperbolas |u v| = n enclose the path. Bottom: bars for the bit lengths of the scalars on P-521. Orange: G and A 521 bits, R one bit, 521 doublings. Blue: G in two bars, A and R one bar each, all of 261 bits, 261 doublings. Green: G in three bars, A in two, R in one, all of 174 bits, 174 doublings with 2^174 A precomputed.">

*Figure 8.4. The lattice for n = 53 and c = 33 with the steps of Euclid's algorithm, and the scalar lengths on P-521 at three stopping points, the green one using a precomputed multiple.*

The method is due to Antipa, Brown, Gallant, Lambert, Struik and Vanstone (SAC 2005). Pornin ([2020/454](https://eprint.iacr.org/2020/454)) later made the reduction cheap enough for fast curves.

The lattice reduction is a further untrusted step. Its quotients come from the top bits, and small matrices update the long pairs $(v,u)$. Any integer matrix maps the lattice into itself ([Lean](../proofs/NistP/Protocol/Lattice.lean)), so a wrong quotient preserves the relation $u\equiv vc$, and the check rejects a pair that is too long or zero. The [code](../code/small/c/public.h) takes the quotients from the top 63 bits by division and applies the matrices following Lehmer's method. With its check, the reduction costs 0.5 to 5.2% of a claim. As in the work of Pornin and of ElSheikh et al. (TCHES 2025), branch-free shift-and-subtract steps on the top two words can replace the divisions.

If a sum is supposed to vanish, it ends with $Z=0$, and that is indistinguishable from a failed addition. We therefore move one copy of $R$ to the right-hand side and check $[vs]G-[u]A-[v-1]R=R$ instead. Because the target is now a finite point, a result with $Z=0$ can only be inconclusive.

This change also makes the scalars of $A$ and $R$ odd, which [signed odd digits](04-variable-base.md#signed-odd-digits) require. Because $u$ and $v$ from Euclid's algorithm are coprime, they cannot both be even. This is also checked, with two even values counted as inconclusive. A short pair with both entries odd need not exist. Whichever of $u$ and $v$ is even is adjusted by 1. If both are odd, the scalar of $G$ is adjusted instead. The target is then the point whose scalar was adjusted, with the corresponding sign ([Lean](../proofs/NistP/Protocol/HalfSize.lean)).

Another option keeps $O$ as the target. The check stops one addition early and, after testing $Z\ne0$, [compares both coordinates](../formulas/catalogue/public/test-opposite.formula) with those of the negative of the last point ([Lean](../proofs/NistP/Protocol/Sticky.lean)). The experiment ends its half-length chain in this way when $G$ is on it.

<details><summary>Third-size scalars and short challenges</summary>

One stored point, $[2^{128}]A$ or $[2^{174}]A$, allows scalars a third as long, following the second case of Antipa et al. Euclid's algorithm stops at ${|v|}\approx n^{1/3}$ ([Lean](../proofs/NistP/Protocol/Lattice.lean)) and $u$ is split in two ([Lean](../proofs/NistP/Protocol/Variants.lean)). The stored point stands in for the endomorphism available on other curves ([2025/1151](https://eprint.iacr.org/2025/1151)). The experiment runs this form in 0.84 to 0.87 of the time of half-size scalars, so that, except in avx2, ifma128 and ifma, it takes less time than `fastp_check_claim`.

Shortening the challenge is a different approach, one that changes the signature format. It needs neither the lattice nor the root. The idea is Schnorr's, and Pornin ([2022/1052](https://eprint.iacr.org/2022/1052)) follows it as well. No call or experiment runs it or the check below as a whole.

When $[c]A$ is computed [using only the x-coordinate](04-variable-base.md#ecdh-from-the-x-coordinate), the unknown $`y_A`$ enters the equation linearly, and one inversion recovers it. That inverse has to be verified with a multiplication, since squaring the value does not reveal a negated inverse. Once this is done, the signature is accepted when three conditions hold:

- the value squares to $`f(x_A)`$;
- the value has the parity stated for $A$;
- the $y$-coordinate of $[s]G-[c]A$ has the parity stated for $R$.

These conditions amount to the usual verification, and no key off the curve can pass them. The check counts as inconclusive if a denominator is zero, or if $[s]G$ or $[c]A$ is the point at infinity ([formula](../formulas/catalogue/public/check-without-root-jac.formula), [Lean](../proofs/NistP/Formulas/PublicInput/RootFree.lean)).

Hamburg uses this approach on Montgomery curves ([2012/309](https://eprint.iacr.org/2012/309), Appendix A). qDSA ([2017/518](https://eprint.iacr.org/2017/518)) verifies an equation of this kind up to sign. Solving for $y$ in this way, with the sign reversed, also avoids the square root needed to decompress an ECDSA key. In the comb, halving saves only 64 doublings on P-384 and 87 on P-521, less than the cost of two roots, so the check could gain in the comb even at full length (not timed).

The short challenge reduces the security margin at two points. First, guessing a 256-bit challenge needs $2^{256}$ hashes, slightly fewer than the $2^{260}$ steps of a generic attack on the P-521 group. Second, under a single key, a signature that is valid for one message is valid for another if and only if their challenges collide ([Lean](../proofs/NistP/Protocol/Schnorr.lean) at full length). With 256 bits, a signer finds such a collision after $2^{128}$ hashes. See also Brown ([2015/169](https://eprint.iacr.org/2015/169)).

</details>

### Half-size scalars for ECDSA

For ECDSA under a new key, half-size scalars can gain only if the verifier knows the parity of $R$, for instance because the signer fixes it, and if the root for $R$ costs less than the doublings saved. In the comb the root costs too much, taking 7 to 49% of a verification, and with a correct guess `fastp_verify_even`, the further call that guesses an even $y$, is 0.68 to 1.02 times as fast as ordinary verification without routines. An estimate from the parts indicates that the quicker roots of the [experiment on carries](../bench/ablations/verification/README.md#square-roots) would not reverse this result. On the chain of the experiment the method gains a factor of 1.18 to 1.37, which in portable code makes it faster than `fastp_verify`: it needs 0.80 to 0.92 of the time of that function.

The multiplier is obtained as before, by reducing $(n,k_2)$ to $u\equiv vk_2$ and setting $W=[vk_1]G+[u]A$. The signature constrains $R$ only through $x(R)\equiv r$, with the sign of $y$ undetermined. The signature is valid if $W=\pm[v]R$ for some point $R$ with $x(R)\equiv r$. Accepting after a match on one sign is sound, but rejecting requires checking both ([Lean](../proofs/NistP/Protocol/HalfSize.lean)). The case $`r+n<p`$ arises with probability approximately $2^{-194}$ on P-384 and $2^{-262}$ on P-521, and when it arises, $x(R)$ may equal $r$ or $r+n$ and a failing check is inconclusive.

Divsteps can do most of the reduction, though no code does this. When $j$ steps are run on $n$ and $2^jk_2 \bmod n$, they give a number $u$ and its matrix entry $v$ with $u\equiv vk_2$. If $j$ is somewhat below the length of $n$, then as a rule $u$ is a little longer than half of $n$ and $v$ is a little shorter, and a few of Euclid's steps on the top words finish the reduction. Neither the reduction nor the inverse of $s$ needs to be trusted. They propose $t=v/s$, and for any $t$ the residues $v=ts$, $u=tr$ and $vk_1=te$ are consistent with one another, so only the lengths of $u$ and $v$ and the condition $v\ne0$ need to be checked.

<img src="../figures/08-ecdsa.png" width="540" alt="A real elliptic curve, symmetric about the x axis. An orange dashed vertical at x = r meets it in R and −R, which share that x-coordinate. A blue dashed vertical meets it in [v]R and −[v]R and is labelled x = x(W)?, the x-coordinate compared with x(W). Both candidates for R lead to the same blue line.">

*Figure 8.5. Both candidates for R share an x-coordinate, and so do their multiples by v = 3.*

One way is to guess the sign, choosing the point with $x$-coordinate $r$ and even $y$ and running a single check with half-size scalars ([Figure 8.3](#a-precomputed-multiple-of-the-key)). After a wrong guess an ordinary verification follows, as it does for any false signature. In that case, if $r$ is an $x$-coordinate, the call takes 1.5 to 2.0 times as long as after a correct guess. For either parity the verdict is the same as the ECDSA verdict ([Lean](../proofs/NistP/Small/Extra/Even.lean)). With ordinary signatures, half of all guesses are wrong, which is why the method depends on signers that fix the parity.

Signers can do this. Since $(r,s)$ and $(r,n-s)$ are both valid, the signer can send whichever pair has an $R$ with even $y$ ([Lean](../proofs/NistP/Protocol/EcdsaFast.lean)). Because the conversion needs only public data and is open to all, it gives forgers no help. Verifiers must nevertheless continue to accept the other sign. A low-$`s`$ rule [relies on the same freedom](arguments/verification-cases/README.md#even-parity-and-low-s). A signer who meets both rules draws two nonces on average, and third parties can convert only half of the signatures.

BIP 340 fixes the parity of $R$ for Schnorr signatures, as Struik's Internet-Draft on verification-friendly ECDSA does for ECDSA. Other proposals append extra bits to the signature ([2026/663](https://eprint.iacr.org/2026/663)).

The other way, which compares $x$-coordinates, is proved, but no code runs it as a whole. The test $x(W)=x([v]R)$ is the same for either sign, and on the [scaled curve](04-variable-base.md#ecdh-from-the-x-coordinate) $x([v]R)$ can be computed from $r$ without extracting a root. The test decides only if both chains end with $Z\ne0$, and is otherwise inconclusive; an $r$ that is no $x$-coordinate of the curve fails it ([Lean](../proofs/NistP/Protocol/EcdsaFast.lean)). However, this needs separate chains for $W$ and $[v]R$, so the doublings are no fewer. Any benefit is limited to code in which half of a wide register is idle on the chain.

### Point decompression

A compressed point obtains its $y$ from a [square root](07-inversion.md#square-roots-and-public-values) of $f(x)$. One exponentiation computes this root, in `fastp_decompress` by 383 squarings on P-384 and 519 on P-521, nearly all of them dependent ([Lean](../proofs/NistP/Small/Extra/Lift.lean) for the points). The roots for $A$ and $R$ are 16 to 36% of the combined time of the roots and the claim (Figure 8.2). The same exponentiation can also yield an inversion, but no call computes an inversion this way.

Running roots concurrently helps, since one such chain is bound by latency. In the four lanes of ifma and avx2, a pair of roots takes about the time of one root, and in ifma128 it takes about 1.5 times as long. The other backends compute two or three roots one after another and run them concurrently starting at four roots. In a group of four, a root is 1.1 to 4.5 times as fast as a lone root, and in a group of sixteen it is 1.2 to 11.2 times as fast.

The experiment on carries interleaves two roots in general registers on P-384, where two exact squarings take 1.5 to 1.8 times as long as one. On P-521, a pair of roots with [the halves of each element in adjacent lanes](10-field-vector.md#p-521-with-limb-windows) takes 0.44 to 0.60 of the time that the further call needs for one root in mulx ([measurements](../bench/ablations/verification/README.md#square-roots)), and chapter 10 compares it with a compiled root.

Hamburg ([2012/309](https://eprint.iacr.org/2012/309), section 2.3, after Ed25519's decoding) merges a root with an inversion. For $p\equiv3\pmod4$, the power $(p-3)/4$ of a square is an inverse square root. Here $f=f(x)$ and $d$ is the value to be inverted. Raising $f\cdot d^2$ to this power delivers both the root and the inverse:

```
ρ = (f·d²)^((p−3)/4)      y = f·d·ρ      1/d = ρ·y      check y² = f
```

The one check validates both the point and the inverse ([Lean](../proofs/NistP/Formulas/PublicInput/Root.lean); [formula](../formulas/catalogue/public/root-with-inverse.formula)).

The best use for the inversion is making the tables of small multiples of $A$ and $R$ affine, because affine entries are cheaper to add. The denominators of these tables are known before the root computation begins. Since a point at [scale](03-addition.md#scales-and-isomorphic-curves) $F$ is stored as $(xF^2,yF^3)$, the point $(x,y)$ at scale $2y$ becomes $(4xf,8f^2)$, with $f=y^2$ determined by $x$. Doublings and additions at this scale never involve $y$ itself. This lets [one exponentiation](../formulas/catalogue/public/odd-357-with-root.formula) compute the root of a point and make its multiples affine ([Lean](../proofs/NistP/Formulas/PublicInput/BeforeRoot.lean)). The two steps exist as formulas that are [tested and timed alone](../bench/ablations/catalogue/README.md), but no call uses them.

### Column sums off the critical path

With the scalars halved there are fewer doublings, but no fewer additions. One short chain receives the digits of four scalars (for $A$, $R$, $G$ and $G'=[2^h]G$), and each of its additions is on the critical path. Most of them can be moved off the chain. The points to add at one doubling form a column (Figure 8.6). A column's sum draws nothing from the accumulator, so it can be formed before the chain begins. The fixed-base comb of Lim and Hwang does the same (ICISC 1999; see [Hankerson, Menezes, Vanstone](https://doi.org/10.1007/b97644), Note 3.46).

Each addition on the chain costs 11 multiplications. Off the chain an addition comes to about 6 [in affine coordinates with a shared inversion](03-addition.md#levels-with-an-inversion), or it moves into vector lanes. Separate sliding windows rarely put digits in a common column (top panel), so the scalars need a recoding that aligns them. Counting operations for P-521 gives 140 additions on the chain with separate sliding windows and 52 additions with digits at fixed positions.

<img src="../figures/08-columns.png" width="540" alt="Three panels over the same 45 of 261 bit positions, highest on the left. Each has a line for each scalar with dots at the positions of its digits, each dot a table entry, and a chain line with a red square for each addition. First, separate sliding windows for A, R, G and G prime: dots fall at irregular positions, 140 additions in the chain. Second, joint digits for A and R about every third position, with the digits of G and G prime aligned with them and connected by thick strokes, since connected entries are summed outside the critical path: 84 additions in the chain, 70 outside it. Third, digits at every fifth bit for A, R and a joint table of G and G prime, one column per lane, all connected: 52 additions in the chain, 106 outside it.">

*Figure 8.6. One set of scalars recoded in three ways. Totals are averages over 2,000 sets for P-521, with a table of 128 entries for each of G and G′ (in the last form, one joint table of 512).*

Fixed digit positions work well for wide vectors (bottom panel). The scalars are made odd. In the form drawn, every fifth position holds an odd five-bit digit of each scalar. As with [paired windows (merged digits)](04-variable-base.md#paired-windows), the columns are summed in lanes over a common denominator, and the chain is free of branches and of any list of steps. The [experiment](../bench/ablations/verification/chain.h) runs this form for $A$ and $R$ and adds $G$ through its comb. It takes 0.92 to 0.97 of the time of sliding windows in avx2, ifma128 and ifma, and about as long as sliding windows in the other backends. The comb of `fastp_check_claim` also has fixed positions, and each tooth has one sign. Columns can be wider (count only). With tables for $A$, $16A$, $R$ and $16R$, a column of eight positions holds two odd four-bit digits of each scalar, and on P-384 the 24 columns give 23 additions and 184 doublings. On P-521 a column of ten positions holds two five-bit digits.

Joint digits (middle panel) are an idea aimed at scalar code. The recoding handles $u$ and $v$ as one, mapping them to pairs $(i,j)$ with entries in $-3..3$, not both even, that are looked up in a [table of the 20 points](../formulas/catalogue/public/joint-table-with-roots.formula) $iA+jR$. The whole table becomes affine through one inversion, which is combined with the root for $A$; a zero denominator, $iA=\pm jR$, is inconclusive. A joint digit comes once every $22/7$ positions, the lowest rate this digit set allows (Heuberger and Muir, [2006/209](https://eprint.iacr.org/2006/209); [other sets](arguments/joint-digits/out/digits.txt)). The [program for the figure](../figures/src/08-columns.py) includes a recoding rule that attains this rate ([computation](arguments/joint-digits/out/exact.txt)), and a simpler rule has a proof that it sums correctly ([Lean](../proofs/NistP/Protocol/Digits.lean)).

The digits of $G$ and $G'$ can also be placed in columns that are already occupied (middle panel), and the chain then has 84 additions. Two facts make this placement possible: nothing requires [odd digits](04-variable-base.md#signed-odd-digits) to have a single width ([Okeya and Takagi](https://doi.org/10.1007/978-3-540-45238-6_31) draw the width at random), and the positions determine the digits ([Lean](../proofs/NistP/Protocol/Columns.lean)). For a position $\alpha$ followed by the position $\beta$, $k$ has the digit $((k\gg\alpha)\lor1)-2^{\beta-\alpha}((k\gg\beta)\lor1)$ there, and at the top position its digit is $(k\gg\alpha)\lor1$. The digits, times their weights, add up to $k$ if the first position is the lowest set bit of $k$, which for an odd scalar is position 0. The table must cover every digit, including the top one. Since a digit is odd and smaller than $2^{\beta-\alpha}$ in absolute value, 128 entries let the next position be anywhere within eight bits, and a farther one works only if the bits in between keep the digit below 256.

The placement calls for a second inversion and gains nothing clear on P-384. In operation counts it saves 76 multiplications over common positions for $G$ and $G'$ alone ([counts](arguments/verification-counts/out/chains.txt)), close to [the cost of the inversion](03-addition.md#levels-with-an-inversion). [Struik](https://doi.org/10.1007/978-3-642-19574-7_9) draws a random multiplier, which is free to choose, with its digits confined in the same way to positions already taken.

### Batch verification

All signatures in a batch go through a common chain of doublings. For signatures $(R_i,s_i)$ under keys $A_i$ with challenges $c_i$, each relation is multiplied by a random weight $w_i$, and the weighted relations are added. The weights prevent the errors of two false signatures from cancelling (Bellare, Garay, Rabin, [1998/007](https://eprint.iacr.org/1998/007)). The check is

```math
\Big[\sum w_is_i\Big]G-\sum\,[w_ic_i]A_i-\sum\,[w_i]R_i=O .
```

With $A$ and $R$ given in full, `fastp_check_claims` is quicker than single checks for three or more claims. A single claim takes 2.7 to 3.2 times as long as a claim in a batch of 16, and 3.6 to 4.8 times as long as a claim in a batch of 64. In the example scheme, with hashes and roots, the factor for a batch of 64 is 2.9 to 4.2 on six cores ([measurements](../examples/schnorr/README.md#batches)). The method calls for fresh random weights, lets a false batch through with small probability, and allows any one sender to slow down the whole batch. Each signature must also come with its full point $R_i$. Standard ECDSA signatures leave out the parity of $y(R)$, and a verifier with $m$ of them has to try all $2^m$ sign patterns or else check small batches symbolically ([2012/582](https://eprint.iacr.org/2012/582)).

The soundness argument fixes all weights except one that belongs to a false signature. Of that remaining weight, at most one residue makes the sum vanish. With each weight mapped injectively modulo $n$ from a separate draw of 128 random bits, a false batch passes with probability no greater than $2^{-128}$ (Cheon and Lee, [2005/276](https://eprint.iacr.org/2005/276); [Lean](../proofs/NistP/Protocol/Batch.lean)). Injectivity is all the map has to satisfy, which lets a weight be drawn already recoded as sparse digits, as Cheon and Lee do.

The argument holds only if the sum is decided exactly and the randomness is fresh and hidden from the signers until the batch is submitted. Weights that are fixed whatever the batch allow two false signatures to pass ([Lean](../proofs/NistP/Protocol/SchnorrBatchOracle.lean)). After submission the weights need not stay secret, and the code handles them in variable time.

With the doublings shared, the work per signature consists essentially of its roots and its additions. Digits of all the signatures now sit in each column, and the column sums are computed in affine coordinates with one inversion shared among them, for five multiplications and one squaring each.

Points that share tables get by with fewer of these additions. Each coefficient is made odd and expanded as a sum $\sum\pm2^j$ carrying a sign in every bit position, an expansion that exists for any odd number ([Lean](../proofs/NistP/Protocol/Digits.lean)). With two points $P$ and $Q$, each bit position adds one of $\pm P\pm Q$, and two additions collapse into one addition of a table entry. Eight points require a table of their signed sums (128 of them up to sign), and with that table one addition per bit position handles all eight ([Lean](../proofs/NistP/Protocol/Variants.lean) for the sum, [Lean](../proofs/NistP/Protocol/SignTables.lean) for a model with eight). In effect it is a [comb](05-fixed-base.md#signed-combs) with different points for teeth. A table is built as $U\pm V$ from the signed sums of two halves of its points. A sum and a difference [can share their inverse](../formulas/catalogue/public/sum-diff-affine.formula), as in the [conjugate addition](03-addition.md#tables-of-odd-multiples) of Longa and Gebotys, at [nine multiplications](arguments/verification-counts/README.md#costs) for both. The batch code below forms each entry separately, at six multiplications.

The [batch code](../code/small/c/public.h) of the C and Rust implementations uses seven teeth for each table of 64 entries: $G$, the keys and the points $R_i$. It assigns a separate affine accumulator to every bit position and adds into them a *row* for each table, one entry at each position, with one inversion for each row in each *band* of 96 consecutive positions on P-384 and of 88 positions on P-521 ([Lean](../proofs/NistP/Small/Extra/Batch.lean) for a row). Weights occupy the two lowest bands, so the rows for the $R_i$ end there. A long batch is cut into *groups* of up to 83 claims, each group with a separate equation, so the memory, 282 KiB in C, does not depend on the batch size.

A second form puts eight points in each table and treats all positions at once; the weights are shifted apart, so that three (P-384) or four (P-521) tables of points $R_i$ share one full row, as the example's [specification](../examples/schnorr/SPEC.md#definition) does with four. It needs far fewer inversions. In a batch of 64 its counted cost is 709 multiplications per signature on P-384 and 834 on P-521, where the form with seven teeth costs 894 on P-384 and 1,052 on P-521 ([counts](arguments/verification-counts/out/batches.txt), with an inversion priced at 78 multiplications). It does not fit the memory of the bytecode interpreter and exists only as [a model](#proofs-of-the-code).

A final chain combines the accumulators with one doubling and one addition per position. In the C and Rust implementations these are column steps that start at $2G$, and the scalar of $G$ is adjusted so that the sum has to end at $G$, a finite target as above. Alternatively the sum is left to vanish; the last addition can then be replaced by the test $Z\ne0$ and a comparison of both coordinates with the negative of the lowest accumulator. A chain that starts at the top accumulator cannot form $2S+C$, for the running sum $S$ and the next accumulator $C$, as $(S+C)+S$, because the top two accumulators are opposite whenever there are more positions than coefficient bits, as with the 390 positions of the second form on P-384.

The bound depends on how the weights are drawn. `fastp_check_claims` receives 16 random bytes $t$ for each claim from its caller and uses them as the lowest 128 signs of a weight, $\pm(2t+1-2^\ell)$ with $\ell=192$ on P-384 and $176$ on P-521. This weight is odd and loses no bit, so if the bytes are drawn independently for each claim, the bound is $2^{-128}$ ([Lean](../proofs/NistP/Small/Extra/Batch.lean)). The specification of the example scheme makes its weights odd by setting a bit, which gives a bound of $2^{-127}$ ([Lean](../proofs/NistP/Protocol/SchnorrFast.lean) for the equation), and derives them from a hash of the batch and 32 fresh random bytes. In the random-oracle model its bound becomes $2^{-127}+q/2^{256}$ for a sender making fewer than $q$ queries to this hash ([Lean](../proofs/NistP/Protocol/SchnorrBatchOracle.lean)). The same bound is [argued](../examples/schnorr/SPEC.md#the-batch-verifier-in-c) for the example's verifier in C, which passes the hash to `fastp_check_claims` as its random bytes.

One sender suffices to slow down a whole batch, even with a valid signature that is included twice, at places whose points $R$ are the first to be added to each other in one table ([Lean](../proofs/NistP/Protocol/BatchRepeated.lean) for a model with tables of eight; [places in this code](arguments/verification-cases/out/shares.txt)). In the code, one valid signature suffices, together with the fixed multiples of $G$ that fill the last table. If a collision leaves a group inconclusive, `fastp_check_claims` checks each of its claims individually, possibly on its [slow path](#worst-case-inputs), where the complete path runs after the fast one. A batch of 64 with one claim repeated takes 4.7 to 5.8 times as long as a normal one, and 9.2 to 12.3 times as long if every claim is also chosen to be slow.

<details><summary>Other weights, a known seed, repeated keys</summary>

The following choices of weights are ideas. The first three have soundness proofs ([Lean](../proofs/NistP/Protocol/Batch.lean)). One of the weights can be any non-zero constant. Sparse weights have 16 digits and uniform ones about 22: every block of at least 20 bit positions (blocks of 19 would make the map non-injective) contains one odd digit, below 16 in absolute value, at one of the lowest sixteen positions.

For a small batch, where $`w_ic_i`$ is once more of full length, $(w,wc)$ can be drawn as a combination of two vectors that depend only on $c$ and form a basis of such pairs modulo $n$. The two coefficients share 128 random bits, and their parities are chosen to make $w$ and $wc$ odd. Next come checks on the determinant of the vectors, the relation, $w\ne0$ and the sizes. If both entries are smaller than $n/2$ in size, distinct coefficients yield distinct weights modulo $n$. The chain then shrinks to about 257 or 326 doublings. These lengths are reached with a basis reduced by Lagrange's method and the 128 bits divided between the coefficients according to the lengths of the two vectors. Every string then passes the checks for all challenges except a share of at most $2^{-122}$ ([Lean](../proofs/NistP/Protocol/BatchLattice.lean)). With the vectors that Euclid's algorithm leaves and 64 random bits for each coefficient, the checks refuse 29% of the weights on P-384 and 20% on P-521 ([computed](arguments/alternatives-points/out/weights.txt)). A batch with a false signature passes with probability at most $2^{-128}$. With a second equation of the same kind in reserve for an undecided first one, and one random string reinterpreted as another, the bound is $3/2^{128}$.

ElSheikh et al. draw one random $U$ and halve each $c_i/U$ (as restated in [2026/663](https://eprint.iacr.org/2026/663)).

The hash that derives the weights must bind the statements whenever the seed (the random bytes that are hashed with the batch) is known. In the random-oracle model the pairs $(c_i,s_i)$ are enough, unless two challenges collide or a challenge equals a value already hashed. Either event demands more work than the $2^{127}$ attempts that the weights allow regardless ([manual argument](arguments/verification-cases/README.md#weights-from-a-known-seed)). The example scheme additionally hashes keys and signatures and does not depend on this: with a known seed its bound is $q\,2^{-127}$.

A key that occurs more than once needs one tooth, and its coefficients are added together ([Lean](../proofs/NistP/Protocol/Batch.lean)). The code compares the keys within each group, at most 83 of them, with one another, but it leaves keys from different groups unmerged. Checking a claim in a batch of 64 claims under one key is 5.6 to 10.6 times as fast as verifying an ECDSA signature. Similarly, a caller that decodes keys can decode each key once. Over a longer list sorting is safe, whereas chosen strings can push a hash table into quadratic time.

</details>

## Alternatives

The implementations contain none of these ideas in the forms stated, except the guessed sign, which is a further call.

| idea | disadvantage | favourable when |
|---|---|---|
| column sums off the chain in plain ECDSA (affine, P-384) | rows of $G$ must be brought to the common scale, and the sums save 55 of 1,151 multiplications, less than their inversion costs ([counts](arguments/verification-counts/out/chains.txt)) | an addition on the chain is more expensive |
| guessing the sign of $R$ in ECDSA | a wrong guess adds an ordinary verification, and in the comb the root costs more than it saves | signers fix the parity, and the root is cheap relative to the doublings saved |
| [no square roots](../formulas/catalogue/public/check-two-unknown-roots.formula), with separate chains for $A$ and $R$ ([Lean](../proofs/NistP/Formulas/PublicInput/Programs.lean)) | a second chain has 192 doublings on P-384 and 261 on P-521. In mulx the two roots together cost less than the second chain, the same as 109 to 130 doublings on P-384 (72 to 83 with squarings that omit the rare carries) and 174 to 202 on P-521 (Ice Lake, Granite Rapids, Zen 4; [measurements](../bench/ablations/verification/roots.txt)) | doublings fill vector lanes, but two roots do not (in ifma the pair costs 201 to 246 doublings on P-384, more than the chain, and 228 to 254 on P-521); roots are slow, for example in sve, where the pair costs more than the chain on both curves ([Neoverse N3](../bench/ablations/results/neoverse-n3/further.csv)); eight lanes cost no more than four |
| [one square root](../formulas/catalogue/public/lift-second-point.formula) for both points, of $f(x_A)f(x_R)$ | the parity bits [do not tell](arguments/verification-cases/README.md#one-root-for-two-points) which root is $y_Ay_R$, and a root of the product validates neither point; $G$ needs its own computation, and a division ends the call | the format carries one more bit, and a root costs more than a comb plus an inversion, as in sve |
| lattice reduction, hash and tables in the idle cycles of the roots | the instruction streams would contend for ports and share mispredicted branches (expected, not measured) | the roots leave more ports free |
| triplings in the joint chain | the chain saves 2 to 4% with doublings of eight multiplications and at most 2.2% with seven ([counts](arguments/verification-counts/out/triplings.txt), recoding left out), and for each column the recoder tries 32 or 48 pairs of digits from each of up to four states | a doubling has eight multiplications and recoding is cheap |
| buckets (Pippenger) for a batch | in a batch of 64 it needs 113 additions per signature, and tables of eight points need 103 (P-384, [counts](arguments/verification-counts/out/batches.txt)); the whole batch is held in memory and gathered by address | batches reach about 128 signatures on P-384 or 192 on P-521; compared with the tables of seven points in the code, about 42 on P-384 or 56 on P-521, by count |
| one accumulator per five bit positions in a batch | in a batch of 24 it needs 135 additions per signature, and tables of eight points need 104 (P-384, [counts](arguments/verification-counts/out/batches.txt)) | batches are small: up to 11 signatures on P-384, or 13 if five rows share an inversion (counting an inversion as 78 multiplications); compared with the code, at most of the sizes up to 16, or up to 24 if five rows share an inversion |

## Implementation

The C, Rust and Go implementations share one form of verification, optionally with per-key tables. The C and Rust implementations put routines in front of it on some cores, and they offer stored multiples, half-size scalars, even parity, decompression and batches as further calls.

In the C and Rust implementations, verification ([`fastp_verify`](../code/small/c/curve.c) in C) by the shared method uses one sum. It constructs the table of $A$ the way [their ECDH](04-variable-base.md#one-sign-per-base) does, but with no seed for [a random scale](04-variable-base.md#random-scale), and scans it with the instruction used there. The column sums for $G$ join its lowest columns [as described above](#variable-time-double-scalar-multiplication), both scalars share the same column steps (64 on P-384, 87 on P-521), and the comparison is made in projective coordinates.

The complete path calls for no additional formula. Should the final scale be zero, the code sums $[k_2]A$ and $[k_1]G$ separately from the same tables. Each sum has one base, which means [neither sum can fail](06-exceptions.md#c-rust-and-go-implementations) for a non-zero scalar. Only their addition needs a check, and $y$ distinguishes the cases. For equal points the code sums $[2k_2]A$ from the table of $A$, and it rejects opposite ones. The path omits $G$ for $k_1=0$, and $k_2$ is never zero ([Lean](../proofs/NistP/Small/Verify.lean) on points). [A test](../code/small/tests/apart_test.c) drives the edge-case and Wycheproof vectors through this path.

If a routine gives the multiple of the key, the path through the routines comes first: the two multiples are computed separately and then added. If the multiples are equal or opposite, or the digest is zero modulo $n$, the call starts again with the shared method ([Lean](../proofs/NistP/Small/Wholes.lean) for the sum). [MACHINE.md](../code/small/MACHINE.md#routines) lists the cores.

The Go implementation runs the same sum ([`sumOnce`](../go/comb.go)), reads the table of $A$ by address, and relies on `crypto/ecdsa` for its complete path. The timings of the C and Rust implementations are in [Appendix E](E-results.md#the-c-and-rust-implementations), as are [ratios for the Go implementation](E-results.md#the-go-implementation).

The [further calls](../code/small/C.md#further-calls) are programs written by [public.h](../code/small/c/public.h). They run on every backend, add no assembly and call no routine unless they fall back to `fastp_verify`. A claim has the same complete path as verification: two multiples apart at full length, then a comparison with $R$. Among the other further calls are two that make [eight keys or signatures at once](05-fixed-base.md#eight-way-batches). See also the [experiments](../bench/ablations/verification/README.md) on chains and lossy roots, the [example Schnorr scheme](../examples/schnorr/README.md) and the [formulas for public inputs](../formulas/catalogue/public/).

## Proofs of the code

Theorems on the C, Rust and Go implementations say that, within the scope given below, a verification returns the same verdict as its specification, under our models of the processors and of the source text. If a call is handed stored multiples, per-key tables or, in C, a curve structure with the tables of $G$, the claim is conditional on those inputs being correct. The theorems say nothing about the timing of branching code ([chapter 14](14-assurance.md#variable-time-code)) and, for C and Rust, nothing about which path gives the verdict. The specifications of the further calls are tied to SEC 1 for single signatures, claims and decompression ([Lean](../proofs/NistP/Small/Extra/Standards.lean)), but not for the verdict on a batch. The sections above link theorems about scalars, formulas, points and models of methods.

Below, a *stand-in* is a function substituted for a call of the assembly, a *CPU feature word* holds the processor features passed to `fastp_init`, an *offset* is the offset of the work area, which is the caller's scratch memory, and a compiler's *switches* are the macros under which the C is read. *As text* means the source as our parser reads it, and a [*listed case*](../SOUNDNESS.md#c-and-rust-as-text-or-ir) fixes the switches, the digest length, the feature word and the offset. There are two verification functions: `fastp_verify`, and `fastp_verify_prepared`, which takes per-key tables.

*Main calls in C, without routines* (Lean: [claims](../SOUNDNESS.md#c-and-rust-implementations), [overview](../proofs/NistP/Small/README.md)).

- Both verification functions, as text over the assembly: with a stand-in and under gcc's switches, for every digest length, every feature word that selects the backend and every offset; over the processor model, in listed cases.
- Both functions in portable C: in the x86-64 build without assembly, under gcc's switches, for digests of at least the size of $n$; otherwise in listed cases.
- Key preparation, which [writes the key's tables or rejects a point off the curve](../proofs/NistP/Small/Prep/Sound.lean): on the same terms around the assembly, as clang 18 lowers it, also for feature words that select routines, and with [listed cases](../proofs/NistP/Small/Init/Handed.lean) joined to `fastp_init` and to verification. In the portable backend, key preparation as a whole is only tested.

*Routines in verification* (Lean: [claims](../SOUNDNESS.md#c-and-rust-implementations), [routines](../proofs/NistP/Small/Routine/Stated.lean), [their sum](../proofs/NistP/Small/Wholes.lean), [C](../proofs/NistP/Small/Whole)).

- Each routine, on the processor model, returns coordinates of $[k]G$ or $[k]P$ for $0<k<n$ and a point of the curve. The two routines in floating point do so under the MXCSR setting that their interpreter makes, and the only values they meet are zeros and normal numbers.
- Both verification functions of the C give the verdict for every feature word that selects routines, every digest length and every offset, under gcc's switches and with a stand-in whose routines give these multiples. Theorems on the assembly discharge this premise, except for one step with IFMA, where it is discharged by reading. On the processor model, the functions give the verdict for 23 feature words at listed digest lengths and offsets.

*Further calls as programs and case distinctions*, for all inputs and with routines that give their multiples (Lean: [single calls](../proofs/NistP/Small/Extra/Verifying.lean), [groups](../proofs/NistP/Small/Extra/Group.lean)).

- It is proved, without using any property of the lattice reduction, that `fastp_verify_multiples` (called with the multiples of the key, which are [what `fastp_multiples` writes](../proofs/NistP/Small/Extra/Verifying.lean)), `fastp_verify_even` and `fastp_check_claim` accept exactly the valid signatures and the true claims.
- A group of claims, given which of them share a key, is accepted only if its weighted equation holds, and refused only if a claim is false.

*Further calls in C, as text*, over the assembly with a stand-in (not joined to the assembly of mulx on P-521), under gcc's switches and at one offset (Lean: [claims](../SOUNDNESS.md#further-calls)).

- `fastp_verify_multiples`: 2, 3 and 6 points, listed digest lengths.
- `fastp_check_claim`: every feature word.
- `fastp_verify_even`: digests of 32 bytes for every feature word without `FASTP_TUNED` (the bit that lets routines run), on ifma128 also with it; under the other words that have this bit the call is tested. The lattice reduction is shown to terminate and to write only its two arrays.
- `fastp_decompress`: every count below $2^{56}$, for listed feature words.
- `fastp_check_claims`: the loops around the groups (below), not the call, which is tested.

The further calls in portable C, except `fastp_check_claims`, are covered in listed cases.

*Rust* (Lean: [claims](../SOUNDNESS.md#the-rust-implementation-as-translated), [overview](../proofs/NistP/Small/Aeneas/README.md)). The theorems are about the translation by Charon and Aeneas, under listed premises on foreign calls and storage. They cover key preparation, both verification functions for all lengths and feature words, and the further calls for all inputs, counts of claims and patterns of keys, with the contract of the assembly for their programs as a premise.

*Go* (Lean: [overview](../proofs/NistP/GoSmall/README.md#exported-functions)). The theorems cover digests of 1 to 128 bytes (an empty digest is rejected), in the default build for Linux on amd64 and arm64 with FIPS mode off. `crypto/ecdsa` is trusted for the verdict when the sum is inconclusive and for the check that an `ecdsa.PublicKey` is a point.

If a claim of a group is false, the weighted equation of `fastp_check_claims` holds for at most one in $2^{128}$ of all choices of the random bytes ([Lean](../proofs/NistP/Small/Extra/Group.lean)), and the bound extends to the verdict that the call is specified to give ([Lean](../proofs/NistP/Small/Extra/Rare.lean)). In C, the loop over groups accepts when all claims are true; otherwise it accepts only if each group satisfies its equation or has only true claims ([Lean](../proofs/NistP/Small/Extra/Loops.lean), conditional on what the calls on groups and on single claims return, a premise that no theorem discharges).

The [second form of batch](#batch-verification), with tables of eight points each and shifted odd weights, has no code, only a hand-written model. This model retains the soundness bound $2^{-127}$ of weights made odd by setting a bit, as long as every sum, every table and the final chain is either correct or gives up ([Lean](../proofs/NistP/Protocol/BatchApi.lean)). The experiments of this chapter are tested, and no theorem covers them.

### Rate of the slow path

Further theorems bound how often honest inputs take the slow path. Except for the last, which is about the Go implementation, they concern models on field elements. No code is tied to these models, and the calls of the C and Rust implementations do not use their forms. The table gives the bounds that the models place on the probability of the slow path; the conditions come after it.

| model | inputs | P-384 | P-521 |
|---|---|---|---|
| chain with sliding windows ([Lean](../proofs/NistP/Protocol/RareSteps.lean)) | the sum, and ECDSA verification | $2^{-370}$ | $2^{-500}$ |
| the same, with a precomputed multiple | the same | $2^{-330}$ | $2^{-460}$ |
| half-size scalars on that chain ([Lean](../proofs/NistP/Vartime/Lattice/Share.lean)) | valid Schnorr signatures | $10\cdot2^{-330}$ | $10\cdot2^{-460}$ |
| the same ([Lean](../proofs/NistP/Vartime/Lattice/ShareEven.lean)) | ECDSA, with a signer who makes the $y$ of $R$ even | $2^{-189}$ | $2^{-256}$ |
| second form of batch ([Lean](../proofs/NistP/Protocol/BatchUndecided.lean)) | up to $2^{64}$ valid signatures | $2^{-185}$ | $2^{-256}$ |
| the same | two or more of them | $2^{-254}$ | $2^{-391}$ |

The chain follows a [checked list of steps](#fast-path-and-complete-path). For a point that leaves $[a]G+[b]P$ with $b\ne0$ inconclusive, its logarithm is one of a set of values determined by the scalars: 240 values on P-384 and 352 on P-521. The first two rows assume right tables of $G$ and independent uniform scalars, points, keys, nonces and digests of at least 48 bytes on P-384 and 64 bytes on P-521. These bounds depend on the order in which the recoder lists the steps of one position, and the check does not require that order.

In the two rows on half-size scalars, the key, nonce and challenge of a Schnorr signature come from uniform hash values, and the keys, nonces and digests for ECDSA are uniform as above. Both bounds assume that the pairs $(v,u)$ are right, in lowest terms and short, and that the tables and the list are long enough for a reduction that stalls at a large quotient. Such pairs are given for every challenge by Euclid's algorithm and by a model on words of the branch-free reduction ([P-384](../proofs/NistP/Vartime/Lattice/P384Fns.lean), [P-521](../proofs/NistP/Vartime/Lattice/P521Fns.lean)). For such pairs, $u$ has more than 193 bits on P-384 and more than 262 on P-521 for a share of at most $2^{-18}$ of the challenges, those with a large quotient. No theorem says how often the reduction in [public.h](../code/small/c/public.h) finds a pair that fits its comb.

In the two rows on the second form of batch, the slow path begins when the model gives up. The keys and nonces are uniform, the challenges and weights are fixed beforehand or taken from a random oracle, and the sums, the tables and the final chain give up only at a collision. There is no bound for batches that contain invalid signatures, or whose keys and nonces are derived by a hash as in the example scheme.

The Go implementation enters its slow path only if the private key is one of at most 240 values that the digest and the signature determine ([Lean](../proofs/NistP/GoSmall/Math/Ecdsa.lean) for the model, [transferred to the code](../proofs/NistP/GoSmall/README.md#exported-functions) under the conditions above). There is no comparable proved bound for the C and Rust implementations, either for their main calls or for their further calls.

<details><summary>Theorems linked in this chapter</summary>

| file | theorems |
|---|---|
| [Compare](../proofs/NistP/Protocol/Compare.lean) | x_mod_n_iff |
| [WindowDouble](../proofs/NistP/Scalar/WindowDouble.lean) | mixing_is_exceptional |
| [Vartime](../proofs/NistP/Protocol/Vartime.lean), [VartimeApi](../proofs/NistP/Protocol/VartimeApi.lean) | ecdsa_of_steps, schnorr_of_steps, half_of_steps; ecdsaVerifyVartime_eq, halfCheck_iff, prepared_eq |
| [Sticky](../proofs/NistP/Protocol/Sticky.lean) | sticky_run, jacAdd_self, ending_iff, jacobian_eq_neg_iff, fallback_eq |
| [Steps](../proofs/NistP/Protocol/Steps.lean) | chain_eq_sum, runSteps_of_check |
| [Field/Variants](../proofs/NistP/Field/Variants.lean) | guess_right_iff, ten_one_chain |
| [Cores/KeyOffset](../proofs/NistP/Cores/KeyOffset/Model.lean) | core_ok |
| [GoSmall/Math/Ecdsa](../proofs/NistP/GoSmall/Math/Ecdsa.lean) | verify_spec, verifyOnce_spec, length_suspects |
| [HalfSize](../proofs/NistP/Protocol/HalfSize.lean) | halfSize_split_iff, halfSize_compare_iff, halfSize_odd_target_iff, no_short_odd_pair, ecdsa_halfSize_sign |
| [Lattice](../proofs/NistP/Protocol/Lattice.lean) | lattice_matrix, shortPair_spec, checkPair_shortPair |
| [Variants](../proofs/NistP/Protocol/Variants.lean) | preparedKey_iff, exists_unbalanced_pair, signTable_sum |
| [Schnorr](../proofs/NistP/Protocol/Schnorr.lean) | chal_eq_of_valid |
| [RootFree](../proofs/NistP/Formulas/PublicInput/RootFree.lean) | rootFreeJac_accept_iff, rootFreeZZ_accept_iff |
| [EcdsaFast](../proofs/NistP/Protocol/EcdsaFast.lean) | twoChains_iff, EcdsaSigns.halfCheck |
| [Root](../proofs/NistP/Formulas/PublicInput/Root.lean), [BeforeRoot](../proofs/NistP/Formulas/PublicInput/BeforeRoot.lean), [Programs](../proofs/NistP/Formulas/PublicInput/Programs.lean) | inv_of_root_test, not_isSquare_of_sq_eq_neg, root_of_product; beforeRoot_sound; check_two_unknown_roots.decides |
| [Columns](../proofs/NistP/Protocol/Columns.lean), [Digits](../proofs/NistP/Protocol/Digits.lean) | oddDigit_telescope; jointDigits_spec, allSigns_spec |
| [Batch](../proofs/NistP/Protocol/Batch.lean), [BatchLattice](../proofs/NistP/Protocol/BatchLattice.lean) | batch_sound, batch_sound_first_free, latticeWeight_good, sparseWeight_good, sparseWeight_19_not_injective, batch_sound_two_forms, batch_merge, set_aside; batch_lattice_reduced |
| [SchnorrFast](../proofs/NistP/Protocol/SchnorrFast.lean), [SchnorrBatchOracle](../proofs/NistP/Protocol/SchnorrBatchOracle.lean) | batchEquation_sound; verifyBatch_oracle, known_weights_pass |
| [SignTables](../proofs/NistP/Protocol/SignTables.lean), [BatchApi](../proofs/NistP/Protocol/BatchApi.lean) | makeTables_ok, laneTables_ok, pick_ok; batchRun_spec, verifyByColumns_spec, verifyByColumns_sound |
| [BatchRepeated](../proofs/NistP/Protocol/BatchRepeated.lean), [BatchUndecided](../proofs/NistP/Protocol/BatchUndecided.lean) | batchRun_repeated; batchRun_honest, columnsStatus_honest, batch_numbers, batch_numbers_two |
| [RareSteps](../proofs/NistP/Protocol/RareSteps.lean), [Vartime/Lattice](../proofs/NistP/Vartime/Lattice) | p384Portable_rare, p521Portable_rare; p384Portable_found, p521Portable_found, p384Portable_found_even, p521Portable_found_even, found_long, euclidHint_found, reduces |
| [Small/Verify](../proofs/NistP/Small/Verify.lean), [Small/Wholes](../proofs/NistP/Small/Wholes.lean) | once_decides, matches_iff; summed_real, timesKey_real, openPair_real |
| [Small/Routine/Stated](../proofs/NistP/Small/Routine/Stated.lean) | one theorem for each routine and setting; doubles |
| [Routines/Doubles](../proofs/NistP/Routines/Doubles/Main.lean) | routines |
| [Small/Extra](../proofs/NistP/Small/Extra) | verifyMultiples_real (Bases); half_size, equal_iff (Half); verifyEven_real (Even); tree_real (Lift); row_spec, equation, weightAt_inj, weightAt_sound (Batch); group_real, same_rare (Group); verdict_rare (Rare); verifying_real, multiples_right (Verifying); checks_all (Loops) |

</details>
