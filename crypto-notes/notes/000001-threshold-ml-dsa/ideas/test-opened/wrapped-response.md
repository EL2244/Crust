# Wrapped responses: public rejection tests for ML-DSA-65

Here we show how a nonce taken from the top bits of a uniform residue modulo $`q`$ makes both of ML-DSA-65's rejection tests public, and which values nevertheless have to stay hidden. [The reduction](gyre-reduction.md) and the signer [Gyre](gyre.md) are built on this construction.

In FROST the parties publish their responses freely, since the nonce is uniform in a group and perfectly hides the key. An ML-DSA [response is short](../ground/mldsa.md). Its nonce is uniform on an interval, the term $`c\mathbf{s}_1`$ shifts that nonce, and a response close to either end of the interval exposes the shift.

The construction keeps a uniform value in the protocol. The parties hold secret shares of a value $`\xi`$ that is uniform modulo $`q`$, add the key term to it as in a Schnorr response, and open the result. Its top bits form the short response, which we term the *wrapped response*. With it, both of the standard's tests become public, namely the bound on the response and the check on the rounded commitment. The sections below explain which values have to remain hidden, and why.

## The response test

The standard accepts $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ if it lies in a box. Coefficient by coefficient, the box is the nonce's interval trimmed at each end by roughly $`\beta = 196`$, which bounds each coefficient of the shift $`c\mathbf{s}_1`$. Because the shifted interval continues to cover the box, an accepted value has the same probability under every key. The test depends only on the sum, not on the nonce or the key separately.

The only reason a group must run the test in secret is that a rejected sum leaks, and $`2^{18.6}`$ rejected attempts are enough to recover the key.<sup>[measured](../../code/calc/security/attacks-signer-leaks.py)</sup> Were it safe to reveal the sum, the test would be a public range check.

## Wrapping the response modulo q

In ML-DSA-65 the nonce interval contains $`2\gamma_1 = 2^{20}`$ values, and $`q = 2^{23} - 2^{13} + 1`$ is slightly less than eight times as large. Each coefficient of $`\xi`$ is drawn uniformly from $`[0, q)`$, and $`\mathbf{y} = \lfloor \xi/8 \rfloor - \lfloor q/16 \rfloor`$. That is, $`\mathbf{y}`$ consists of the top 20 bits of $`\xi`$, centred on zero, and is a valid nonce. When the challenge $`c`$ is known, the parties open the key term with $`\xi`$ as a one-time pad:

```math
\psi = \xi + 8c\mathbf{s}_1 \bmod q
```

The *arc* is the set of residues within $`8\beta = 1{,}568`$ of $`0`$ on either side. A wrap of the sum modulo $`q`$ is possible only when $`\psi`$ is in the arc; for instance, $`\xi = 100`$ and a shift of $`-800`$ open as $`q - 700`$. Outside the arc, the equation holds over the integers. Since the shift $`8c\mathbf{s}_1`$ is a multiple of 8, it does not touch the three low bits, and dropping them leaves the response, $`\lfloor \psi/8 \rfloor - \lfloor q/16 \rfloor = \mathbf{y} + c\mathbf{s}_1`$.

Hence every party rejects the attempt (one nonce with one challenge) whenever a coefficient of $`\psi`$ falls in the arc, a rule we name *public rejection*. The probability that all 1,280 coefficients miss the arc is 0.62, the same as the pass rate of the norm test in the standard.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-wrap-dark.svg">
  <img src="../../figures/gyre-wrap.svg" width="640" alt="A value xi is uniform on the whole circle modulo q. Adding 8 c s1 gives psi, which is uniform too and may be opened. Cut at the top and divided by 8, the circle unrolls onto the interval of the response, and the arc around the cut lands on the two rejected ends.">
</picture>

**Figure 1.** Dividing by 8 sends the residues modulo $`q`$ to an interval slightly inside the standard's, and the arc around $`0`$ goes to its two rejected ends.

## The commitment test

The commitment is the subject of the second test. In the standard, each of the 1,536 coefficients of $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ is rounded to one of 16 cells, and the cell numbers make up $`\mathbf{w}_1`$. The standard requires $`\mathbf{w} - c\mathbf{s}_2`$ to lie no closer than $`\beta`$ to the edges of its cell. With cells of width $`2\gamma_2 = (q-1)/16`$, multiplying by 16 spreads each cell across the entire ring. Because cells are centred on multiples of $`2\gamma_2`$, $`\mathbf{w}`$ is shifted by roughly half a cell, which places the edges at $`0`$ after the multiplication. The formulas throughout omit that constant.

In addition, the parties draw secret *digits* $`\mathbf{u}`$ in $`[0, 16)`$, hold $`\mathbf{x}`$ and open $`\psi'`$:

```math
\mathbf{x} = 16\mathbf{w} + \mathbf{u}, \qquad \psi' = \mathbf{x} - 16c\mathbf{s}_2 \pmod q
```

An attempt is rejected when a coefficient of $`\psi'`$ lies in a second arc, which extends roughly $`16\beta`$ to either side of $`0`$. Here, a wrap corresponds to the shift $`c\mathbf{s}_2`$ having pushed $`\mathbf{w}`$ across an edge of its cell. Each of the two openings is a linear function of shared values.

The digits occupy the four low bits, mirroring the role of the three low bits of $`\xi`$ in $`\psi`$. After multiplication by 16, a value well within cell $`k`$ goes around the ring $`k`$ times, each wrap subtracting $`q`$, which is 1 modulo 16. If the digits were absent, the low bits of $`\psi'`$ would count the wraps and thereby expose the cell of $`\mathbf{w} - c\mathbf{s}_2`$. Comparing that with $`\mathbf{w}_1`$, which is the cell of $`\mathbf{w}`$, would then expose every wrap. In runs on two keys without digits, the low bits disclose $`\mathbf{s}_2`$ and lead to a forgery after $`2^{18}`$ attempts, even with the short masks described below in place.<sup>[measured](../../code/calc/security/attacks-gyre-wraps.py)</sup>

## Leakage from rejected attempts

Rejected attempts also open $`\mathbf{w}_1`$, $`\psi`$ and $`\psi'`$. While the pad $`\xi`$ is fresh, the pad $`\mathbf{x}`$ is not, because $`\xi`$ fixes $`\mathbf{y}`$, and through it $`\mathbf{w}`$ and every part of $`\mathbf{x}`$ but the digits. The three values are linked by the verification identity, with $`\psi`$ supplying $`\mathbf{z}`$, $`\mathbf{w}_1`$ a cell, and $`\psi'`$ the position within that cell. Any observer can check this identity, because $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ is published in full in this setting, [including its low bits](../ground/mldsa.md).

```math
\underbrace{\mathbf{A}\mathbf{z} - c\mathbf{t}}_{\text{from } \psi} = \underbrace{\mathbf{w} - c\mathbf{s}_2}_{\text{from } \mathbf{w}_1 \text{ and } \psi'}
```

On average, 0.48 coefficients of $`\psi`$ in an attempt fall in the arc, and an observer guesses which of them wrapped. Every guess produces a candidate $`\mathbf{z}`$, and only the correct candidate satisfies the identity. In the runs, every bound derived from a guess that satisfies the identity was correct.<sup>[measured](../../code/calc/security/attacks-gyre-wraps.py)</sup>

From the correct guess, an observer learns about the key. For a coefficient that opened as a small number $`a`$, $`\xi`$ equals $`a - 8c\mathbf{s}_1`$ modulo $`q`$. As $`\xi`$ is non-negative, the sum wrapped if and only if $`a - 8c\mathbf{s}_1`$ is negative. With $`c`$ public, this condition is a linear inequality on the key. By the same argument, the wraps of $`\psi'`$ disclose inequalities on $`\mathbf{s}_2`$. These leaks [accumulate](../walls/leaks-and-counts.md) over attempts. With full-size parameters, two keys and ideal shared steps, fitting these inequalities leads to a forgery after $`2^{19}`$ attempts using the wraps of $`\psi`$, and after $`2^{18}`$ using those of $`\psi'`$.<sup>[measured](../../code/calc/security/attacks-gyre-wraps.py)</sup> Simple averaging, which is a weaker method, recovers one polynomial of $`\mathbf{s}_1`$ in roughly $`2^{24}`$ attempts.<sup>[computed](../../code/calc/gyre/unmasked.py)</sup> Assuming a random hash and a uniform matrix, it recovers $`\mathbf{s}_1`$ with probability over 0.84 from $`2^{26}`$.<sup>[proof](../../proofs/leaks-to-keys.md#2-shown-wraps)</sup>

This dependence is removed by two *short masks*. A shared mask $`\mathbf{m}`$ is subtracted from the nonce, while a second shared mask $`\mathbf{m}'`$ is added to $`\mathbf{w}`$ before rounding, similar to how the threshold signer [Quorus](https://eprint.iacr.org/2025/1163) adds noise (section 3). Computed from the opened values, the two sides of the identity now differ by $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$. That difference is an MLWE sample shaped like a public key. Under MLWE, this makes the correct guess appear as random as an incorrect one (Figure 2). If a uniform vector replaces this sample, then $`(\mathbf{w}_1, \psi, \psi')`$ is uniform for every key, regardless of which function the hash is.<sup>[Lean](../../lean/Gyre/Online/Proof/LawView.lean#L50 "Gyre.Online.uniformView")</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-residual-dark.svg">
  <img src="../../figures/gyre-residual.svg" width="640" alt="An observer of a rejected attempt guesses which coefficients wrapped and computes a residual from the three opened values. Without masks the residual is zero for the right guess alone, which shows the wraps. With masks it is the MLWE sample A m minus m prime for the right guess, and looks as random as for a wrong one.">
</picture>

**Figure 2.** Difference between the two sides of the identity for each guess at the wraps of $`\psi`$, in attempts in which $`\psi'`$ did not wrap. Constants are omitted.

When an attempt passes, the parties open $`\mathbf{m}`$ and subtract it to form the response, which is safe by [the reduction](gyre-reduction.md). After a failure, $`\mathbf{m}`$ remains unopened. In this way the design realizes [conditional release](../across/conditional-release.md). Should a coordinator pass off a failure as a pass, it would receive the mask of a rejected attempt, and the wraps would be exposed once more.<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup> For this reason every party verifies that the opened values $`\mathbf{w}_1`$, $`\psi`$ and $`\psi'`$ are correct and carries out the tests itself before it releases its share of $`\mathbf{m}`$.

The pass rate is unaffected by $`\mathbf{m}`$. Because $`\gamma_1 - \lfloor q/16 \rfloor = 512`$, the nonce ends 512 short of the standard's interval on both sides. $`\mathbf{m}`$ takes values in $`[-288, 287]`$ and stays inside this margin. By contrast, $`\mathbf{m}'`$, which lies in $`[-9, 8]`$, does reduce the pass rate. To let the true low bits pass for any value of $`\mathbf{m}'`$, the second arc is widened, and 4.9% of passes are lost as a result. Including a public bound on the number of hints as a third test, the pass probability of an attempt is 0.185, versus 0.195 in the standard.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

The ranges contain 576 and 18 values respectively, and both counts are multiples of nine. Key coefficients of ML-DSA-65 range over the nine values from $`-4`$ to $`4`$. So a uniform value on a range of this kind amounts to a key coefficient plus a random multiple of nine. It follows that the sample [reduces to the MLWE instance of the key](gyre-reduction.md), so the assumption is the same lattice problems that ML-DSA-65 relies on.

Replacing MLWE with statistical masks is impractical. There are 1,536 coefficients in the sample, i.e. $`1536 \log_2 q = 35{,}326`$ bits. Making it uniform requires masks with the same number of bits, roughly 13 per coefficient in $`\mathbf{m}`$ and 12 in $`\mathbf{m}'`$. Keeping masks this wide closed until a pass would widen both arcs and make a pass at least $`2^{32}`$ times rarer.<sup>[computed](../../code/calc/gyre/circuit.py)</sup> This assumption becomes unnecessary if [the few coefficients close to a bound open their masks](band-opening.md), or if [the tests remain secret](../test-hidden/exact-tests.md).

## Preprocessing

The cost of public rejection is incurred in preprocessing. We describe it using an *arithmetic black box*: the ideal functionality provided by any *engine*, where an engine is whatever mechanism evaluates the computation among the parties, be it an MPC protocol or evaluation under FHE. The black box stores elements of $`\mathbb{F}_q`$. It applies linear maps free of charge, generates uniform values, and opens values or products. Costs are counted in multiplications.

The parties must have shared randomness of four kinds:

- the residue $`\xi`$ together with its bits, the source of the nonce;
- the masks $`\mathbf{m}`$ and $`\mathbf{m}'`$;
- the digits $`\mathbf{u}`$;
- a second uniform residue $`\mathbf{R}`$ with its bits, for use later in computing the cell numbers $`\mathbf{w}_1`$.

This randomness comes from three gadgets.

- *Random bits.* The parties open $`a^2`$ for a uniform $`a`$. The opening does not show which of the two roots $`a`$ is, and that choice is a uniform shared bit obtained for one multiplication. The digits and the multiples of nine in the masks are made from bits.
- *Random trits.* With $`3`$ a divisor of $`q - 1`$, opening $`a^3`$ leaves a uniform cube root of unity $`g`$ behind. The value $`g - g^2`$ is $`0`$ or $`\pm\sqrt{-3}`$, which gives a uniform element of $`\lbrace -1, 0, 1 \rbrace`$ for two multiplications in all, those that form $`a^2`$ and $`a^3`$. The sum of a trit and three times another trit has the distribution of a key coefficient, uniform on $`[-4, 4]`$.
- *Uniform residues with their bits.* The parties generate 23 bits and keep the number they form if a range test finds it below $`q`$.

The range test is built from quadratic residues. The number is at least $`q`$ when its top ten bits are all one and its other thirteen are not all zero, and in no other case. Denote by $`i`$ the number of ones among the top ten bits and by $`j`$ the number of zeros among the lower thirteen. Both are sums of shared bits and come at no cost. The condition for the number to be at least $`q`$ becomes $`i = 10`$ and $`j \lt 13`$.

By search one finds two runs of consecutive numbers modulo $`q`$. In one, $`296 + i`$ is a square except when $`i = 10`$. In the other, $`941781 + i + j`$ is a non-square except when $`i + j = 23`$. When $`i \lt 10`$, one factor of the product is a square and the other a non-square. When $`i = 10`$, neither factor is a square unless $`j = 13`$. The product of the two is a non-square if the number is below $`q`$, and not otherwise.<sup>[computed](../../code/calc/gyre/circuit.py)</sup> To read that bit, the parties multiply the product by a random square and open the result. No other information escapes, and the test costs three multiplications.

Last comes $`\mathbf{w}_1`$, which must be computed while $`\mathbf{w}`$, here with $`\mathbf{m}'`$ added, is kept hidden. The parties hold $`\mathbf{x} = 16\mathbf{w} + \mathbf{u}`$ modulo $`q`$. The cell number appears as a carry, because multiplying by 16 stretches one cell so that it spans the ring. In the integer division of $`16\mathbf{w} + \mathbf{u}`$ by $`q`$, the quotient is the cell's number, equal to $`\mathbf{w}_1`$ whenever the attempt is accepted, and the remainder is $`\mathbf{x}`$ viewed as an integer. Reduced modulo 16, with $`q \equiv 1`$, the equation $`16\mathbf{w} + \mathbf{u} = q\mathbf{w}_1 + \mathbf{x}`$ becomes $`\mathbf{w}_1 \equiv \mathbf{u} - \mathbf{x} \pmod{16}`$.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-clock-dark.svg">
  <img src="../../figures/gyre-clock.svg" width="640" alt="A coefficient w lies in cell 5 of the sixteen rounding cells. Multiplied by 16 it goes five full times round the ring of residues and ends at x. Each turn takes away q, which is 1 modulo 16, so on a clock of sixteen hours x stands five steps behind the digit u, and the gap is the high bits.">
</picture>

**Figure 3.** One coefficient. The four low bits count the wraps modulo $`q`$, since each wrap lowers the residue modulo 16 by one.

The task reduces to obtaining the four low bits of the shared field element $`\mathbf{x}`$. To get them, the parties open $`\mathbf{D} = \mathbf{x} - \mathbf{R}`$, where $`\mathbf{R}`$ is the second residue, whose bits are shared. Over the integers, $`\mathbf{x} = \mathbf{D} + \mathbf{R} - q \cdot \mathsf{carry}`$, with the carry being the bit that indicates $`\mathbf{R} \ge q - \mathbf{D}`$. Taken modulo 16, this separates into a shared part, named $`\mathbf{E}`$, and a public part:

```math
\mathbf{w}_1 \equiv \underbrace{\mathbf{u} - \mathbf{R} + \mathsf{carry}}_{\mathbf{E}} - \mathbf{D} \pmod{16}
```

The carry is obtained by comparing shared bits with a public number. That comparison and the reduction of $`\mathbf{E}`$ modulo 16 amount to 24 multiplications per coefficient. The comparison leaves out the eight lowest bits of $`\mathbf{R}`$ and errs only for values of $`\mathbf{x}`$ less than 256 below $`q`$. For those values $`\psi'`$ falls in the widened second arc, and the attempt is rejected anyway.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

## The signing circuit and its cost

These steps make up the Gyre signing *circuit*, that is, the computation on shared values that each engine can run. Before the message, the circuit opens only values that leave $`\xi`$, the masks and the digits uniform, and the FIPS 204 verifier, left unchanged, accepts each signature the circuit produces.<sup>Lean: [openings](../../lean/Gyre/Circuit/Statement.lean#L266 "Gyre.Circuit.Prepares"), [signatures](../../lean/Gyre/Circuit/Statement.lean#L278 "Gyre.Circuit.Signs"), [the verifier on bytes](../../lean/Fips204/Main.lean#L42 "Fips204.Main.agrees")</sup> In Lean the circuit and the verifier on field elements take the challenge from 256 bytes of one hash answer, and if those bytes run out they keep a challenge with fewer than 49 terms. The step to the verifier on bytes holds in the cases where ExpandA ends and SampleInBall ends inside these 256 bytes ([bounds in Lean](../../lean/BOUNDS.md#s3)). The circuit does not open the shared part $`\mathbf{E}`$ before the message is fixed. The reason is that [the reduction](gyre-reduction.md) reads $`\mathbf{w}_1`$ off a standard signature on that message. When an attempt fails, signing moves to the next prepared attempt.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-attempt-dark.svg">
  <img src="../../figures/gyre-attempt.svg" width="640" alt="One attempt in time. Before the message, three rounds draw the random values, one round opens D and six rounds compute the shared part E, all with products. After the message the parties open E, then psi and psi prime, and run the tests in public. On a pass they open the mask m, and on a failure they open nothing more.">
</picture>

**Figure 4.** A single attempt in black-box rounds, in which every multiplication comes before the message and none uses the secret key, while the message is followed by openings and nothing else.

One attempt needs 137,077 multiplications (Figure 5), and a full signature roughly 740,000.<sup>[computed](../../code/calc/gyre/circuit.py)</sup> With Shamir shares, a multiplication costs every party between one and two field elements, which brings a signature into the megabytes.<sup>[computed](../../code/calc/gyre/exact.py)</sup> Designs that [open all of <b>w</b>](../test-hidden/open-commitment.md) and [test one scalar](../test-hidden/one-scalar-test.md) avoid residue bits entirely and need many fewer bytes. Their proofs, however, program the hash, which this circuit's proof does not.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-products-dark.svg">
  <img src="../../figures/gyre-products.svg" width="640" alt="The 137,077 products of one attempt by purpose. Bits of the nonce take 29,440, bits of the comparison mask 35,328, range tests 8,490, the two short masks 20,480, the digits u 6,144, the carry 36,864 and spares 331. All but the carry only make randomness.">
</picture>

**Figure 5.** The multiplications of a single attempt, in which the range tests are part of the gadget for uniform residues and the carry is the step that computes $`\mathbf{E}`$.

Other pages deal with two remaining issues. Because the accepted ranges are narrower than those of the standard, a signature lies at statistical distance 0.58 from one made by a single signer.<sup>[computed](../../code/calc/gyre/circuit.py)</sup> That distance [does not affect unforgeability](gyre-reduction.md). In addition, the black box conceals [conditions that an engine has to satisfy](gyre.md).

Since ML-DSA-87 uses the same $`\gamma_1`$ and $`\gamma_2`$, both identities behind the wrap, $`8 \cdot 2\gamma_1 = 2^{23}`$ and $`16 \cdot 2\gamma_2 = q - 1`$, remain valid for it. Its key coefficients, on the other hand, have five possible values; this alters the masks, the windows and the gadget for small values. ML-DSA-44 has keys like those of ML-DSA-87. With $`2^{18}`$ values in its nonce interval, the factor 8 becomes 32, and having 44 cells rather than 16 calls for a reduction modulo 44. The circuit and the theorems, as stated, target ML-DSA-65.

## Related work and signers based on the circuit

Each part of the circuit has counterparts in published work.

- Rounding. The factor 16 is borrowed from side-channel masking, in [Azouaoui et al., 2022](https://eprint.iacr.org/2022/1406) (Algorithm 7). [Coron et al., 2023](https://eprint.iacr.org/2023/896) generalise it to 44 cells, and Quorus employs it in MPC (section 4.3).
- Carries in preprocessing. [TALUS](https://arxiv.org/abs/2603.22109v5) is another design that settles carries during preprocessing. It tests the low bits of $`\mathbf{A}\mathbf{y}`$ on shares at that stage, and caps how many signatures a key may produce.
- Rejected attempts. Quorus runs both tests in secret. Rejected commitments stay hidden under MLWE in [Mithril](https://eprint.iacr.org/2026/013) and under a rounding assumption in [Trilithium](https://eprint.iacr.org/2025/675). [SUCRE](https://eprint.iacr.org/2026/2248) unmasks, in shuffled order, the tested values of one device, under a new rounding assumption.
- Gadgets. Bits from squares, residues with their bits and the opening of $`\mathbf{x} - \mathbf{R}`$ follow [Damgård et al., 2005](https://eprint.iacr.org/2005/140) (sections 3 and 4), and trits from cubes follow [Cascudo and Schnyder, 2021](https://eprint.iacr.org/2020/183) (section 4). Tests based on quadratic residues date from Feige, Kilian and Naor, as told in [Yu, 2011](https://eprint.iacr.org/2011/539).

[Behnia, Chen and Masny, 2021](https://eprint.iacr.org/2021/924) (section 1.2) describe a related form of the wrapped response. With a verifier of their design that places no bound on the response, a nonce uniform modulo $`q`$ makes any test on the response unnecessary.

[Antiphon](../chain/obstacles.md#antiphon), a variant of our construction, wraps exactly modulo $`2\gamma_1`$ and $`2\gamma_2`$, but its shares must then live under three moduli. Graupel's [lock](../test-hidden/graupel-lock.md) is another way to hide a rejected response, behind an LWE sample. If a proof programs the hash, it may move the edges of the cells (the point where the ring is cut), and [a secret choice among several cuts](best-cut.md) then saves attempts.

Signers that evaluate the circuit make different trust assumptions.

- [Gyre](gyre.md) evaluates it with an honest majority.
- [Unaided Gyre](../test-hidden/moulin-steps.md), given in sketch form, evaluates it with other masks against $`T - 1`$ corrupt parties.
- [With helpers](gyre-helped.md), in which $`2T - 1`$ or more parties do the preprocessing and $`T`$ sign, it withstands $`T - 1`$ corruptions for 892 kB at 9 of 25.<sup>[measured, scaled](../../benchmarks/README.md#signing-9-of-25)</sup>
- For three parties, [Nunatak](nunatak.md) shrinks the circuit to one binary addition and sends 57 kB over direct links in batches of 32<sup>[computed](../../proofs/nunatak-rate.md#2-the-figures)</sup> (106 kB [measured](../../benchmarks/README.md#signing-2-of-3) with the code's relay, at the design's pass rate).
- [Under encryption](gyre-encrypted.md), with no helpers, the circuit tolerates $`T - 1`$ corruptions if the key is dealt and assumptions similar to Graupel's hold.

For a large group with all but one party corrupt and no helpers, the MPC engines we know of are all expensive ([oblivious transfer](nunatak-ot.md), [silent squares](../test-hidden/silent-squares.md), [silent norms](silent-norms.md)), and a cheap engine is an open problem.

Two or three signers get by on a good deal less, by way of an engine based on [audited transfers](nunatak-two.md) in long sessions. This engine is based on LPN at noise weights with no stated security level, and [each record that is never cleared](nunatak-two.md#leakage-from-incorrect-carries-and-the-audit) weakens its security bound by a fixed factor.

## Specification, proofs and code

[Specification](../../specs/gyre.md), [proofs](../../proofs/gyre.md), [Lean](../../lean/Gyre/) and [code](../../code/gyre/).

[A dealer that prepares the nonce](dealt-wrap.md) leaves the signers with purely linear steps,<sup>[proof](../../proofs/dealt-wrap.md)</sup> but the dealer can learn the key from one signature, which a run at 2 of 2 on a model at real sizes bears out.<sup>[measured](../../code/calc/variants/dealt_wrap_inputs.py)</sup>
