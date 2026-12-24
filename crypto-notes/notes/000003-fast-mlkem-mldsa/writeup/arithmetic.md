# Polynomial arithmetic

The layouts, bounds and identities that underlie the two arithmetic sections of [the front page](../README.md#ml-kem-arithmetic) are gathered here, in the notation those sections use. Numerical checks of the identities are in [formulas.py](../code/tools/formulas.py), and [counts_arith.py](../code/tools/counts_arith.py) prints the bounds and the instruction counts. The ML-KEM generators are [kem_x86.py](../code/gen/kem_x86.py) and [kem_a64.py](../code/gen/kem_a64.py). Those for ML-DSA are [dsa_ring_x86.py](../code/gen/dsa_ring_x86.py), [dsa_x86.py](../code/gen/dsa_x86.py), [dsa_a64.py](../code/gen/dsa_a64.py) and [dsa_sample_a64.py](../code/gen/dsa_sample_a64.py).

## ML-KEM

### Base multiplication

The x86-64 code stores the vector operand $b$, which is used with every row of the matrix, as the pairs $(b_0,b_1\gamma)$ and $(b_1,b_0)$. Two `vpmaddwd` instructions (`vpdpwssd` on the 512-bit targets) then multiply a register of the matrix in the order the sampler produces it. The Neon code splits the coefficients into even and odd ones and works with long multiply-accumulate instructions. Every coefficient of a row is a sum of at most eight products. The sum is accumulated in 32 bits and reduced once. This follows [Abdulrahman et al.](https://eprint.iacr.org/2022/112) and, before them, [Chung et al.](https://eprint.iacr.org/2020/1397). Key generation seeds the accumulator with the error term and, on Neon, finishes with a Barrett reduction rather than a Montgomery one.

### Bounds

The only reductions in the forward NTT are those inside its multiplications. On its inputs, noise and decompressed ciphertexts (on x86-64 [read as signed numbers](#small-inputs)), its output lies within 14,800 on x86-64 and within 17,600 on Neon, and it is fed directly to the base multiplication, whose other operand is at most 4,095. After its Montgomery reduction a row on x86-64 lies within 9,062. This bound doubles in the first layer of the inverse, whose root is 1, and is 30,559 after all seven layers. On Neon the final bound for ML-KEM-768 is 32,438, and in ML-KEM-1024 half of the coefficients are reduced once.

The inverse is computed as a cyclic transform with Cooley–Tukey butterflies, which leaves coefficient $j$ multiplied by $128\cdot17^j$, and one last multiplication for each coefficient removes this factor. Six layers plus this last multiplication use 1,024 multiplications, as many as seven Gentleman–Sande layers with $1/128$ folded into the last. The constant of the last multiplication cancels $17^j$, $128$ and the Montgomery factor, and in encryption it also carries the factor $2^d$. On x86-64, compression uses $\mathrm{Compress}_d(x)=\lfloor y/q\rceil-y\,q^{-1} \pmod{2^d}$ for a small $y\equiv2^dx \pmod q$. Neon uses a variant that rounds down. For a nonnegative $z\equiv2^dx+(q-1)/2 \pmod q$,

```math
\mathrm{Compress}_d(x)=\lfloor z/q\rfloor+\left(\tfrac{q-1}{2}-z\right)q^{-1} \pmod{2^d},
```

which the code evaluates in three to five instructions, depending on $d$.

### Small inputs

The root of the first forward layer is $17^{64}\equiv-1600$. For $\eta=2$ the plain product is within 3,200, and the x86-64 code does not reduce it. On Neon, a coefficient after two layers is a sum of four terms, each a fixed root times a noise value. Every term is a `tbl` lookup, on the four noise bits for $\eta=2$ and, for $\eta=3$, on the number of set bits among the six once the second three are inverted, so these layers have no multiplications. In decryption the x86-64 code reads each $d$-bit ciphertext field as a signed number, which changes $\mathrm{Decompress}_d$ by a multiple of $q$ and halves the input range.

### Register layout

With 512-bit registers, three bits of a coefficient's index select the register and five the position. Each of the last four layers begins by exchanging a register bit with a position bit, and a fifth exchange restores the order of FIPS 203. That order matters only in the NTT domain. In the normal domain, noise sampling, decompression and packing shuffle bytes anyway and can produce or accept any order. We choose the one under which nine of the ten exchanges in a transform and its inverse are shuffles without an index register. The generator that emits the assembly records which coefficients each register holds and derives the root and shuffle tables from that record. With 256-bit or Neon registers a polynomial passes through memory between routines, and the longer Neon loops are [software pipelined](../code/gen/stages_a64.py).

### Matrix sampling

A register of 12-bit candidates is compared with $q$ and compacted by `vpcompressw` or by a table of shuffles, as in [Gueron and Schlieker](https://eprint.iacr.org/2016/467).

## ML-DSA

### Windows

The signer never transforms $s_1$, $s_2$, $t_0$ or $c$. Storing $-s,s,-s$ in a row makes $\pm X^is$ a run of 256 consecutive entries, which we term a *window*. Each product with $c$ is a sum of $\tau$ windows, an additive technique that [several papers](references.md#products-with-the-challenge) develop for vector hardware. Two entries in $[0,2\eta]$ share each byte $g$ of a window, while the code keeps separate sums of $g$ and of $g\gg4$. When $\eta=2$, nibble sums never exceed $4\tau\le240$, and three windows can be added prior to that shift since $3\cdot4<16$. For $\eta=4$ every window is shifted, and the 49 terms are split into sums of 25 and 24. x86-64 has no byte shift, and a 16-bit shift brings in the low half of the neighbouring byte. The sum of those halves modulo 16 is known at the end and is subtracted once.

For $ct_0$ a signed 16-bit word has room for seven terms. Neon widens after each group of seven, while x86-64 accumulates each word $g$ and $g\gg4$ as it does for bytes and widens once. The check $\|ct_0\|_\infty<\gamma_2$ can fail only for ML-DSA-44, since the other two sets have $2^{12}\tau<\gamma_2$.

### Checks

The mask is sampled in packed form, as $\gamma_1-y$, and the signature stores $\gamma_1-z$. One pass therefore unpacks, subtracts $cs_1$, checks and packs, and $y$ is not kept unpacked. The packed $z$ remains in the signer's scratch memory until the attempt has cleared all of its checks, because [many rejected $z$ paired with their $c$ leak the key](signing-time.md#limits-of-the-argument). The second check, after that on $z$, is $|w_0-cs_2|<\gamma_2-\beta$ with $w_0=\mathrm{LowBits}(Ay)$, and the hints are obtained by comparing $w_0-cs_2+ct_0$ with $\pm\gamma_2$, the value $-\gamma_2$ giving a hint exactly when $w_1\ne0$ (§5.1 of the [Dilithium specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf)). The checks are made polynomial by polynomial, like those of [Zheng et al.](https://arxiv.org/abs/2306.01989). Of the 8, 11 and 15 products $cs_1$ and $cs_2$ for the three parameter sets, an attempt computes 4.8, 6.6 and 9.5 on average.

### Forward NTT

A Shoup multiplication rounds down on x86-64 and adds approximately $q$ to the bound at every layer. The Neon version rounds to nearest and adds about $q/2$. Inputs within $2^{19}$ give outputs within $8.2q$ on x86-64 and $4.2q$ on Neon.

### Rows on x86-64

The computation of a row of $Ay$ ends with the inverse NTT. On x86-64 the inverse uses the butterfly $(x+y,\,w(x-y))$, whose sums fit in 32 bits in every layer. Multiplying even and odd coefficients separately puts the 64-bit sums of a row in different registers. The first inverse layer takes these as its inputs and forms their sum and difference in 64 bits ahead of the Montgomery reduction, with no interleaving. The factor $2^{32}/256$ is folded into the first root each coefficient meets. Coefficient $j$ is first multiplied in the layer fixed by the lowest set bit of $j$, so $j=0$ is the only coefficient that needs a multiplication of its own. The inverse for 512-bit registers has 65 rather than 72 Shoup multiplications of whole registers, plus seven reductions of the last sums, each by a single product.

### Rows on Neon

The 64-bit sum of a row is below $49q^2<2^{52}$, so its bits from position 22 upward fit in a word, and a Barrett reduction with two multiplications leaves a value within $0.95q$. The inverse is computed as a cyclic transform, like [that of ML-KEM](#bounds). In its first four layers the root is often 1 across a whole register, and the total is 260 multiplications rather than 288. Neoverse N1 issues a vector multiplication every second cycle, a quarter of the [rate](../bench/results/rates.tsv) of V1 and V2. On that core some multiples of $q=2^{23}-2^{13}+1$ are computed with two shifts and three additions.

### UseHint

Let $m=(q-1)/2\gamma_2$, and for $r$ in $[0,q)$ let $u=\lfloor(r-1)/\gamma_2\rfloor \bmod 2m$ number the half-intervals. Then

```math
\mathrm{UseHint}(h,r)=\lfloor((u\oplus h)+1)/2\rfloor \bmod m.
```

The Neon code evaluates this formula and derives $u$ from $-r$. The x86-64 code computes $2r_1+[r_0>0]$ from the quotient by $\gamma_2$ of $q-1-\gamma_2-r$ modulo $q$. Its Decompose also starts from that mirrored value and handles the special case with one minimum.

### Verification

The term $-c\,t_12^{13}$ adds one product to each row and does not require a separate inverse NTT. The matrix sampler rejects roughly one candidate in 1,024. It stores four registers of candidates, tests them jointly and, after a rejection, goes through the group again in smaller steps. [pqc-mlir](https://arxiv.org/abs/2612.14665) does the same block by block.
