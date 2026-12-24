# Unaided Moulin: the preprocessing engine

For implementers, this file specifies the lattice protocol that underlies [unaided Moulin](moulin-unaided.md). It covers how $`\lvert S\rvert \le 128`$ parties, all but one of them corrupt, obtain shared random values and products modulo $`P`$, run a program on them and check the result. Channels, tosses and encodings are reused from that file, and the samplers from the [signing layer](moulin-signing.md). The [proof](../proofs/moulin-unaided-engine.md) spells out what is assumed and what is claimed.

The engine follows the preprocessing of [SPDZ](https://eprint.iacr.org/2011/535), and its secrets expire after one session. Each party uploads ring-LWE samples whose noise is wider than $`P`$, and the residue of that noise modulo $`P`$ is the party's share of random values. The square of the summed secret is opened under masks over two rounds, after which a third round decrypts all products. Next, a program opens masked values. At the end one proof, the *final check*, covers each upload and each opened value. Until that check passes, any value of the session may leak.

The basis for using ciphertext noise as shares is [Gentry, Peikert and Vaikuntanathan, 2008](https://eprint.iacr.org/2007/432) (Corollary 2.8): a Gaussian above the smoothing parameter is nearly uniform modulo a sublattice. [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) (section 8.3) use the noise in a related way: the message there is the residue of the noise modulo the plaintext modulus. Ciphertexts that share a common public part and add up to one under the sum of the keys appear in [Asharov et al., 2012](https://www.iacr.org/archive/eurocrypt2012/72370479/72370479.pdf) (section 3). [The proof](../proofs/moulin-unaided-engine.md#references) names the other sources, including the ones behind the final check.

**Table 1. The engine's rounds**

| Round | Step | Section |
|-|-|-|
| 0 | nonces, which fix $`\mathsf{sid}`$ ([protocol](moulin-unaided.md), section 3.1) | |
| 1 | Upload | 4.1 |
| 2 | toss 1 opens; JointKey | 4.2 |
| 3 | Multiply | 4.3 |
| 4 to $`\mathsf{last}`$ | the program: 14 rounds in key generation, 8 in a batch, 2 in a resharing | 5 |
| $`\mathsf{last} + 1`$ | toss 2 opens | 6.1 |
| $`\mathsf{last} + 2`$ | Commit | 6.3 |
| $`\mathsf{last} + 3`$ | toss 3 opens | 6.1 |
| $`\mathsf{last} + 4`$ | Respond | 6.4 |
| $`\mathsf{last} + 5`$ | Check, then an empty echo | 6.5 |

## 1. Rings

Put $`\mathsf{n} = 16{,}384`$ and $`\mathcal{O} = \mathbb{Z}[Z]/(Z^{\mathsf{n}} + 1)`$, with subrings $`\mathcal{O}_e = \mathbb{Z}[Z^{16}]`$ of degree 1,024 and $`\mathcal{O}_0 = \mathbb{Z}[Z^{128}]`$ of degree 128. An element is the vector of its coefficients by rising power, and an element of $`\mathcal{O}_e`$ or $`\mathcal{O}_0`$ lists only its 1,024 or 128 coefficients. A list is one vector, entry after entry. A value lies *within* $`\mathsf{b}`$ if each coefficient has size at most $`\mathsf{b}`$.

- *Slots.* Put $`\mathsf{rt} = 7^{(P-1)/2\mathsf{n}} \bmod P`$. Slot $`\iota \lt \mathsf{n}`$ of $`\mathsf{x} \in \mathcal{O}`$ is $`\mathsf{x}(\mathsf{rt}^{2\iota+1}) \bmod P`$. Products act slot by slot. $`\mathsf{Unslot}(\mathsf{w})`$ has the coefficients $`(\sum_\iota \mathsf{w}_\iota \mathsf{rt}^{-(2\iota+1)k}) \bmod^{\pm} P`$, so its slots are $`\mathsf{n}\mathsf{w}_\iota`$, and the constant term of $`\mathsf{Unslot}(\mathsf{w})\mathsf{x}`$ is $`\sum_\iota \mathsf{w}_\iota \cdot \text{slot}_\iota(\mathsf{x})`$ modulo $`P`$.
- *Parts.* Write $`\mathsf{x} = \sum_{k \lt 128} Z^k \mathsf{x}^{[k]}`$ with $`\mathsf{x}^{[k]} \in \mathcal{O}_0`$. $`\mathsf{low}(\mathsf{x})`$ lists the parts 0 to 41, and $`\mathsf{const}(\mathsf{x})`$ is the constant term. $`\mathsf{pack}(\mathsf{sk}, \mathsf{uk}) \in \mathcal{O}_e^{32}`$ lists the 16 components of $`\mathsf{sk}`$ over $`\mathcal{O}_e`$ (component $`k`$ has the coefficients at $`16\iota + k`$), then those of $`\mathsf{uk}`$.
- *Inner products.* For weights $`\mathsf{w}`$ on the coefficients of a list $`\mathsf{x}`$, $`\mathsf{lift}(\mathsf{w}, \mathsf{x}) \in \mathcal{O}_0`$ sums each part of each entry times $`\mathsf{w}_0 - \sum_{0 \lt k \lt 128} \mathsf{w}_k Z^{128(128-k)}`$, where $`\mathsf{w}_0, \dots, \mathsf{w}_{127}`$ are the weights on that part. It is linear over $`\mathcal{O}_0`$, and its constant term is $`\langle\mathsf{w}, \mathsf{x}\rangle`$. An element of $`\mathcal{O}_e`$ has 8 parts and one of $`\mathcal{O}_0`$ has one.
- *Rounding.* $`\lfloor \mathsf{x}/\mathsf{g} \rceil = \lfloor (2\mathsf{x} + \mathsf{g})/2\mathsf{g} \rfloor`$, and $`\mathsf{near}(\mathsf{x}, \mathsf{y}) = \mathsf{x} + ((\mathsf{y} - \mathsf{x}) \bmod^{\pm} P)`$ is the integer nearest to $`\mathsf{x}`$ that equals $`\mathsf{y}`$ modulo $`P`$.

## 2. Parameters

**Table 2. Constants.** The conditions that the proof asks of them are checked by a [script](../code/calc/moulin/engine_figures.py).

| Symbol | Value | Role |
|-|-|-|
| $`\mathsf{p}_0, \mathsf{p}_1, \mathsf{p}_2, \mathsf{p}_3`$ | $`2^{50} - 591`$, $`2^{34} - 143`$, $`2^{34} - 207`$, $`2^{46} - 1103`$ | primes, each 17 modulo 32 |
| $`\mathsf{Q}_1, \mathsf{Q}_2, \mathsf{Q}_3`$ | $`\mathsf{p}_0\mathsf{p}_1\mathsf{p}_2\mathsf{p}_3`$, $`\mathsf{p}_0\mathsf{p}_1\mathsf{p}_2`$, $`\mathsf{p}_1\mathsf{p}_2`$ | moduli of 164, 118 and 68 bits |
| $`\Upsilon`$; $`\Theta`$ | $`29 \cdot 2^{54}`$; $`2^{40}`$ | gaps of the joint key; of escrow and commitment |
| $`\mathsf{bt}`$ | $`40 + \lceil\log_2(15\lvert S\rvert + 1)\rceil`$ | bits of a product share |
| $`\mathsf{b}_{\mathrm{key}}`$ | $`27 \cdot 2^{38}`$ | bound in E1 |
| $`\mathsf{pb}_1, \mathsf{pb}_2, \mathsf{pb}_3`$ | $`17 \cdot 2^{127}`$, $`5 \cdot 2^{39}`$, $`3 \cdot 2^{42}`$ | bounds on squared lengths in E2 |
| $`\mathsf{b}_z`$; $`\mathsf{b}_K`$; $`\mathsf{b}_L`$ | 4,600; $`27 \cdot 2^{45}`$; $`19 \cdot 2^{151}`$ | bounds in E5 and E7 |
| $`\mathsf{h}_L`$; $`\mathsf{m}_L`$ | $`9 \cdot 2^{152}`$; $`15 \cdot 2^{134}`$ | half-width and margin in E3 |
| $`\mathsf{h}_K`$; $`\mathsf{m}_K`$ | $`3 \cdot 2^{47}`$; $`17 \cdot 2^{15}`$ | half-width and margin in E4 |

These constants are one joint fit. They hold for at most 128 parties and for layouts within the caps of section 5.3, and several conditions of the proof have little room.

**Distributions.** $`\mathsf{Chain}`$ and its weights $`\mathsf{a}_i`$ are those of the signing layer. $`\mathsf{Small}`$ is Gauss of the [signing layer](moulin-signing.md#21-discrete-gaussians) with the width 4.2 in place of 13.2 and the top entry 48 in place of 155, in the table and in its sum. An *interval mask* of half-width $`\mathsf{h}`$ is uniform on the integers of $`[-\mathsf{h}, \mathsf{h})`$, and its *inner range* for the margin $`\mathsf{m}`$ is $`[-\mathsf{h} + \mathsf{m}, \mathsf{h} - \mathsf{m})`$.

**Table 3. A party's draws.** Each coefficient is drawn on its own.

| Step | Values | Shape | Distribution | Stream name, number |
|-|-|-|-|-|
| Upload | $`\mathsf{sk}, \mathsf{uk}, \mathsf{ck}`$; $`\mathsf{e}_0, \mathsf{e}_1, \mathsf{e}_4`$ | $`\mathcal{O}`$ each | $`\mathsf{Small}`$ | own name, 0 |
| | $`\mathsf{rk}, \mathsf{e}_2`$; $`\mathsf{e}_3`$; $`\mathsf{cn}, \mathsf{e}_5`$ | $`\mathcal{O}_e^6`$; $`\mathcal{O}_e^{32}`$; $`\mathcal{O}_0^{42}`$ | $`\mathsf{Small}`$ | own name, 0 |
| | $`\mathsf{nz}_j`$ | $`\mathcal{O}`$ | $`\mathsf{Chain}(16; 3\mathsf{a}_{16})`$, width $`7.66 P`$ | nz, $`j`$ |
| | $`\mathsf{ym}_1, \mathsf{ym}_2, \mathsf{ym}_3`$ | $`\mathbb{Z}^{256}`$ each | $`\mathsf{Chain}(21; 4\mathsf{a}_{21})`$, $`\mathsf{Chain}(5; 3\mathsf{a}_5)`$, $`\mathsf{Chain}(6)`$ | ym, 0 to 2 |
| | $`\mathsf{gm}`$ | $`\mathcal{O}_0^{36}`$ | uniform modulo $`\mathsf{Q}_1`$ | gm, 0 |
| | $`\mathsf{iv}`$; $`\mathsf{lg}`$ | $`\mathbb{Z}^{24}`$ each | interval $`\mathsf{h}_L`$; $`\mathsf{Chain}(51)`$ | lane-interval, 0; lane, 0 |
| JointKey | $`\mathsf{kd}, \mathsf{kd}'`$ | $`\mathcal{O}`$ each | $`\mathsf{Chain}(13; 3\mathsf{a}_{13})`$ | lk, 0; fk, 0 |
| Multiply | $`\mathsf{hw}_\pi`$; $`\mathsf{pm}_\pi`$ | $`\mathbb{Z}_P^{\mathsf{n}}`$; $`\mathcal{O}`$ | uniform; $`\mathsf{Chain}(45)`$ | hm, $`\pi`$; pm, $`\pi`$ |
| Commit | masks $`\tilde{\mathsf{v}}`$ of $`\mathsf{rk}, \mathsf{sk}, \mathsf{uk}, \mathsf{ck}, \mathsf{cn}, \mathsf{e}_2, \dots, \mathsf{e}_5`$ | as $`\mathsf{v}`$ | $`\mathsf{Chain}(3)`$ | own name, 1 |
| | $`\mathsf{iv}_{\mathsf{lk}}, \mathsf{iv}_{\mathsf{fk}}`$; $`\mathsf{dr}_{\mathsf{lk}}, \mathsf{dr}_{\mathsf{fk}}`$ | $`\mathcal{O}`$ each | interval $`\mathsf{h}_K`$; $`\mathsf{Chain}(15; 2\mathsf{a}_{15})`$ | lk, fk, 1; lk, fk, 2 |

In each step that draws, a party takes as its key $`\mathsf{dk}`$ the first 64 bytes of the stream of coins with key early, step engine and number $`\iota`$ ([protocol](moulin-unaided.md), section 3.1), where $`\iota`$ is the step's round (1, 2, 3 and $`\mathsf{last} + 2`$), and reads the streams $`G(\texttt{draw}, \mathsf{dk}, \text{name}, \cdot)`$. A Gaussian vector with number $`k`$ reads the four streams $`4k, \dots, 4k+3`$, coefficient $`\iota`$ from stream $`4k + (\iota \bmod 4)`$, with one call of Gauss for each weight in order. A uniform or interval vector reads stream $`4k`$ by rejection, prime after prime; an interval value is uniform modulo $`2\mathsf{h}`$, less $`\mathsf{h}`$. A stream number is a 16-bit little-endian integer, and a name is its ASCII bytes; the own names are sk, uk, ck, rk, cn and e0 to e5. The proof treats these streams as fresh random bytes.

## 3. The reference string

An element modulo a product of primes reads one stream $`G(\texttt{crs}, \text{name}, [\text{seed}], k, k', \text{index of the prime})`$ for each prime, with 16-bit numbers and the prime's subscript, 0 to 3, as its index, and joins the residues by the Chinese remainder theorem.

| Name | Element | $`k`$, $`k'`$ | Modulus | Ring |
|-|-|-|-|-|
| ct | $`\mathsf{A}_j`$ for ciphertext $`j`$ | $`j`$, 0 | $`\mathsf{Q}_1`$ | $`\mathcal{O}`$ |
| cm; ka; ca, cb | $`\mathsf{cm}`$; $`\mathsf{ka}`$; $`\mathsf{ca}, \mathsf{cb}`$ | 0, 0 | $`\mathsf{Q}_1`$; $`\mathsf{Q}_2`$; $`\mathsf{Q}_3`$ | $`\mathcal{O}`$ |
| ae | $`\mathsf{U}`$, 6 by 6 | row, column | $`\mathsf{Q}_3`$ | $`\mathcal{O}_e`$ |
| w | $`\mathsf{V}_i`$ for party $`i`$, 32 by 6 | $`32(i-1) + \text{row}`$, column | $`\mathsf{Q}_3`$ | $`\mathcal{O}_e`$ |

Only $`\mathsf{V}_i`$ takes the CRS seed, and only in a batch or resharing. Key generation has no seed, so the static proof plants its trapdoors at the start. It plants them at the corrupt places of generating committees that are [named by then](../proofs/moulin-unaided.md#10-what-is-covered-and-what-is-open), or else at all places, for [more terms of module-LWE](../proofs/late-key-generation.md#2-the-theorems): $`128T`$ for each key generation, at thresholds up to $`T`$. The [adaptive proof](../proofs/adaptive-moulin-unaided.md) also plants them at all places. It models the PRF as a random oracle, and it loses 6 to 7 bits on module-LWE and up to 4.4 bits at 17 signers on ring-LWE and the statistical terms. All other elements are constants, and each party expands them itself.

## 4. Random values and products

A *layout* (section 5.3) fixes the number of ciphertexts and a list of *pairs* $`\pi = (j, j')`$. Ciphertexts, pairs, and the rows and columns of $`\mathsf{U}`$ and $`\mathsf{V}_i`$ are numbered from 0. Parties of $`S`$ have *ranks* $`0, 1, \dots`$ by rising index. A superscript $`(i)`$ marks a party's own value, and a field of a reply drops it. A field modulo a product of primes travels as one vector for each prime, over all its entries. Each $`\mathsf{ct}_j`$, each $`\mathsf{cl}_{\mathsf{c}}`$, each first move and each $`\mathsf{pr}_\iota`$ is a field, and the product shares of all pairs are one field. A field with a modulus is summed modulo it, and other fields are summed over the integers with $`\lceil\log_2\lvert S\rvert\rceil`$ more bits. There C3 tests only length and padding, and E1, E2 and E5 bound the values. A signed integer of $`\mathsf{b}`$ bits travels as $`\mathsf{x} + 2^{\mathsf{b}-1}`$, and a sum of $`\lvert S\rvert`$ of them is read less $`\lvert S\rvert 2^{\mathsf{b}-1}`$, a listed one less $`2^{\mathsf{b}-1}`$. Residues go in the order of the primes' indices. Table 4 of the [protocol](moulin-unaided.md#appendix-bytes) gives the place of the engine's fields in a round, and they keep the order given here. Round 4 of key generation and resharing carries the field for C9, then the values that receivers list, then the openings. Section 4.4 gives an optional form of round 3, whose digits the coordinator unpacks before it adds them.

### 4.1 Upload

**Table 4. Fields of round 1.** A field is its map on the party's secrets plus its error.

| Field | Map | Error | Modulus | Route | Purpose |
|-|-|-|-|-|-|
| $`\mathsf{Ua}`$ | $`\mathsf{U}\mathsf{rk}`$ | $`\mathsf{e}_2`$ | $`\mathsf{Q}_3`$ | listed | binds $`\mathsf{rk}`$ |
| $`\mathsf{ct}_j`$ | $`\mathsf{A}_j\mathsf{sk}`$ | $`\mathsf{ph}_j`$ | $`\mathsf{Q}_1`$ | summed | random values |
| $`\mathsf{Ka}`$ | $`\mathsf{ka}\cdot\mathsf{sk}`$ | $`\mathsf{e}_0`$ | $`\mathsf{Q}_2`$ | summed | joint key |
| $`\mathsf{Kb}`$ | $`\Upsilon\mathsf{sk} - \mathsf{ka}\cdot\mathsf{uk}`$ | $`\mathsf{e}_1`$ | $`\mathsf{Q}_2`$ | summed | joint key |
| $`\mathsf{Ub}`$ | $`\mathsf{V}_i\mathsf{rk} + \Theta\cdot\mathsf{pack}(\mathsf{sk}, \mathsf{uk})`$ | $`\mathsf{e}_3`$ | $`\mathsf{Q}_3`$ | summed | escrow |
| $`\mathsf{Ca}`$ | $`\mathsf{ca}\cdot\mathsf{ck}`$ | $`\mathsf{e}_4`$ | $`\mathsf{Q}_3`$ | summed | binds $`\mathsf{ck}`$ |
| $`\mathsf{Cb}`$ | $`\mathsf{low}(\mathsf{cb}\cdot\mathsf{ck}) + \Theta\mathsf{cn}`$ | $`\mathsf{e}_5`$ | $`\mathsf{Q}_3`$ | summed | binds $`\mathsf{cn}`$ |
| $`\mathsf{Cm}`$ | $`\mathsf{low}(\mathsf{cm}\cdot\mathsf{ck}) + \mathsf{cn}`$ | $`(\mathsf{ym}, \mathsf{gm})`$ | $`\mathsf{Q}_1`$ | summed | commits to the masks of the check |

**Upload**
1. Make the draws of Table 3.
2. Set the constant terms of $`\mathsf{gm}_0, \dots, \mathsf{gm}_{11}`$ to 0. For lane $`l \lt 3`$ and digit $`k \lt 8`$ put $`\mathsf{lm}_{l,k} = \mathsf{iv}_{8l+k} + \mathsf{lg}_{8l+k}`$. Replace $`\mathsf{lm}_{l,0}`$ by $`\mathsf{near}(\mathsf{lm}_{l,0}, -\sum_{k \gt 0} 45^k\mathsf{lm}_{l,k})`$, so that $`\sum_k 45^k\mathsf{lm}_{l,k} \equiv 0 \pmod P`$. Set the constant term of $`\mathsf{gm}_{12+8l+k}`$ to $`\mathsf{lm}_{l,k}`$.
3. For each ciphertext $`j`$ form the sample $`\mathsf{sa}_j = \mathsf{A}_j\mathsf{sk} + \mathsf{nz}_j \bmod \mathsf{Q}_1`$ in $`[0, \mathsf{Q}_1)`$ and its residue $`\mathsf{res}_j = \mathsf{sa}_j \bmod^{\pm} \mathsf{p}_0`$. The *phase* is $`\mathsf{ph}_j^{(i)} = \mathsf{nz}_j - \mathsf{res}_j`$, and $`\mathsf{ct}_j^{(i)} = \mathsf{sa}_j - \mathsf{res}_j`$ is a multiple of $`\mathsf{p}_0`$.
4. Send the fields in the order of Table 4, with $`\mathsf{ct}_j^{(i)}/\mathsf{p}_0`$ modulo $`\mathsf{p}_1\mathsf{p}_2\mathsf{p}_3`$ for $`\mathsf{ct}_j`$. In $`\mathsf{Cm}`$ each $`\mathsf{ym}_\iota`$ fills the entries $`2\iota - 2`$ and $`2\iota - 1`$, with its values 0 to 127 and then 128 to 255, and $`\mathsf{lift}`$ reads it as these two elements of $`\mathcal{O}_0`$. Then $`\mathsf{gm}_{\mathsf{c}}`$ is entry $`6 + \mathsf{c}`$.
5. The slots of $`\mathsf{ph}_j^{(i)}`$ are the party's shares of $`\mathsf{n}`$ random values. On the reply, $`\mathsf{ct}_j`$ is $`\mathsf{p}_0`$ times the sum.

### 4.2 JointKey

On honest sums $`\mathsf{Kb}\cdot\mathsf{sk} + \mathsf{Ka}\cdot\mathsf{uk} = \Upsilon\mathsf{sk}^2 + \mathsf{e}_1\mathsf{sk} + \mathsf{e}_0\mathsf{uk}`$. Each party adds its part, removes the products of its own secrets, and masks the rest.

**JointKey**
1. Put $`\mathsf{os} = \mathsf{sk}^{(i)}\mathsf{sk}^{(i)}`$ and $`\mathsf{on} = \mathsf{e}_1^{(i)}\mathsf{sk}^{(i)} + \mathsf{e}_0^{(i)}\mathsf{uk}^{(i)}`$ in $`\mathcal{O}`$.
2. Put $`\mathsf{lk}^{(i)} = \mathsf{kd} - \mathsf{os}`$ and $`\mathsf{fk}^{(i)} = \mathsf{kd}' - \mathsf{on}`$.
3. Put $`\mathsf{Ko}^{(i)} = \mathsf{Kb}\cdot\mathsf{sk}^{(i)} + \mathsf{Ka}\cdot\mathsf{uk}^{(i)} + \Upsilon\mathsf{lk}^{(i)} + \mathsf{fk}^{(i)} \bmod \mathsf{Q}_2`$, in $`[0, \mathsf{Q}_2)`$.
4. Add the pad $`\mathsf{zs}_i(\texttt{prep}, 2, \mathsf{dg})`$ modulo $`\mathsf{Q}_2`$, read as $`\mathsf{n}`$ values modulo $`\mathsf{p}_0`$, then $`\mathsf{p}_1`$, then $`\mathsf{p}_2`$, reduce to $`[0, \mathsf{Q}_2)`$, and send $`\lfloor\cdot/2^{41}\rceil`$ in 77 bits, summed over the integers. On the reply, $`\mathsf{Ko}`$ is $`2^{41}`$ times the sum, modulo $`\mathsf{Q}_2`$.

### 4.3 Multiply

For a pair $`\pi = (j, j')`$ define, modulo $`\mathsf{Q}_1`$,

```math
\mathsf{dp}_\pi = \mathsf{ct}_j\mathsf{ct}_{j'} + \mathsf{A}_j\mathsf{A}_{j'}\,\mathsf{ms}, \qquad
\mathsf{ds}_\pi(\mathsf{x}, \mathsf{y}) = -(\mathsf{ct}_j\mathsf{A}_{j'} + \mathsf{ct}_{j'}\mathsf{A}_j)\,\mathsf{x} - \mathsf{A}_j\mathsf{A}_{j'}\,\mathsf{y} .
```

Then $`\mathsf{dp}_\pi + \mathsf{ds}_\pi(\mathsf{sk}, \mathsf{ms} - \mathsf{sk}^2) = \mathsf{ph}_j\mathsf{ph}_{j'}`$. A slot of a pair is *opened* or *hidden*, as the layout says. Three lists are projected: $`\mathsf{pl}_1`$ holds all phases, $`\mathsf{pl}_2 = (\mathsf{sk}, \mathsf{uk}, \mathsf{e}_0, \mathsf{e}_1)`$, and $`\mathsf{pl}_3`$ has a slice $`(\mathsf{rk}, \mathsf{e}_2)`$ for each party of $`S`$, by rank, and then $`\mathsf{e}_3`$. A party's own $`\mathsf{pl}_3^{(i)}`$ is zero in the slices of others.

**Multiply**
1. Centre $`\mathsf{Ko}`$ modulo $`\mathsf{Q}_2`$ and put $`\mathsf{ms} = \lfloor\mathsf{Ko}/\Upsilon\rceil`$. **E1**: $`\mathsf{ms}`$ and $`\mathsf{Ko} - \Upsilon\mathsf{ms}`$ lie within $`\lvert S\rvert\mathsf{b}_{\mathrm{key}}`$.
2. Read $`\Pi_1, \Pi_2, \Pi_3`$ from toss 1 and put $`\mathsf{pr}_\iota^{(i)} = \mathsf{ym}_\iota^{(i)} + \Pi_\iota\mathsf{pl}_\iota^{(i)}`$. **E2** on own values: $`\lVert\mathsf{pr}_\iota^{(i)}\rVert^2 \le \mathsf{pb}_\iota`$.
3. For each pair put $`\mathsf{ow}_\pi = \mathsf{ph}_j^{(i)}\mathsf{ph}_{j'}^{(i)}`$ in $`\mathcal{O}`$, and $`\mathsf{hm}_\pi = \mathsf{Unslot}(\mathsf{hw}_\pi)`$ after setting $`\mathsf{hw}_\pi`$ to zero at the opened slots.
4. Put $`\mathsf{pf}_\pi = \mathsf{ds}_\pi(\mathsf{sk}^{(i)}, \mathsf{lk}^{(i)}) - \mathsf{ow}_\pi + \mathsf{near}(\mathsf{pm}_\pi, \mathsf{ow}_\pi + \mathsf{hm}_\pi)`$, plus $`\mathsf{dp}_\pi`$ at rank 0.
5. Send $`\lfloor 2^{\mathsf{bt}}[\mathsf{pf}_\pi P^{-1}]_{\mathsf{Q}_1}/\mathsf{Q}_1\rceil \bmod 2^{\mathsf{bt}}`$ for all pairs, summed modulo $`2^{\mathsf{bt}}`$. Send $`\mathsf{pr}_1, \mathsf{pr}_2, \mathsf{pr}_3`$ as signed integers of 67, 22 and 23 bits.

**Decode** (coordinator). For the sum $`\mathsf{sm}_\pi`$ take the slots of $`-\mathsf{Q}_1\lfloor P\cdot\mathsf{sm}_\pi/2^{\mathsf{bt}}\rceil`$. Return the opened slots to all as one vector, by pair and slot. Return the hidden slots of pair number $`\pi`$ only to the party of rank $`\pi \bmod \lvert S\rvert`$, as one vector for each party in the same order. The sums themselves are not returned. Hidden slots do not enter the digest.

**On the reply**
1. **E2** on sums: $`\lVert\mathsf{pr}_\iota\rVert^2 \le \lvert S\rvert^2\mathsf{pb}_\iota`$.
2. The share of a slot of pair $`\pi`$ is minus that slot of $`\mathsf{hm}_\pi`$, plus the returned value if the slot is hidden and came to this party.

*Why Decode works.* On honest values the $`\mathsf{pf}_\pi`$ sum to an integer vector $`\mathsf{sp}`$ far below $`\mathsf{Q}_1`$, which equals $`\mathsf{ph}_j\mathsf{ph}_{j'} + \sum_i\mathsf{hm}_\pi^{(i)}`$ modulo $`P`$. Modulo $`\mathsf{Q}_1`$, $`\mathsf{sp}\cdot P^{-1} = (\mathsf{sp} + \mathsf{Q}_1\mathsf{y})/P`$ for $`\mathsf{y} = -\mathsf{sp}\cdot\mathsf{Q}_1^{-1} \bmod P`$. So the top $`\mathsf{bt}`$ bits give $`\mathsf{y}`$, and $`-\mathsf{Q}_1\mathsf{y} \equiv \mathsf{sp} \pmod P`$.

### 4.4 Multiply by carries (optional)

A design may take this form of round 3 in place of steps 3 to 5 of Multiply, Decode and step 2 on the reply. All other rounds, checks and constants stay. The first part of the task names the form: unaided Moulin writes `moulin-c` for `moulin-u` in key generation, batches and resharings, and keeps `moulin-u` in labels and in the public part of a share. A party and the coordinator take the form from their caller and refuse a task that begins otherwise (C1). The session identifier hashes this part, so each run takes the form that its task names, and one key may serve both forms.

[A lemma](../proofs/engine-carries.md) keeps the engine's theorem under this form, and its Table 1 lists the inputs. [A further file](../proofs/engine-carries-forms.md) proves that each run takes the form its task names and that one key may serve both forms, and carries over the proofs for adaptive corruption, quantum queries, cloned or reset parties, the strong form and late and second committees. For four rounds, [the file on key sets](../proofs/moulin-key-sets.md#4-proof-of-theorem-2) takes the results that its Theorem 2 lists to each key set, in both forms. For the form in three rounds, the proofs under quantum queries and under cloned or reset parties are [sketches](../proofs/moulin-unaided-three-rounds.md#6-other-adversaries). Another design takes carries only where its task names them, by a first part, a byte or a row of its own, and with the source of the form and the rows that the further file, the lemma's Table 1 or the design's own proof gives for it.

Put $`T = \lvert S\rvert`$, and $`\mathsf{of} = \lfloor\mathsf{Q}_1/2T\rfloor`$ at rank 0 and 0 elsewhere.

*Digits.* A list of numbers below $`T`$ travels eleven to a word of $`\lceil 11\log_2T\rceil`$ bits, as one vector of words. Digit $`k`$ of a word has the weight $`T^k`$, and the unused digits of the last word are zero. So a full word lies below $`T^{11}`$, and a last word with $`r`$ digits below $`T^r`$.

**Multiply**, after steps 1 and 2.

3. For each pair put $`\mathsf{ow}_\pi = \mathsf{ph}_j^{(i)}\mathsf{ph}_{j'}^{(i)}`$ in $`\mathcal{O}`$, and draw $`\mathsf{pm}_\pi`$ as in Table 3, also for a pair whose slots all open. No $`\mathsf{hw}_\pi`$ is drawn.
4. Put $`\mathsf{pf}_\pi = \mathsf{ds}_\pi(\mathsf{sk}^{(i)}, \mathsf{lk}^{(i)}) - \mathsf{ow}_\pi + \mathsf{pm}_\pi`$, plus $`\mathsf{dp}_\pi`$ at rank 0. Put $`\mathsf{Y}_\pi = (\mathsf{pf}_\pi + \mathsf{of}) \bmod \mathsf{Q}_1`$ in $`[0, \mathsf{Q}_1)`$, coefficient by coefficient, and $`\mathsf{cy}_\pi = \lfloor T\mathsf{Y}_\pi/\mathsf{Q}_1\rfloor`$, both exactly. Keep the slots $`\mathsf{ps}_\pi`$ of $`\mathsf{Y}_\pi - \mathsf{of} - \mathsf{pm}_\pi + \mathsf{ow}_\pi`$ modulo $`P`$.
5. Send one field: the digits $`\mathsf{cy}_\pi`$ of all pairs as one list, by pair and coefficient, and then $`\mathsf{ps}_\pi`$ at the opened slots, by pair and slot, plus the pad $`\mathsf{zs}_i(\texttt{prep}, 3, \mathsf{dg})`$ modulo $`P`$. Send the projections as before. Set the kept shares of opened slots to zero, and erase $`\mathsf{pm}`$, $`\mathsf{Y}`$ and the round's key $`\mathsf{dk}`$.

**Decode** (coordinator). Refuse a message of another length, with a word out of range or with a value of $`P`$ or more. Add the digits over the integers to $`\mathsf{C}_\pi`$ and put $`\kappa_\pi = \lceil\mathsf{C}_\pi/T\rceil`$. An opened slot has the sum of its values less that slot of $`\mathsf{Q}_1\kappa_\pi`$, and returns to all as before. The party of rank $`r`$ gets, as one list of digits in its private part, the $`\kappa_\pi`$ of the pairs with a hidden slot and $`\pi \equiv r \pmod T`$, by rising $`\pi`$. This list may be empty, and it does not enter the digest.

**On the reply.** C3 also tests the words of this list. After E2 on sums, the share of a hidden slot is $`\mathsf{ps}_\pi`$, less that slot of $`\mathsf{Q}_1\kappa_\pi`$ at the party that got $`\kappa_\pi`$.

No other field of round 3 takes a pad under prep. A false digit or carry moves a hidden share as a false product share did: the final check refuses each opened value that it makes false, and one-time MACs guard later sums.

## 5. Programs

### 5.1 Formulas and openings

A *variable* is a slot of a ciphertext or of a pair. Each value of a program is a *formula*: a constant plus variables times public factors, which may depend on values opened in earlier rounds. A party's share is the formula on its shares of the variables, and rank 0 adds the constant. To *open* values, parties send their shares, padded by $`\mathsf{zs}_i(\texttt{prep}, \iota, \mathsf{dg})`$ modulo $`P`$ in round $`\iota`$, one stream over the round's fields of openings in order, and the coordinator returns the sums modulo $`P`$. Each round from 4 to $`\mathsf{last}`$ carries one field of openings, and it is sent also if it is empty. Round 4 of key generation and resharing has a second one ahead of it, for the six sums of C9. The coordinator follows the program on shares of zero. In the form of section 4.4 round 3 carries a padded field too.

### 5.2 Gadgets

A *source* is the random value behind a sign or a trit. A *square mask* $`\mathsf{r}`$ has its square in a hidden slot. A *twin* $`(\mathsf{l}, \mathsf{r})`$ is one slot of two paired ciphertexts, with the product $`\mathsf{l}\mathsf{r}`$ in a hidden slot. Each gadget takes one round unless it says otherwise.

| Gadget | Uses | Opens | Result |
|-|-|-|-|
| Sign | source $`a`$ | $`a^2`$, in round 3 | $`a/\sqrt{a^2}`$, with the root below $`P/2`$; a bit is $`(1 + \text{sign})/2`$ |
| Tie($`\mathsf{x}`$) | mask $`\mathsf{m}`$ | $`\mathsf{t} = \mathsf{x} - \mathsf{m}`$ | $`\mathsf{m}`$ carries $`\mathsf{x}`$ |
| Square($`\mathsf{x}`$) | square mask $`\mathsf{r}`$ | $`\mathsf{t} = \mathsf{x} - \mathsf{r}`$ | $`\mathsf{t}^2 + 2\mathsf{t}\mathsf{r} + \mathsf{r}^2`$ |
| And($`\mathsf{x}, \mathsf{x}'`$), for bits | one Square | as Square($`\mathsf{x} + \mathsf{x}'`$) | $`((\mathsf{x} + \mathsf{x}')^2 - \mathsf{x} - \mathsf{x}')/2`$ |
| Product($`\mathsf{x}, \mathsf{x}'`$) | twin $`(\mathsf{l}, \mathsf{r})`$ | $`\mathsf{t} = \mathsf{x} - \mathsf{l}`$, $`\mathsf{t}' = \mathsf{x}' - \mathsf{r}`$, interleaved | $`\mathsf{t}\mathsf{t}' + \mathsf{t}\mathsf{r} + \mathsf{t}'\mathsf{l} + \mathsf{l}\mathsf{r}`$ |
| BySign($`\mathsf{x}`$) | twin $`(a, \mathsf{r})`$ with $`a`$ a sign's source | $`\mathsf{t} = \mathsf{x} - \mathsf{r}`$ | $`(\mathsf{t}a + a\mathsf{r})/\sqrt{a^2}`$ |
| Trit, two rounds | twin $`(\mathsf{l}, a)`$ with $`a^2`$ in a hidden slot | $`\mathsf{t} = a^2 - \mathsf{l}`$, then $`y = \mathsf{t}a + \mathsf{l}a`$ | the trit of the signing layer, from $`a`$, $`a^2`$ and $`y = a^3`$ |

**C7** applies to each opened square, each $`y`$ and each opened bit, before any later message.

*Rows.* A pair multiplies a mask by the key in the same slot, so a long row has several keys. Its *first key* is $`\Delta`$. For each *later key* $`\Delta'`$ round 4 opens $`\Delta - \Delta'`$, coordinate by coordinate, and $`\Delta\mathsf{m} = \Delta'\mathsf{m} + (\Delta - \Delta')\mathsf{m}`$. If $`\mathsf{m}`$ carries $`\mathsf{x} = \mathsf{m} + \mathsf{t}`$, then $`\Delta\mathsf{x} = \Delta\mathsf{m} + \mathsf{t}\Delta`$. A product in $`\mathbb{F}`$ sums nine such terms by $`Y^3 = 7`$.

*Copies.* The product $`u_{\mathsf{m}}`$ multiplies entry $`k`$ of $`\mathsf{NTT}_P(x_b)`$, which mask $`256b + k`$ of the test row carries, by entry $`255 - k`$ of $`\mathsf{NTT}_P(s_b(\mathsf{m}))`$, which a *copy* carries. The formula is that of Product on the two ties, so nothing more opens. For $`\Gamma'`$, twin $`128b + k`$ multiplies entries $`k \lt 128`$ (left) and $`255 - k`$ (right) of $`\mathsf{NTT}_P(s_b)`$.

A formula reads the mask of a tie only as the column Result, the $`y`$ of Trit, *Rows* and *Copies* say, and in key generation Deal reads $`\mathsf{R}`$, in its private outputs and in the sums of C9 (L5). Elsewhere a tied value keeps its own formula. So $`\hat{\mathbf{s}}`$ in entry 27 and $`\Gamma'_0`$ in entry 24 are the formulas that entry 15 ties.

**Less**(bits $`\mathsf{x}_0, \dots, \mathsf{x}_{2\mathsf{g}-1}`$, their products $`\mathsf{x}_{2k+1}\mathsf{x}_{2k}`$ by And, a public $`\mathsf{k} \lt 4^{\mathsf{g}}`$) returns $`[\mathsf{x} \lt \mathsf{k}]`$.
1. From the top, each base-4 digit of $`\mathsf{x}`$ against that of $`\mathsf{k}`$ gives a segment $`(\mathsf{lt}, \mathsf{eq})`$, affine in the two bits and their product.
2. In each round merge segments $`2k`$ and $`2k+1`$ into $`(\mathsf{lt} + \mathsf{eq}\cdot\mathsf{lt}', \mathsf{eq}\cdot\mathsf{eq}')`$ by And, in that order. An unpaired last segment passes. Skip $`\mathsf{eq}\cdot\mathsf{eq}'`$ if segment $`2k+1`$ is the last. Make each And also if a factor is public.
3. Five rounds leave one segment, after 39 squares for $`\mathsf{g} = 22`$ and 41 for $`\mathsf{g} = 23`$.

**OneHot**($`r_{37}, \dots, r_{43}`$). Name a set of these bits by the number with $`2^k`$ for $`r_{37+k}`$. The products for Less give the monomials 6, 24 and 96. One round forms $`\mathsf{x} \cup \mathsf{y}`$ by And for nonempty $`\mathsf{x} \subseteq 96`$, $`\mathsf{y} \subseteq 24`$, then for $`\mathsf{x} \subseteq 6`$, $`\mathsf{y} = 1`$. A second round does so for $`\mathsf{x} \subseteq 120`$, $`\mathsf{y} \subseteq 7`$. In both rounds $`\mathsf{x}`$ and then $`\mathsf{y}`$ rise. Then $`\mathsf{cell}_j = \sum_{\mathsf{x} \supseteq j}(-1)^{\lvert\mathsf{x} \setminus j\rvert}\mathsf{mono}_{\mathsf{x}}`$, with $`\mathsf{mono}_0 = 1`$.

### 5.3 Layouts

A layout must have five properties. The proof uses these and no other fact on places. The layouts below have them.<sup>[proof](../proofs/moulin-unaided-layouts.md#1-the-claim)</sup>

- **L1, caps.** At most 176 ciphertexts and 192 pairs, and no pair twice in either order. Let $`\mathsf{B}`$ have 1 at $`(j, j')`$ and $`(j', j)`$ for a pair with $`j \ne j'`$, and 2 at $`(j, j)`$ for a square. Each row of $`\mathsf{B}^2`$ sums to at most 24.
- **L2, distinct slots.** Sources, keys, masks of rows, square masks, factors of twins, copies and plain values lie in distinct slots. A source of BySign or Trit is also a factor of its twin, and in a resharing $`\mathsf{R}`$ is $`\mathsf{M}`$.
- **L3, opened slots.** A slot of a pair is opened exactly if it squares the source of a sign. No other formula reads it.
- **L4, products.** Each product that a formula reads is the slot of a pair whose ciphertexts hold its two factors in that slot.
- **L5, own masks.** Each tie of Table 6 has a mask of its own, which is never a source, a first key, a bare mask, $`\mathsf{m}`$, $`\mathsf{m}''`$ or $`\mathsf{bl}`$. The tie reads its mask once, with factor 1 or $`-1`$ and in no product, and no other value opened in the same or an earlier round reads that mask, except that C9's sums read $`\mathsf{R}`$ before $`\mathsf{K} - \mathsf{R}`$ opens. Before its sum $`\tilde{x}`$, a candidate that a TestBit uses is read only by the squares of its sources, the ties of its comparison with $`P`$ and its bit $`[r \lt P]`$ (entries 1, 14, 21 and 23), and no other value up to entry 24 reads the masks of these ties. Each source has one role.

**Stacks.** *Place* $`\mathsf{v}`$ is slot $`\mathsf{v} \bmod \mathsf{n}`$ of stack $`\lfloor\mathsf{v}/\mathsf{n}\rfloor`$. A row takes all three key slots of each of its places. Key generation and resharing take one stack. A batch takes the least number of overflow stacks, possibly none, that holds the cover rows for which its other stacks have no place. The masks of a row are numbered in the order in which the protocol lists them. A slot is *empty* if no key, mask, copy in use, factor of a twin or plain value lies there. A stack has three ciphertexts of keys and $`\mathsf{wd}`$ of masks, with $`\mathsf{wd} = 3`$ in a batch, 2 in key generation and resharing, and 1 in an overflow stack. A row with $`\mathsf{k}`$ masks takes $`\lceil\mathsf{k}/\mathsf{wd}\rceil`$ places. Its mask number $`\iota`$ lies at its place $`\lfloor\iota/\mathsf{wd}\rfloor`$, in mask ciphertext $`\iota \bmod \mathsf{wd}`$. Its first place holds the first key.

**Layout**(rows, twins, number of plain values, runs of free slots, number of copy ciphertexts)
1. Number the ciphertexts: the stacks in order, keys before masks, then the copies, then the twin ciphertexts of step 3, then those of step 5.
2. A *spare position* is a place of any stack, overflow stacks included, that no row took, with an index $`l`$ below that stack's $`\mathsf{wd}`$. Sort by place and then $`l`$. Twins of BySign take no spare position. The other twins take them in order while they last: left in key ciphertext $`l`$, right in mask ciphertext $`l`$.
3. The remaining twins, those of BySign last, counted from 0, take slot $`\mathsf{v} \bmod \mathsf{n}`$ of the twin ciphertexts $`2\lfloor\mathsf{v}/\mathsf{n}\rfloor`$ (left) and $`2\lfloor\mathsf{v}/\mathsf{n}\rfloor + 1`$ (right).
4. Slot $`\iota`$ of copy $`g`$ serves each mask number below 2,816 of a test row that lies at slot $`\iota`$ of mask ciphertext $`g`$. Plain values take the first empty slots, by ciphertext and slot.
5. In rising order, a ciphertext is *squared* if it holds a source of BySign or Trit, or if it has at least 5,461 empty slots and the squared ones so far have fewer empty slots than the runs need. Add as many new squared ciphertexts as the runs still need. The empty slots of squared ciphertexts, in order, are the *free slots*, and the runs fill them in order.
6. List the pairs: for each stack, mask $`g`$ and key $`l`$, the pair (key $`l`$, mask $`g`$) with $`l`$ running fastest; for each stack with $`\mathsf{wd} = 3`$, the pairs (mask $`g`$, copy $`g`$); the twin pairs of step 3; the squares.

Square masks are taken from their run in the order in which their ties open.

*Key generation.* Rows lie from place 0 on: seven conversion rows (1,283 masks), four rows for $`\mathsf{sd}`$ (3), the row of test bits (2), 512 rows for $`\tilde{\mathbf{t}}`$ (8 masks: entry $`k`$ of $`\mathsf{NTT}_P`$ of the five polynomials of $`\mathbf{s}_1`$, then of polynomials 0 to 2 of $`\mathbf{s}_2 + q\pmb{\kappa}`$ in row $`2k`$ and of 3 to 5 in row $`2k+1`$) and the product row (2,946). There are 1,408 twins for $`\Gamma'`$ and then 5,632 for Trit, where coefficient $`k`$ of $`\mathbf{s}`$ is trit $`k`$ plus 3 times trit $`2816 + k`$. The plain values are $`\mathsf{R}`$ (5,895) and $`\mathsf{bl}`$ (6). The runs hold 30,984 sources of signs (bit $`j`$ of $`\kappa_i`$ at $`20i + j`$, then bit $`j`$ of candidate $`i`$ at $`30720 + 44i + j`$) and 649 square masks.

*Resharing.* Rows lie from place 0 on: the conversion rows, the rows for $`\mathsf{sd}`$, 982 key rows (9 masks: $`\mathsf{m}_j`$, then the ties of $`\mathsf{m}'`$ and of $`\mathsf{m}'\mathsf{m}_j - \mathsf{m}''_j`$) and the product row, whose first key is $`\mathsf{m}'`$. The plain values are $`\mathsf{bl}`$ (6) and $`\mathsf{m}''`$ (2,946).

*Batch.* Key rows, with masks as in a resharing, take places 0 to 2,945. Attempt $`i`$ starts at place $`\mathsf{n}\lfloor(i+3)/12\rfloor + 1363((i+3) \bmod 12)`$, with 1,067 places for the test row, 40 for the cell row and 256 for the digit rows. These need $`\lfloor(n_a + 2)/12\rfloor + 1`$ stacks. The product row takes the first 982 places that no row took, and the 429 cover rows of one mask each take the next ones, attempt by attempt, and then places in overflow stacks. There are three copies. Twins serve step 2 of Block (11,264 per block, left $`\frac12\langle\mathsf{wt}', \mathsf{sg}\rangle`$ and right $`\mathsf{nb}`$) and then step 4 by BySign, where twin $`11264b + j`$ of each kind serves coordinate $`j`$ of block $`b`$. The plain values are $`\mathsf{m}''`$. Each block has a run of $`21 \cdot 11264`$ sources (14 groups of signs, then 7 of bits, each group by coordinate). Then the attempts follow in order, each with a run of 764 sources (twelve numbers of 46 bits, four of 31 bits, two candidates of 44 bits, low bit first) and then a run of 1,165 square masks.

**Table 5. The ten layouts**<sup>[computed](../code/calc/moulin/engine_layouts.py)</sup>

| | key | reshare | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 |
|-|-|-|-|-|-|-|-|-|-|-|
| ciphertexts | 6 | 5 | 24 | 44 | 66 | 86 | 106 | 126 | 146 | 167 |
| pairs | 10 | 6 | 30 | 51 | 75 | 95 | 115 | 140 | 159 | 176 |
| largest row sum of $`\mathsf{B}^2`$ | 18 | 6 | 12 | 12 | 12 | 23 | 12 | 24 | 24 | 12 |

The [script](../code/calc/moulin/engine_layouts.py) follows the rule above and prints this table; each of its planted changes to the rule makes a line fail. The lopsided key's layout has 6 ciphertexts, 11 pairs and a largest row sum of 20, at both of its parameter sets.<sup>[computed](../code/calc/moulin/engine_layout_rules.py)</sup>

### 5.4 What the three programs open

Table 6 lists all openings before the final check, for key generation (G), a batch (B) and a resharing (R). Inside a round the order is that of the table. An entry runs over blocks or attempts in rising order, and an entry with "then" gives its first kind for all attempts before its second. "Entries" are those of $`\mathsf{NTT}_P`$. In entry 14 the numbers follow one another ($`U_0`$ to $`U_{11}`$, then the candidates), and the pairs go from the lowest bits up. Entry 22 takes an attempt's first candidate and then its second. In entries 21 and 26 the comparisons of a round follow one another, each with all its Ands, and each takes its segments from the top; a batch's attempt compares its twelve numbers $`U_i`$ (the last twice) and then its two candidates, and TestBit takes its first candidate, against $`\tilde{x} + 1`$ and then $`\tilde{x} - \mathsf{cap}`$, and then its second, reusing the products of entry 14.

**Table 6. Openings.** $`n_a'`$ attempts are not void.

| | Round | Value | Mask | Count |
|-|-|-|-|-|
| 1 | G, B 3 | square of a sign's source, by pair and slot | none | 30,984; $`62{,}716 n_a`$ |
| 2 | G, R 4 | $`\mathsf{bl}_\iota + \langle\mathsf{cv}_\iota, \mathsf{R}\rangle`$, own field | none | 6 |
| 3 | G, B, R 4 | first key, by the later key's stack, place and coordinate | later key | 22,497; $`8{,}835 + 3{,}315 n_a`$; 29,673 |
| 4 | G 4 | $`a^2`$ of Trit | left factor | 5,632 |
| 5 | G 5 | $`y`$ of Trit | none | 5,632 |
| 6 | G 6, R 4 | $`\mathbf{s}_1`$, or $`\mathbf{s}_1(\mathsf{m})`$, seven times | conversion rows | 8,960 |
| 7 | G 6 | entries of $`\mathsf{NTT}_P`$ of $`\mathbf{s}_1`$ and $`\mathbf{s}_2 + q\pmb{\kappa}`$, row by row | rows for $`\tilde{\mathbf{t}}`$ | 4,096 |
| 8 | G 6 | factors of $`\Gamma'`$ | twins | 2,816 |
| 9 | B, R 4 | $`\mathsf{m}'`$, once for each key row | key rows | 2,946 |
| 10 | B, R 4 | $`\mathsf{m}`$ | product row | 2,946 |
| 11 | B 4 | entries of $`\mathbf{s}(\mathsf{m})`$, by copy and slot | copies | $`2{,}816\min(n_a, 12)`$ |
| 12 | B 4 | factors in step 2 of Block | twins | $`5{,}632 n_a`$ |
| 13 | B 4 | $`\Gamma'(\mathsf{m})`$, then $`\mathsf{Ext}_j(\phi)`$ | test row, then cover rows | $`128 n_a`$, then $`426 n_a`$ |
| 14 | G, B 4 | sums of adjacent bits | square masks | 132; $`320 n_a`$ |
| 15 | G 7 | $`\hat{\mathbf{s}}`$ | product row | 2,946 |
| 16 | G 7 | $`\Gamma'_1, \dots, \Gamma'_{127}`$ | square masks | 127 |
| 17 | B, R 5 | $`\mathsf{m}'\mathsf{m}_j - \mathsf{m}''_j`$ | key rows | 2,946 |
| 18 | B 5 | $`\mathbf{x}'`$ of Block | right factors | $`2{,}816 n_a`$ |
| 19 | B 6 | $`\mathsf{NTT}_P(\mathbf{x})`$ | test row | $`2{,}816 n_a`$ |
| 20 | B 7 | $`\mathsf{NTT}_P(u_{\mathsf{m}})`$ | test row | $`256 n_a`$ |
| 21 | G, B 5 to 9 | sums in Less, against $`\mathsf{th}_0, \dots, \mathsf{th}_{12}`$ and $`P`$ | square masks | 234; $`611 n_a`$ |
| 22 | B 5, 6 | sums in OneHot, for both candidates | square masks | $`234 n_a`$ |
| 23 | G, B 10 | bit $`[r \lt P]`$ | none | 6; $`2 n_a`$ |
| 24 | G 11 | $`\tilde{x}`$ of TestBit | none | 2 |
| 25 | B 11 | $`E + r`$, then the cell bits | test row, then cell row | $`n_a'`$, then $`120 n_a'`$ |
| 26 | G 12 to 16 | sums in Less, for TestBit | square masks | 156 |
| 27 | G 17 | $`\mathsf{K}`$ | $`\mathsf{R}`$ | 5,895 |
| 28 | G 17 | the two test bits | their row | 2 |

With the lopsided key, entries 4 and 5 fall away, 12,544 more signs come first in the run of sources (five groups of 1,280 for the weights 1, 2, 4, 8, 15 of $`\mathbf{s}_1`$, then four of 1,536 for 1, 1, 2, 2 of $`\mathbf{s}_2`$, each group by coefficient), entries 6 to 8 open in round 4 and entries 15 and 16 in round 5. Entry 15 ties $`\Gamma`$, and entries 16 and 24 read $`\Gamma/g_1^2`$.

## 6. The final check

The check is one three-move proof on summed values. It shows one opening of round 1's fields that is short, that matches the projections, and on which every opened value is true. The projections rest on a tail bound with no normal approximation. For every modulus of $`4\mathsf{bd}`$ or more, every vector of centred length $`\mathsf{bd}`$ or more and every mask, both fixed before the matrix, the masked projection has centred length at most $`5\mathsf{bd}`$ with chance under $`2^{-136.6}`$.<sup>[proof](../proofs/moulin-unaided-engine.md#3-tools), [Lean](../lean/Common/Projection/Main.lean#L8 "Common.Projection.uses")</sup>

### 6.1 Tosses

Streams are $`G(\texttt{toss}, \mathsf{sid}, \iota, \text{total}, k, k')`$ with 16-bit numbers $`k, k'`$.

- **Toss 1.** Row $`k' \lt 256`$ of $`\Pi_k`$, $`k = 1, 2, 3`$, reads stream $`(k, k')`$ as bits, low bit first. Entry $`\iota`$ is $`\mathsf{bit}_{2\iota}(1 - 2\mathsf{bit}_{2\iota+1})`$, so it is 0 with chance $`\frac12`$ and $`\pm1`$ with chance $`\frac14`$ each.
- **Toss 2.** For $`\mathsf{c} \lt 12`$, the vector $`\mathsf{bw}_{\mathsf{c}}`$ of 256 weights is uniform modulo $`\mathsf{Q}_\iota`$, for $`\iota = 1 + \lfloor\mathsf{c}/4\rfloor`$, from the streams $`(\mathsf{c}, j)`$ for the subscript $`j`$ of each prime of $`\mathsf{Q}_\iota`$, joined by the Chinese remainder theorem. For lane $`l \lt 3`$, stream $`(12 + l, 0)`$ gives one uniform weight modulo $`P`$ for each value opened from round 3 on, in the order of opening. Listed values of receivers get none.
- **Toss 3.** The challenge $`\mathsf{ch} \in \mathcal{O}_0`$ has 32 coefficients $`\pm1`$ and 96 zeros. Start from zero. From stream $`(0, 0)`$ read 4 bytes of sign bits, as a little-endian integer. For $`\iota = 96, \dots, 127`$ read bytes until $`k = \text{byte} \bmod 128`$ is at most $`\iota`$, then set $`\mathsf{ch}_\iota \leftarrow \mathsf{ch}_k`$ and $`\mathsf{ch}_k \leftarrow (-1)^{\text{sign bit } \iota - 96}`$.

### 6.2 Claims and relations

There are 36 *claims*, each an $`\mathcal{O}_0`$-linear map $`\mathsf{mp}_{\mathsf{c}}`$ into $`\mathcal{O}_0`$ whose constant term matters.

*Linking claims* ($`\mathsf{c} \lt 12`$, modulo $`\mathsf{Q}_\iota`$) tie the projections to the uploads: $`\mathsf{mp}_{\mathsf{c}} = \mathsf{lift}(\mathsf{bw}_{\mathsf{c}}, \mathsf{ym}_\iota) + \mathsf{lift}(\mathsf{bw}_{\mathsf{c}}\Pi_\iota, \mathsf{pl}_\iota)`$. Here $`\mathsf{gm}_{\mathsf{c}}`$ and the entries of $`\mathsf{Cm}`$ are reduced modulo $`\mathsf{Q}_\iota`$, and $`\mathsf{cl}_{\mathsf{c}}`$ travels modulo $`\mathsf{Q}_\iota`$.

*Opening claims* ($`\mathsf{c} = 12 + 8l + k`$, modulo $`\mathsf{Q}_1`$) weigh the opened values. Lane $`l`$'s weighted sum of their formulas, less the constants, puts a weight on each variable. Apply $`\mathsf{Unslot}`$ to the weights of ciphertext $`j`$ and of pair $`\pi`$ to get $`\mathsf{lnw}_{j,l}`$ and $`\mathsf{lnw}_{\pi,l}`$. Let $`\mathsf{tot}_l`$ be the weighted sum of the opened values less their constants, modulo $`P`$. Write $`\mathsf{lnw}_{\pi,l} = \sum_{k \lt 8} 45^k\mathsf{di}_{\pi,l,k}`$ with coefficients in $`[-22, 22]`$, low digit first, by centred remainders. For lists $`\mathsf{x}_\pi, \mathsf{y}_j \in \mathcal{O}`$ put

```math
\mathsf{Lane}_{l,k}(\mathsf{x}, \mathsf{y}) = \Bigl(\sum_\pi \mathsf{di}_{\pi,l,k}\,\mathsf{x}_\pi + [k = 0]\sum_j \mathsf{lnw}_{j,l}\,\mathsf{y}_j\Bigr)^{[0]} .
```

The claim's map is $`\mathsf{mp}_{\mathsf{c}} = \mathsf{Lane}_{l,k}(\mathsf{ds}_\pi(\mathsf{sk}, \mathsf{lk}), -\mathsf{A}_j\mathsf{sk})`$.

*Sides.* Write $`\mathsf{ym}`$, $`\mathsf{gm}`$, each phase and each of $`\mathsf{e}_0, \dots, \mathsf{e}_3`$ as its field of round 1's reply less the field's map. This splits $`\mathsf{mp}_{\mathsf{c}} + \mathsf{gm}_{\mathsf{c}}`$ into a public side $`\mathsf{pub}_{\mathsf{c}}`$ on the fields and a secret side $`\mathsf{sec}_{\mathsf{c}}`$, which is linear over $`\mathcal{O}_0`$ in $`(\mathsf{rk}, \mathsf{sk}, \mathsf{uk}, \mathsf{ck}, \mathsf{cn}, \mathsf{lk})`$. For an opening claim, $`\mathsf{pub}_{\mathsf{c}}`$ is entry $`6 + \mathsf{c}`$ of $`\mathsf{Cm}`$.

**Table 7. Relations.** A relation is a field of a reply with its map. E5 bounds its error and each response that no earlier relation reads.

| Relation | Map on responses | Response under the gap | Modulus | Bound |
|-|-|-|-|-|
| $`\mathsf{Ua}_i`$, each $`i \in S`$ | $`\mathsf{U}\mathsf{rk}_i`$ | none | $`\mathsf{Q}_3`$ | $`\mathsf{b}_z`$ |
| $`\mathsf{Ub}`$ | $`\sum_i\mathsf{V}_i\mathsf{rk}_i + \Theta\cdot\mathsf{pack}(\mathsf{sk}, \mathsf{uk})`$ | $`\mathsf{sk}, \mathsf{uk}`$ | $`\mathsf{Q}_3`$ | $`\lvert S\rvert\mathsf{b}_z`$ |
| $`\mathsf{Ca}`$ | $`\mathsf{ca}\cdot\mathsf{ck}`$ | none | $`\mathsf{Q}_3`$ | $`\lvert S\rvert\mathsf{b}_z`$ |
| $`\mathsf{Cb}`$ | $`\mathsf{low}(\mathsf{cb}\cdot\mathsf{ck}) + \Theta\mathsf{cn}`$ | $`\mathsf{cn}`$ | $`\mathsf{Q}_3`$ | $`\lvert S\rvert\mathsf{b}_z`$ |
| $`\mathsf{Ko}`$ | $`\mathsf{Kb}\cdot\mathsf{sk} + \mathsf{Ka}\cdot\mathsf{uk} + \Upsilon\mathsf{lk}`$ | $`\mathsf{lk}`$ | $`\mathsf{Q}_2`$ | $`\lvert S\rvert\mathsf{b}_K`$ |

### 6.3 Commit

1. **E3**: for each $`(l, k)`$, $`\mathsf{iv}_{8l+k} + \mathsf{od}_{l,k}`$ lies in the inner range for $`(\mathsf{h}_L, \mathsf{m}_L)`$, where $`\mathsf{od}_{l,k} = \mathsf{const}(\sum_\pi\mathsf{di}_{\pi,l,k}\mathsf{ow}_\pi)`$ over the integers.
2. Put $`\mathsf{cl}_{\mathsf{c}}^{(i)} = \mathsf{mp}_{\mathsf{c}}(\text{own values}) + \mathsf{gm}_{\mathsf{c}}^{(i)}`$, where $`\mathsf{ds}_\pi`$ keeps the summed ciphertexts.
3. Draw the masks of Table 3, with $`\tilde{\mathsf{lk}} = \mathsf{iv}_{\mathsf{lk}} + \mathsf{dr}_{\mathsf{lk}}`$ and $`\tilde{\mathsf{fk}} = \mathsf{iv}_{\mathsf{fk}} + \mathsf{dr}_{\mathsf{fk}}`$.
4. The *first move* of a relation is its map on the masks plus the mask of its error ($`\tilde{\mathsf{e}}_2, \dots, \tilde{\mathsf{e}}_5`$, $`\tilde{\mathsf{fk}}`$). The first move of a claim is $`\mathsf{sec}_{\mathsf{c}}`$ on the masks.
5. Send the 36 $`\mathsf{cl}_{\mathsf{c}}`$, the first moves of $`\mathsf{Ua}`$ (listed), $`\mathsf{Ub}`$, $`\mathsf{Ca}`$, $`\mathsf{Cb}`$ and $`\mathsf{Ko}`$, and those of the 36 claims. For $`\mathsf{Ko}`$ reduce to $`[0, \mathsf{Q}_2)`$ and send $`\lfloor\cdot/2^{47}\rceil`$ in 71 bits, summed over the integers. Its $`\mathsf{fm}`$ is $`2^{47}`$ times the sum, modulo $`\mathsf{Q}_2`$.

### 6.4 Respond

1. **E4**: $`\mathsf{iv}_{\mathsf{lk}} - \mathsf{ch}\cdot\mathsf{os}`$ and $`\mathsf{iv}_{\mathsf{fk}} - \mathsf{ch}\cdot\mathsf{on}`$ lie in the inner range for $`(\mathsf{h}_K, \mathsf{m}_K)`$.
2. Put $`\mathsf{an}_{\mathsf{v}} = \tilde{\mathsf{v}} + \mathsf{ch}\cdot\mathsf{v}^{(i)}`$. **E5** on own values: the nine responses for $`\mathsf{rk}, \mathsf{sk}, \mathsf{uk}, \mathsf{ck}, \mathsf{cn}, \mathsf{e}_2, \dots, \mathsf{e}_5`$ lie within $`\mathsf{b}_z`$.
3. Send $`\mathsf{an}_{\mathsf{rk}}`$ (listed) and $`\mathsf{an}_{\mathsf{ck}}`$ (summed over the integers) as signed integers of 14 bits.

### 6.5 Check

1. **E5**: take the relations in the order of Table 7. Form $`\mathsf{fm} + \mathsf{ch}\cdot\text{field} - \text{map}(\mathsf{an})`$ and centre it. Where a response lies under a gap, leave out that term of the map, round by the gap to get the response, and keep the rest as the error. Responses and errors must lie within their bounds. Each claim must satisfy $`\mathsf{fm}_{\mathsf{c}} + \mathsf{ch}(\mathsf{cl}_{\mathsf{c}} - \mathsf{pub}_{\mathsf{c}}) = \mathsf{sec}_{\mathsf{c}}(\mathsf{an})`$ modulo its modulus.
2. **E6**: $`\mathsf{const}(\mathsf{cl}_{\mathsf{c}}) = \langle\mathsf{bw}_{\mathsf{c}}, \mathsf{pr}_\iota\rangle \bmod \mathsf{Q}_\iota`$ for each linking claim.
3. **E7**: put $`\mathsf{ls}_{l,k} = \mathsf{const}(\mathsf{cl}_{\mathsf{c}} + \mathsf{Lane}_{l,k}(\mathsf{dp}_\pi, \mathsf{ct}_j)) \bmod^{\pm} \mathsf{Q}_1`$. In each lane every $`\mathsf{ls}_{l,k}`$ lies within $`\lvert S\rvert\mathsf{b}_L`$, and $`\sum_k 45^k\mathsf{ls}_{l,k} \equiv \mathsf{tot}_l \pmod P`$.
4. Echo an empty value. A party of $`S`$ whose C4 passes on this echo has *passed the final check*.

A party that passes keeps its shares of row keys, masks and their products (with the ties of later keys folded in), of $`\mathsf{m}'`$ and $`\mathsf{m}''`$, its wide integers, what it received as private outputs, the opened ties, and the total of toss 2. It erases the keys $`\mathsf{dk}`$ and all other values of the engine before its next message.

## 7. Checks and rules

On each reply a party makes C3, C2 and C4, then C5 on a toss that the reply opens, and only then the checks below. Any failure ends the session. Together E1 to E7 are C13 of the protocol.

| Check | Step | Reads | What it is for |
|-|-|-|-|
| E1 | Multiply | public values | bounds the opened key and its rest |
| E2 | Multiply | own, then public values | phases, keys and escrows are short |
| E3 | Commit | own values | hides the party's own products in the lanes |
| E4 | Respond | own values | hides its own square and noise term |
| E5 | Respond, Check | own, then public values | one short opening meets all relations and claims |
| E6 | Check | public values | the projections are those of that opening |
| E7 | Check | public values | all opened values are true on that opening |

The outcomes of E3, E4 and the own forms of E2 and E5 may be observed, one bit for each. These checks end an honest session with probability at most 0.34% at 17 parties and 2.48% at 128, of which the own forms of E2 and E5 contribute under $`2^{-27}`$ for each party.<sup>[computed](../code/calc/moulin/engine_layouts.py)</sup>

An implementation must follow the rules below. No check in a run detects a breach of them.
- Each draw reads bytes of its own, once, from the step's key $`\mathsf{dk}`$. A repeated or dependent draw voids the proof and can give away the key: from one key generation if $`\mathsf{e}_0`$ reads the stream of $`\mathsf{sk}`$, and from two if $`\mathsf{sk}`$ is kept.<sup>[measured](../code/calc/security/attacks-moulin-unaided-draws.py)</sup>
- Each slot holds one value, each mask serves one tie, and each source has one role.
- No step before the final check reads the shares $`\mathsf{sh}_i`$ or $`\mathsf{sq}_i`$ of a stored share (but for the test of the share's own hash), a message, or a zero-share under any label but prep.
- An own check runs before the message of its step leaves, and after C2 to C5 on the reply before it.
- Sampling, ring arithmetic and comparisons on secret values take time and memory paths that do not depend on them. Products over the integers are exact, and so are the squared lengths of E2, which stay below $`2^{156}`$ on a false sum.
- A draw by rejection may stop after 1,024 tries with a fixed value (0 for a residue or an interval mask, position $`\iota`$ for the challenge), and an element of the reference string after twice its degree plus 1,024 words, with zeros. A try fails with chance at most $`7/16`$, and a word of the reference string with chance under $`2^{-26}`$, so a uniform stream meets either cap with chance under $`2^{-1000}`$.

## 8. Sizes

**Table 8. Bytes that one party sends**, for $`n_c`$ ciphertexts, $`n_p`$ pairs and $`n_o`$ values opened from round 4 on.<sup>[computed](../code/calc/moulin/engine_layouts.py)</sup> That script gives the rows for ciphertexts, products and openings. [A second script](../code/calc/variants/_carries_count.py) gives the row by carries. The other fields are their lengths in the crate's [vectors](../code/moulin/mpc/vectors/engine-run.txt).

| Round | Field | Bytes |
|-|-|-|
| 1 | ciphertexts | $`233{,}472 n_c`$ |
| 1 | $`\mathsf{Ua}`$; $`\mathsf{Ka}, \mathsf{Kb}`$; $`\mathsf{Ub}`$; $`\mathsf{Ca}`$; $`\mathsf{Cb}`$; $`\mathsf{Cm}`$ | 52,224; 483,328; 278,528; 139,264; 45,696; 110,208 |
| 2 | $`\mathsf{Ko}`$ | 157,696 |
| 3 | products; projections | $`2{,}048\cdot\mathsf{bt}\cdot n_p`$; 3,584 |
| 3 | by carries, for $`n_s`$ opened slots | $`\lceil\lceil 16{,}384 n_p/11\rceil\lceil 11\log_2T\rceil/8\rceil + 5.5 n_s`$; 3,584 |
| program | openings | $`5.5 n_o`$ |
| Commit | claims and their first moves; relations | 170,752; 661,120 |
| Respond | responses | 39,424 |

With nonce, tosses and tags, and with hash commitments for the tosses, a batch of 32 attempts at 17 parties sends 61.7 MB up to the end of the final check: 39.0 in ciphertexts, 17.3 in products, 3.2 in openings and 2.1 in all other fields.<sup>[computed](../code/calc/moulin/engine_layouts.py)</sup> A sign takes one slot of a ciphertext and one of a pair, about 20 bytes, and signs make up two thirds of the total. A party also receives the opened slots, its hidden slots and the listed fields, which grow with $`\lvert S\rvert`$.

## 9. Notes for implementers

The ciphertext moduli do not split the ring fully, so ring products are computed over the integers through auxiliary NTT primes. The [code](../code/moulin/mpc) multiplies on integers, which needs no processor feature. The [engine's crate](../code/moulin/mpc) has the form of section 4.4 under the feature `carries`, outside the translation to Lean. [Unaided Moulin's crate](../code/moulin/unaided/src/placement.rs) also names the first empty slots that no run fills, one for the loading and one for each attempt. No run of this specification reads them; they leave room for the masks of the sums in [a sketch of identifiable abort](../ideas/test-hidden/moulin-unaided-identify.md#proofs-after-the-final-check).
