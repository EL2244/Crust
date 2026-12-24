# From an encrypted seed to shares of a Gaussian nonce

Here we describe the circuit that [Graupel](graupel.md) evaluates under FHE to produce its nonces, and how the resulting ciphertexts are converted into shares. Starting from one encrypted seed, the circuit obtains near-Gaussian nonces by a shallow computation modulo 769. Its pseudorandomness reduces to plain LWE with a bounded error distribution. Converting to shares requires smudging noise, and we determine its width. We then give two variants of the circuit. The first uses an acyclic key chain, thereby removing the circular-security assumption. The second allows a single block to be used for more than one signer set.

Graupel uses Moulin's signing circuit, which computes a nonce together with a Gaussian rejection test on a single scalar. In Moulin this circuit is evaluated by MPC. Graupel instead uses an encrypted seed, following the encrypted nonce of [THED](https://eprint.iacr.org/2026/638). Each party loads a *table*, consisting of the seed encrypted under leveled BGV and the public keys required for the evaluation. Attempts are grouped into *blocks*. For every block, each party evaluates the same public circuit on the seed, then converts the encrypted nonces into its share.

The circuit has to be both a pseudorandom function with Gaussian vectors as outputs and shallow. Under leveled BGV, each multiplication along a chain of multiplications uses up part of the modulus, while a larger modulus requires a larger ring. AES has been evaluated under leveled BGV ([Gentry, Halevi and Smart, 2012](https://doi.org/10.1007/978-3-642-32009-5_49)), yet its depth is well beyond what we can afford, even before its output is shaped into a Gaussian.

For this reason the generator is built on a rounded inner product. It computes the inner product of the seed with a fresh public vector modulo a small prime and retains only the approximate position of the result. The portion discarded by rounding plays the role of the LWE error and hides the seed under an LWE-type assumption, which is stated below. As a result, the generator's depth is that of one inner product and one rounding. Apart from a small number of multiplications and one lifting step, the remainder of the circuit is linear.

## Evaluating the generator

A block's nonces are obtained in four steps:

- *inner products* of the seed with public vectors give residues modulo a prime;
- *look-ups* round each residue to one of a few values;
- *lifting* moves those values to a larger modulus in which sums do not wrap;
- *mixing* adds thousands of them into nonces close to Gaussian.

The steps are drawn in Figure 1. The final stage shown there, which multiplies by $`\mathbf{s}^\ast`$ and switches to the opening key, belongs to Graupel's opening and is covered on [Graupel's page](graupel.md).

### Inner products

Each plaintext is a vector of 15,360 slots holding residues modulo the prime $`P = 769`$. The seed occupies three ciphertexts, with two residues per slot, and is split into 120 secrets of 768 residues each. A single secret is denoted $`\mathbf{k}`$. When a party loads its table, it derives once the rotations of the seed ciphertexts that allow each slot to read one secret.

For every output, a fresh public vector $`\mathbf{a}`$ is obtained by hashing the name of the block. Sixty slots, each reading a different secret, share this vector, and each of them computes $`\langle\mathbf{a}, \mathbf{k}\rangle \bmod P`$. With eight outputs per slot, a block yields 122,880 residues, or 1,024 per secret. Of a slot's eight outputs, six go to the look-ups and the remaining two are used as signs in mixing.

### Look-ups

The 769 residues are placed around a circle. A *step map* cuts the circle into 31 arcs that we are free to choose, each 16 to 40 residues in length, and is constant on every arc, equal there to some small integer. Being odd, it assigns the negated value to the mirror image of an arc. Applying a step map to a residue is called a *look-up*, and a block works with two step maps.

Every function on $`\mathbb{Z}_{769}`$ is a polynomial of degree below 769. With 769 between $`2^9`$ and $`2^{10}`$, evaluating such a polynomial costs ten levels of products. That cost leads the circuit to split a look-up into two parts. The first polynomial outputs nothing more than the arc's index $`m`$, which ranges over the 31 values $`-15`$ to $`15`$. The second sends $`m`$ to the value the step map has on that arc. The lifting step is this second part.

### Lifting

A nonce adds up thousands of step-map values. These sums must not wrap, and the rest of the circuit runs modulo $`P^4`$ to keep them from doing so. Decrypting a BGV ciphertext returns its plaintext plus noise, and in BGV that noise is always a multiple of $`P`$. For the ciphertext of the arc index $`m`$, this means that modulo $`P^4`$ it contains $`m + Pg`$, where $`g`$ is some value that is not known.

At each of the 31 arc indices, the lifting polynomial $`G`$ equals the map's value for that arc, and its first three derivatives are zero there. When $`G(m + Pg)`$ is expanded as a Taylor series about $`m`$, those zero derivatives remove the terms in $`P`$, $`P^2`$ and $`P^3`$, and every term beyond them is a multiple of $`P^4`$. Hence $`G(m + Pg) = G(m)`$ modulo $`P^4`$, and the unknown $`g`$ drops out of the result.

### Mixing

An *entry* is the sum of four look-ups, two with each of the block's step maps. Within a block, 20,480 entries are mixed by a $`\pm 1`$ matrix of that size whose rows are orthogonal. The block's seven nonces have 2,816 values each, and the 20,480 results have room for all of them.

With nothing else added, the matrix is a mere rotation, which does not suffice. A block's rejection tests read inner products between its nonces and the shifts $`c\mathbf{s}`$ (how much the key moves a response). If the shifts lined up with one column of the matrix, they would together pick up barely more than one entry. Multiplying every result by a hidden sign fixes this, since such inner products then see an even blend of all entries.

Each slot has two outputs that no look-up uses, and the signs are drawn from those. These outputs are residues, each interpreted as an integer from $`-384`$ to $`384`$. Its absolute value, in $`[0, 384]`$, belongs to one of the four quarters of that range, and that quarter encodes two signs. Each hidden sign is the product of three such signs.

Graupel's rejection test has two more inputs, an exponential noise $`E`$ and a mask $`r`$. $`E`$ is built from spare look-ups (a sum of two squared normals is exponential), and $`r`$ from spare signs. Unaided Moulin makes its [nonce from signs](nonce-from-signs.md) by the same method, its bits coming out of MPC.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-circuit-dark.svg">
  <img src="../../figures/graupel-circuit.svg" width="640" alt="The evaluation of one block, from the encrypted seed to seven encrypted nonces. The ciphertext modulus falls from 780 to 167 bits. The look-up and the lift, the two deep nonlinear steps, spend about 250 bits each.">
</picture>

Figure 1: most of a block's modulus goes to the look-up and the lifting step. The bits are those of the levels in [the specification](../../specs/graupel.md).

### Tuning the distribution

Mixing brings each coordinate close to normal. Rejection sampling over $`2^{60}`$ attempts nonetheless detects small deviations. The deviations are measured degree by degree through *Hermite coefficients*, and the coefficient of degree $`k`$ is zero when the moments up to order $`k`$ agree with those of a normal distribution. Mixing damps the coefficients of high degree. Tuning removes the low ones, as the value of each step map on each arc can be chosen freely. The two maps are adjusted until the coefficients of degree 4 and 6 of an entry are almost zero (Figure 2).

The deviations left after tuning and mixing, along with the test's small errors, weaken the forgery bound by a factor of 1.083 (most of the factor 1.1 in [Graupel's bound](graupel.md#security)), a power $`449/450`$ and an additive term of $`2^{-136.7}`$. The Lean statement of this bound is [`Graupel.Rejection.Claim`](../../lean/Graupel/Statement/Rejection.lean#L170).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-maps-dark.svg">
  <img src="../../figures/graupel-maps.svg" width="640" alt="Two odd step maps send residues mod 769 to small integers. The sum of two look-ups in each map is close to normal, since its Hermite coefficients of degree 4 and 6 nearly vanish. Mixing 20,480 entries shrinks the coefficients of high degree. Tuning and mixing together leave each coefficient of degree 4 to 12 of one coordinate under 2 to the power minus 52.">
</picture>

Figure 2: the low Hermite coefficients are removed by tuning and the high ones by mixing, and neither suffices without the other. The upper panels plot the two maps on half of their residues, and one entry with a normal density for comparison. The coefficients in the lower panel are computed from the exact moments of the maps in [the figure's source](../../figures/src/graupel-maps.fig.mjs).

## Security of the generator

### Reduction to LWE with ramp errors

A step map is similar to the rounding of learning with rounding (LWR), but the known reductions from Gaussian LWE to LWR need a modulus larger than the number of samples. Here $`P = 769`$ is used for $`2^{75}`$ samples (the count is derived below).

A different reduction works here. To learn the arc that contains $`\langle\mathbf{a}, \mathbf{k}\rangle`$ is to learn this value up to an error that is uniform on the arc. This reduces the generator to LWE with errors of this kind, at one sample per output. The reduction maps each LWE sample, in dimension one below a secret's 768, to what the generator discloses: a vector $`\mathbf{a}`$ and an arc. Arc lengths run from 16 to 40 residues, so the reduction must generate uniform errors of every length from 16 upward. It proceeds in three steps, the third working with an error shaped like a ramp.

1. *Pick the arc first,* with probability proportional to its length. For instance, say it consists of the 36 residues from 17 to 52. From an LWE sample $`y = \langle\mathbf{a}', \mathbf{k}'\rangle + e`$ in one dimension less, with $`e`$ uniform on $`0, \dots, 35`$, extend $`\mathbf{a}'`$ by the coordinate $`52 - y`$. For the secret $`(\mathbf{k}', 1)`$ the inner product then equals $`52 - e`$, a uniform point of the arc, as for a real output. When $`y`$ is uniform, nothing about the arc can be read from the vector.
2. *Hide the known coordinate.* No coordinate of a real secret is known. To match this, apply a random invertible map to the secret and its inverse transpose to the vectors; no inner product changes.
3. *Derive all lengths from one error distribution.* Step 1 needs a uniform error for each arc length, and these should all follow from a single assumption. Give $`e`$ a ramp distribution on $`0, \dots, 15`$ with weights $`16, \dots, 1`$. On each of the 16 values a ramp plus its mirror image equals the constant 17, and a suitable mixture of shifted ramps and mirror images is constant on any interval of at least 16 values. A shift of the sample shifts its error, and a negation mirrors the error. With these two operations, the reduction converts a ramp error into a uniform error of any such length.

The outcome is an instance of plain LWE, in dimension 767 modulo 769, with the ramp (standard deviation 3.87) as its error distribution. These three steps extend Theorem 5 and Lemma 5 of [Bogdanov et al., 2016](https://eprint.iacr.org/2015/769).

The layout determines the number of samples. Each vector $`\mathbf{a}`$ is shared among sixty slots whose sixty secrets all differ, so a hybrid over the slots loses a factor of 60.<sup>[Lean](../../lean/Graupel/Generator/Statement.lean)</sup> Each of its 60 uses concerns two of the 120 secrets, and a secret has 1,024 outputs per block, for $`2^{11}`$ in all per use. Graupel's limit of $`2^{64}`$ blocks then brings the total to $`2^{75}`$ samples.

### Hardness

The ramp is an error distribution of our choice. At these sizes, no reduction from Gaussian errors is known. Bounded errors are open to algebraic attacks, hence the importance of the limit on samples: linearization ([Arora and Ge, 2011](https://doi.org/10.1007/978-3-642-22006-7_34)) needs about $`2^{109}`$ samples ([the count](../../security/generator.md#linearization)). At $`2^{75}`$ samples the cost of the instance exceeds $`2^{320}`$ in each of the five cost models of [our margins](../../security/margins.md). ML-DSA-65's MLWE, for comparison, costs between $`2^{181}`$ and $`2^{204}`$.<sup>[estimated](../../code/calc/security/generator-prices.py)</sup>

### Generating the seed

Sampling the seed is no party's task: the seed is encryption noise. In BGV a ciphertext decrypts, modulo the plaintext prime, to its plaintext. A ring-LWE sample that carries no payload decrypts to its error. Normally the noise is made a multiple of the prime. If instead the error is left untouched, the sample encrypts the residue of its error. The three seed ciphertexts are samples of this type with wide errors, and the residues of those errors are uniform to within $`2^{-500}`$ ([proof](../../proofs/graupel.md#53-the-table-becomes-uniform-game-5)). Both facts appear in earlier work ([Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293), section 8.3; [Gentry, Peikert and Vaikuntanathan, 2008](https://eprint.iacr.org/2007/432), Corollary 2.8). The most that corrupt parties in key generation can do is shift the seed by a known value.

## Conversion into shares

Evaluating a block leaves its nonces as ciphertexts. Graupel converts them into shares by local conversion, and no message is exchanged. Before rounding, decryption computes the plaintext plus a small error. That value is called the *phase* of the ciphertext. A party derives its part of the phase from its share of the key. Modulo 1, the parts add up to the phase. Each party then scales its part to a target modulus and does the rounding with a Gaussian draw (Figure 3).

Graupel applies local conversion to the nonce modulo $`q`$, the scalar $`v`$, the lock and $`c\mathbf{s}_1`$ (all defined on [Graupel's page](graupel.md)). The choice of target modulus is free. The parts may first go through any public integer-linear map: such a map sends integers to integers.

[Boyle et al., 2019](https://eprint.iacr.org/2019/448) (section 7.4) expand a seed under BGV and decrypt it into shares for two parties, by way of the distributed decryption of [Dodis et al., 2016](https://eprint.iacr.org/2016/272) and [Boyle, Kohl and Scholl, 2019](https://eprint.iacr.org/2019/129). Beyond two parties plain rounding no longer works, and noise takes its place, as in unaided Moulin's [change of modulus](nonce-from-signs.md#modulus-switching-on-additive-shares). This noise must hide the ciphertext's error $`e`$.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-conversion-dark.svg">
  <img src="../../figures/graupel-conversion.svg" width="640" alt="Local conversion in three steps. First, the parties' shares of a ciphertext's phase add up, modulo 1, to the plaintext plus a tiny error. Second, each party adds Gaussian noise far wider than that error, so the sum looks the same with and without it. Third, zero-sum masks make each message uniform alone, and cancel in the sum.">
</picture>

Figure 3: summed, the parts give the phase; the noise hides the ciphertext's error $`e`$; the masks cancel in the sum. The error is drawn greatly enlarged.

For statistical hiding the noise would need to be some $`2^{128}`$ times larger than the error. An argument from Rényi divergence gets by with far less. A shift by $`e`$ of a Gaussian with deviation $`\sigma`$ costs $`\alpha e^2/2\sigma^2`$ in [Rényi divergence](../ground/proof-recipe.md) of order $`\alpha`$. The order we use is $`\alpha`$ = 4,096.

The lock is the worst case: its products amplify the error. Measured on the scale at which the lock's coordinates are integers modulo $`2^{11}`$, the error reaches $`2^{-43.6}`$, and the noise there has deviation 4.25. Each of $`2^{60}`$ attempts has at most $`2^{14}`$ of these coordinates, for $`2^{74}`$ overall. Across all of them the cost is a factor below 1.05 and a power $`4095/4096`$, worth a tenth of a bit in total ([proof](../../proofs/graupel.md#52-shares-and-smudging-game-4)).

The bound on $`e`$ must hold for each public input open to influence by corrupt parties. Average-case estimates offer no such bound. Instead, the evaluator computes *certified noise bounds* from public values, one operation at a time. These bounds are valid for any key outside a set of *bad keys* of probability $`2^{-130.9}`$.<sup>[Lean](../../proofs/graupel.md#10-what-does-lean-cover)</sup> If the bounds for a block go past fixed thresholds, the parties refuse the block.

The rules that yield these bounds are checked by [Lean](../../lean/Graupel/Witness/CorrectSpec.lean#L33 "Graupel.Evaluator.Circuit"), on a transcription of the circuit in exact arithmetic. Replaying [Lean's list of 1,619 operations](../../code/graupel/fhe/vectors/circuit.txt) through the Rust engine, [a test](../../code/graupel/fhe/src/circuit/listed.rs) obtains word-for-word identical ciphertexts on one block. The code's handling of the bounds in floating point is tested for correctness but not proved correct. A [replay of this circuit](../../code/prototypes/graupel-acyclic/README.md#running), five blocks on three dealt tables with sampled keys, leaves the two tightest bounds 0.44 and 0.51 bit or more under their thresholds. For the opened values, the actual errors lie between 10 bits (the nonce) and 15.6 bits below their bounds, including on the two tables whose errors were dealt close to their own bounds.<sup>[measured](../../code/prototypes/graupel-acyclic/runs.txt)</sup>

## Assumptions closer to ML-DSA

The rungs in [our classification of assumptions](../ground/assumptions.md) are 1 for the standards, 2 for the lattice problems of ML-DSA-65 itself, 3 for MLWE at other distributions or sizes, 4a for another studied problem and 4b for a problem with no known reduction. Below are two changes that move Graupel toward ML-DSA. Graupel includes the first, whereas the second is put forward only as an idea.

### The standard key distribution

In Graupel the two halves of the shift are masked separately, $`c\mathbf{s}_1`$ by the nonce $`\mathbf{y}`$ and $`c\mathbf{s}_2`$ by a second nonce $`\mathbf{y}'`$. The second has to stay narrow so that [the hints absorb the difference](open-commitment.md), and we choose it six times narrower than $`\mathbf{y}`$. Consequently, in the test $`c\mathbf{s}_2`$ carries six times the weight of $`c\mathbf{s}_1`$.

Because FIPS 204 samples both halves of the key from one distribution, its shift is longer than that of an unbalanced key that is wide on $`\mathbf{s}_1`$ and narrow on $`\mathbf{s}_2`$. This longer shift is absorbed by three of Graupel's constants, namely the bound of its key test, which rejects the keys with the longest shifts (0.75% of [3,000,000 sampled keys](../../code/calc/graupel/accept_rate.py)); an offset in the noise $`E`$; and its window. With these adjustments the test accepts 0.50 of attempts, compared with 0.56 for the unbalanced key,<sup>[computed](../../code/calc/graupel/attempts.py)</sup> and the benefit is that a forgery reduces to the problems of ML-DSA-65 itself.

### An acyclic key chain

A key cycle places Graupel's mechanism on rung 4b. The key-switching keys for products and rotations encrypt functions of $`\mathsf{sk}`$ under $`\mathsf{sk}`$ itself, which forces the proof to assume circular security.

This cycle can be avoided. Since Graupel does no bootstrapping, no ciphertext ever needs to go back to an earlier key. That allows each step to switch to a new key, following the original BGV paper, so that the keys form an acyclic graph. The proof becomes a hybrid argument that begins at the last key and moves backward one key at a time, with every step requiring only ring-LWE. Four rules carry the argument. Among the keys of the graph, the payload of each ciphertext in the table reads only those that come before its own key, with the opening key last; the exception is ten rows of the lock, which [form no cycle](graupel-lock.md). Each ciphertext has a name that no other has, from which its public half and its error are drawn, since two ciphertexts with one public half under one key reveal the difference of their payloads. No key and no rotation of the seed is derived at load, as these derivations run around the cycle, so the table stores 48 seed ciphertexts, each with its own error. The dealer erases all keys together with the signing key. Each key opens all earlier ones, and with them the seed.

With an acyclic graph of 39 keys, the circuit is evaluated on the same primes. For a dealt key, static corruption and correct evaluation, the loss on ring-LWE with sparse keys is below 5.4 bits. This places the mechanism on rung 4a, where it stays even with Graupel's [tokens](graupel-turns.md) and [disputes](graupel-cheaters.md) included.<sup>sketch; [computed](../../code/calc/graupel/acyclic_numbers.py)</sup>

Circular security disappears from the assumptions, and messages and rounds are unchanged. The overhead falls on the mechanism. Because each key in the chain needs a separate set of switching keys, each party's table becomes several times larger and every block is slower. Dealerless key generation executes 13 copies of the MPC in parallel, and as a result each uploading party sends much more than in Graupel's key generation.<sup>computed: [table](../../code/calc/graupel/acyclic_costs.py), [key generation](../../code/calc/graupel/acyclic_keygen.py)</sup> Graupel retains the cycle and includes circular security in its assumptions. The acyclic chain makes sense for a deployment that rejects that assumption and has room to store the larger table.

## Signing with a larger preparing group

Signing in Graupel proceeds in batches. Each batch starts from a jointly generated coin, evaluates one block of the circuit, and in its step 3 converts the block's nonces into shares. Because a batch is tied to a single signer set, the loss of any party forces a fresh block.

Like the first round of [Mithril](https://eprint.iacr.org/2026/013), the circuit is independent of the signer set. The set enters at step 3 and nowhere else, and the coin names it purely as a design choice of ours. The coin can name a larger group instead. When $`m`$ parties generate the coin and evaluate a block, any $`\lceil (m + T)/2 \rceil`$ of them are allowed to run step 3 on it.

A risk comes from two sets that respond with the same nonce. Any two such sets have at least $`T`$ parties in common, which must include an honest one, and that party opens any attempt only once and only for one set. At every run of step 3, the first included, each party tests that the set has at least $`\lceil (m + T)/2 \rceil`$ distinct members, all among the $`m`$ of its own coin, with $`T`$ read from its own record of the key. Without the count, the test for distinct members or the test for membership, [one attempt opens for two sets](../../code/calc/variants/graupel_variants_toy.py). The party also tests that the set includes itself. Each run has a name of its own, a hash of the batch, the set, a number above those of all earlier runs in the batch and the unused attempts that it converts. Weights, noise draws, masks and commitments to $`\mathbf{w}`$ are made afresh for this set and name. A party refuses to open its part until all commitments under the present name are fixed, or else the adversary chooses the challenge. Each name counts its blocks again toward Graupel's limit on blocks. The honest party in common still opens each attempt only once. To this end, its record of used attempts is part of the batch and persists through a rerun of step 3 for another set, and a restart discards the batch; otherwise one attempt can be opened twice. Step 3 reruns only while no session is open and erases the values for the earlier set, because a session still in progress would pair a nonce share for one set with a key share for another, which lets the nonce cancel. The later rounds of a session run on the set and name under which it opened. Approvals and the approval check carry the name and the set of the current step 3, or else a set that no one approved [can respond](../../code/calc/variants/adaptive_graupel_inputs.py). In the same way, [TALUS](https://arxiv.org/abs/2603.22109) binds each nonce to one quorum.

For 17 of 25 with all 25 parties preparing, any 21 can approve and sign, so four can drop out without a block being wasted. The trade-off is that each signature needs 21 online parties rather than 17, and all 25 evaluate the block. The size is tight: two sets with one member fewer can meet in corrupt parties alone, and both then respond on one nonce. Spare signers cover parties that drop out and do not help against cheaters. [The proof for cloned or reset parties](../../proofs/resets-graupel.md) needs all signers of a batch, so it does not extend to this variant.

## Other sources of hidden residues

Graupel's messages stay in the kilobyte range thanks to the encrypted generator. The circuit needs hidden residues, values modulo the prime that none of the parties knows. There are three other sources, and all three have a drawback.

- *Fresh ciphertexts* from each signer would run to megabytes per signature, not yet counting any proof that they are well formed.
- *Published ciphers* designed for evaluation under FHE, of which [Pasta](https://eprint.iacr.org/2021/731) and [HERA](https://eprint.iacr.org/2020/1335) are examples, are analysed for primes above $`2^{16}`$. A look-up is a polynomial of degree below the prime. At the smallest such prime this makes the product count eight to nine times larger and raises the depth from ten levels to 16.<sup>estimates: 9.2 from [the root of the degree](../../code/calc/graupel/costs.py), 8.1 from [the count 2√<i>d</i> + log <sub>2</sub><i>d</i>](../../code/calc/security/generator-lock-budget.py)</sup>
- *One-time seed slots* can drive a generator built on ring-LPN (learning parity with noise over a ring). A small number of stored hidden residues specify a sparse noise vector, which a public linear code stretches into many values. Slots are single-use, and two signer sets may have no honest party in common, so the approach requires a count that all signer sets agree on. In place of the count, [a sketch](powers-sources.md#outputs-from-sparse-noise) uses one checked upload each *season*, a run of signatures by the same signer set. It does not estimate the cost of the noise weight it works at.

A step map has discontinuities at the arc boundaries, and these force its reduction to use errors as wide as an arc and lead it to the ramp distribution. [Smooth Graupel](graupel-smooth.md) is free of these discontinuities. It runs under CKKS, the homomorphic scheme for approximate arithmetic, and its outputs are all smooth functions of $`\langle\mathbf{a}, \mathbf{k}\rangle/q_0`$ for a modulus $`q_0`$. Because a small error in this input has only a small effect on the output, the smudging noise also hides an ordinary Gaussian LWE error, and the proof may introduce such an error although no party sampled it. This would move the generator's assumption from the ramp to Gaussian LWE. As sketched, its lock is statistical and uses multipliers drawn fresh at each attempt in place of long-term secrets.

Smooth Graupel is weaker than Graupel. Its circuit errors lack proven bounds, its key generation exists only as a sketch, it has two key cycles, and its FHE keys approach the limit of their rings. Its deep approximate circuit calls for a larger ring and modulus, and as a result its table is several times the size of Graupel's. Its argument is a sketch as well and involves more Rényi steps over the core.

Of the encrypted generators in the literature, THED generates nonces with a rounding-based PRF under CKKS and assumes that PRF. [Cong et al., 2026](https://eprint.iacr.org/2026/2403) derive every fresh ciphertext of an MPC from an encrypted PRF, following the LWR-based PRFs of [Deo et al., 2025](https://eprint.iacr.org/2024/665). [Hasler, Reisert and Küsters, 2025](https://eprint.iacr.org/2025/1637) draw BFV ciphertexts from a random oracle, bootstrap them, and set their parameters through a reduction to ring-LWE.

## Open problem: small messages with small tables

Current FHE designs pair small messages with large tables. Two sketches rework the generator itself. [Graupel with opened powers](graupel-powers.md) aims to trade more bytes for a smaller table. It uses a dealer and a seed for each signer set, and is good for one season of one signer set. Two open hypotheses underlie it, and it leaves the key cycle in place. It could instead run on a key chain, and a bound for that case is open. [Power classes](graupel-power-classes.md) would avoid a key cycle but bring a dealer, a much larger public table, three open hypotheses and a new premise not studied at these sizes.

No construction that we know of combines small messages and small tables with a seed that lasts for the lifetime of the key and is secure under LWE, and no bound rules one out. Between MPC and FHE, [no third mechanism](obstacles.md#preprocessing-between-mpc-and-fhe) has turned up.

[Glaze on a menu](glaze-menu.md) turns to local nonces and gets to such sizes with neither FHE nor a dealer. Each signer samples a nonce for itself, and the signers run one joint test on inputs validated by proofs. It does, however, sign under a key of its own, with a signature distribution on rung 3, a proof for $`2^{44}`$ attempts per party, signer records that must never be rolled back, and a large setup for each party.

## Related work

Slots first appear in [Smart and Vercauteren, 2011](https://eprint.iacr.org/2011/133). The lifting step applies digit extraction ([Halevi and Shoup, 2015](https://eprint.iacr.org/2014/873), section 5.3) to a restricted set of inputs, here the 31 arc indices ([Geelen et al., 2023](https://eprint.iacr.org/2022/1364), section 4.3), and for signs it uses the polynomial of [Cheon, Kim and Kim, 2020](https://eprint.iacr.org/2019/1234). Plaintexts modulo a power of a prime ideal come from [Geelen and Vercauteren, 2025](https://eprint.iacr.org/2024/1587), and the packing of single values from [Chen et al., 2021](https://eprint.iacr.org/2020/015). [HElib](https://www.shoup.net/papers/helib-design.pdf) attaches a noise bound to each ciphertext, with some heuristic tails. [Li et al., 2022](https://eprint.iacr.org/2022/816) show that flooding, the smudging noise used in local conversion, must be sized from a publicly computable bound. The key chains with a switch at each level used by the acyclic variant already appear in the original BGV paper ([Brakerski, Gentry and Vaikuntanathan, 2011](https://eprint.iacr.org/2011/277)).

For the details, see the [specification](../../specs/graupel.md), the [proof](../../proofs/graupel.md) and [the FHE implementation](../../code/graupel/fhe).
