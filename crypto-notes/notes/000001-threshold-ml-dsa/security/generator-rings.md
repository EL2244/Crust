# Graupel: circular security, ring-LWE parameters and smudging noise

In Graupel's public table, one cycle of keys is safe only under an assumption. The table holds the square of the evaluation key $`\mathsf{sk}`$ and six automorphic images of it, all encrypted under that same key. BGV and BFV usually run under the same assumption, for which no reduction is known. As Graupel does not bootstrap, a chain of keys could break the cycle, with each key switch going to a later key, but the table would be bigger and the work heavier. Any other ciphertext that depends on a key is reduced to ring-LWE or module-LWE, by the order of key generation, by a shift or by a change of variables, unless an earlier step of the proof has already made it independent of the key.

For how Graupel is built, see [from an encrypted seed to shares of a nonce](../ideas/test-hidden/graupel-seed.md). The key dependencies come first, then the assumption and related work, the chain of keys, a comparison of the ring-LWE instances with published parameter tables, and the smudging argument.

## Key dependencies

An arrow $`x \to k`$ means that $`x`$ is encrypted or masked under $`k`$. The opening key is $`\mathsf{ok}`$, the secrets of [Graupel's lock](generator-lock.md) are $`\mathbf{g}_j`$, and the conjugate of the signing key is $`\mathbf{s}^\ast`$. Signing, [key generation and resharing](../ideas/test-hidden/graupel-keys.md) and [disputes](../ideas/test-hidden/graupel-cheaters.md) all appear in the table. The [robust form](../ideas/test-hidden/graupel-robust.md) contributes no dependency beyond these: the lock's rows are not in its table, and it sends its shares under ML-KEM keys.

| Phase | Arrow | Why it is safe |
|-|-|-|
| table | $`\mathsf{sk}^2 \to \mathsf{sk}`$ | **assumed** |
| table | $`\sigma(\mathsf{sk}) \to \mathsf{sk}`$ for six automorphisms | **assumed** |
| table | $`\mathbf{s}^\ast`$, $`\mathbf{s}\mathbf{s}^\ast \to \mathsf{sk}`$ | payloads that the reduction knows |
| table | seed $`\to \mathsf{sk}`$ | the seed is the residue of a wide error, which splits into a known part and $`D_{3.2}`$ |
| table | $`\mathsf{sk}`$, $`\mathbf{s}_1`$, $`\mathbf{g}_j \to \mathsf{ok}`$ | a later key |
| table | $`\mathbf{g}_j \cdot \mathsf{ok} \to \mathsf{ok}`$ | a shift of the uniform half |
| key generation | fresh values $`\to`$ the MPC engine's key $`\to`$ further keys of the same run | later keys |
| key generation | squares of keys | opened under wide masks, with no encryption |
| key generation | a value that is a payload in one commitment and the error of another | a change of variables |
| signing | values computed from a share of $`\mathsf{ok} \to`$ unlock strings $`\to \mathbf{g}_j \to \mathsf{ok}`$ | a loop in form only: masks and smudging first remove $`\mathsf{ok}`$ from all messages |
| signing | shares of $`\mathbf{w} \to`$ seeds of commitments $`\to`$ pair keys | later keys |
| resharing, channels | shares and messages $`\to`$ pair keys $`\to`$ ML-KEM keys | later keys |
| identifiable abort | blinding values $`\to`$ a share of $`\mathsf{ok}`$ | a shift, since they are linear in $`\mathsf{ok}`$ once their sum is open |

Of the dependencies in the table, then, only the cycle at $`\mathsf{sk}`$ is left to an assumption.<sup>sketch</sup>

### The assumption

$`R_Q`$ is the cyclotomic ring of conductor 197,120 and degree 61,440, taken modulo divisors $`Q`$ of one 928.6-bit modulus. In the tensor basis, $`\mathsf{sk}`$ is ternary with $`\Pr[0] = 15/16`$, the $`a_i`$ are uniform and $`e_i \leftarrow D_{3.2}`$. The assumption states that the pairs $`(a_i, -a_i\mathsf{sk} + \gamma_i f_i(\mathsf{sk}) + e_i)`$ are indistinguishable from uniform, where the gadget values $`\gamma_i`$ are public and $`f_i \in \lbrace \mathsf{sk}^2, \sigma_1(\mathsf{sk}), \dots, \sigma_6(\mathsf{sk}), 0 \rbrace`$. Of the rows, 33 have $`f_i \ne 0`$ and nine have $`f_i = 0`$. [The ladder of assumptions](ladder.md) places this assumption at rung 4b, and no reduction for it is known.

### What reduces to ring-LWE

If the reduction knows $`u`$ and $`v`$, then encrypting the payload $`u + v \cdot s`$ under $`s`$ gives a ring-LWE sample whose two components are each shifted by a known value.<sup>[Lean](../lean/Graupel/KeyChain/Statement.lean)</sup> That takes care of gadget multiples of $`s`$ and of rows that multiply by another secret. It leaves out $`s^2`$ and $`\sigma(s)`$, because neither is linear over the ring. In the slot representation a sample is a diagonal matrix times $`s`$, and however a diagonal matrix is shifted, it gives no permutation and no square.

### Related work

[Fan and Vercauteren](https://eprint.iacr.org/2012/144) (section 4) publish the relinearization key under the same secret and describe the property as "a form of weak circular security". [Geelen and Vercauteren](https://eprint.iacr.org/2024/1587) make the same remark about their switching keys. Their non-integer plaintext modulus appears here in BGV form. [Brakerski, Gentry and Vaikuntanathan](https://eprint.iacr.org/2011/277) sidestep the property by switching to a new key at each level. [Brakerski and Vaikuntanathan](https://doi.org/10.1007/978-3-642-22792-9_29) (Crypto 2011) report a proof of security for polynomials of the key. The proof, however, is for ciphertexts with more elements. [Micciancio and Vaikuntanathan](https://doi.org/10.1007/978-3-031-57728-4_10) (PKC 2024) state conjectures about LWE in the presence of encryptions of quadratic functions of the key. They report a proof of the linear case and leave ring-LWE and automorphism keys open. Such keys are published under the same secret in [HElib](https://eprint.iacr.org/2020/1481) and in SEAL.

## A chain of keys

The source of the cycle is that key switching returns to $`\mathsf{sk}`$ itself. If every key switch instead goes from one key to a later one, no key is ever encrypted under itself. Two switching keys are then needed for each product, for $`\mathsf{sk}_i`$ and for its square $`\mathsf{sk}_i^2`$. A ciphertext that sits idle while the others advance has to be switched to the later key too. Graupel derives some switching keys and most seed ciphertexts from stored ones by going round the cycle, so the chain has to store them all. Most of the growth in cost comes at the top levels, where ciphertexts are largest and each product needs two keys ([the count of the table](../code/calc/graupel/acyclic_costs.py)). In bytes, key generation carries the bulk of the added cost, because the MPC has to draw the secrets of all the keys in the chain ([the count of its runs](../code/calc/graupel/acyclic_keygen.py)).

A hybrid argument running back from the last key would give security. The keys are drawn in order, each with its own ring, modulus and distributions, and the argument ends with one ring-LWE term per key. Lean has this hybrid for an abstract chain.<sup>[Lean](../lean/Graupel/KeyChain/Statement.lean)</sup> Four steps lie between it and the table: the split of the seed rows' wide errors, rows in other rings and under other moduli, uniform halves that are hashed from a seed, and the shares of the last key. With these steps, and with the correct-evaluation assumption read for the chain's circuit, signing would need no assumption at rung 4b.

One such chain appears on [the page on the seed](../ideas/test-hidden/graupel-seed.md#assumptions-closer-to-ml-dsa); [a replay of its circuit](../code/prototypes/graupel-acyclic/README.md) on Graupel's engine gives its timing. The chain is a sketch: no bound has been proved on the rate at which its blocks pass, and its key generation is counted but has no proof.

## The ring-LWE instances

### Reductions to standard forms

A row of the large ring under $`\mathsf{ok}`$ consists of four samples over the small ring. Reducing the sample yields a smaller modulus; adding noise yields wider errors. Conditioned on the hints that key generation reveals, each error keeps a component with distribution $`D_{3.2}`$, analogously to Hint-MLWE ([Kim, Lee, Seo and Song, 2023](https://eprint.iacr.org/2023/623)). Hardness for a ternary secret with $`\Pr[0] = 1/2`$ follows from hardness for a uniform binary one. Such a secret is the difference of two uniform binary secrets, of which the reduction can sample the second.<sup>proof; the earlier steps are in the proofs of [signing](../proofs/graupel.md) and [key generation](../proofs/graupel-keygen.md)</sup> We are not aware of any reduction from a standard distribution to the sparse secret at these sizes.

### Comparison with published estimates

The modulus at degree 61,440 is bounded by the following estimates.<sup>[estimated](../code/calc/margins/rings.py)</sup>

1. In the [security guidelines](https://eprint.iacr.org/2024/463), the 192-bit column (Table 5.2 of the journal version, uniform ternary secrets) permits 1,199 bits at degree 65,536, or 1,124 bits after scaling. The column uses the estimator's MATZOV model; in the core-SVP model, which counts a single sieve call, it amounts to roughly 161 bits.
2. With ML-DSA-65's block size of 624, the modulus may reach 1,027 bits for the sparse secret and 1,028 for a uniform ternary one.
3. Under the prediction of [Ducas, Engelberts and de Perthuis](https://eprint.iacr.org/2025/1904) for module-lattice reduction over the best subfield, which has conductor 35 (7 for $`\mathsf{ok}`$), the same block size permits about 960 bits. This prediction is heuristic. It covers only the slope and is stated for the canonical embedding. Its authors expect the gain to hold for other norms when the rank is large.

According to these figures, the modulus is limited more by the odd factors of the conductor than by the sparse secret. The hybrid attacks evaluated by the estimator gain under one bit at density 1/16. For sparse secrets the guidelines provide no parameter sets, as some attacks on such secrets are missing from the estimator (section 2.3.1). [Hou and Jiang, 2026](https://eprint.iacr.org/2026/366), on power-of-two rings, and [Bi et al., 2026](https://eprint.iacr.org/2026/1060) improve hybrid attacks on FHE keys of Hamming weight up to a few hundred; no table of theirs for such keys goes above weight 384, and our key has about 3,840 nonzero coefficients. Power-of-two rings have no subfield of odd conductor. Modulo 769, $`X^{65536} + 1`$ does factor, but its factors have degree 512, leaving too few slots.

Our rings are not covered by any published table. Parameters in the [homomorphic encryption standard](https://eprint.iacr.org/2019/939) are given only for power-of-two rings. For other rings, the standard cautions that independent coefficients in the polynomial basis "may be insecure". In its first method, for conductor $`m`$, a polynomial modulo $`X^{m/2} + 1`$ has its coefficients sampled at width $`3.2\sqrt{m}`$ and is then reduced. The resulting error is spherical in the canonical embedding (section 2.1.5). Graupel's errors, by contrast, have coefficients that are independent in the tensor basis. In the embedding, the narrowest direction sits 3.60 bits below the geometric mean.<sup>[computed](../code/calc/security/generator-rings.py)</sup> The Gram matrix for every odd prime $`p`$ dividing the conductor is $`pI - J`$, whose eigenvalues are 1 and $`p`$. Hence the gap is $`\tfrac{1}{2}\sum_{p \in \lbrace 5, 7, 11 \rbrace} \tfrac{p-2}{p-1}\log_2 p = 3.60`$ bits. The standard's second method multiplies a spherical error by a generator $`t`$ of the different ideal. For $`t = (m/2)/\prod_p(1 - \zeta_p)`$ ([Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293), section 2.5.4), the Gram matrix of our basis divided by $`t`$ has, up to scale, the eigenvalues $`4p\sin^2(k\pi/2p)`$ for $`0 \lt k \lt p`$ at each odd prime, with product $`p^p`$. The gap is then $`\sum_p\bigl(\tfrac{\log_2 p}{2(p-1)} - \log_2(2\sin\tfrac{\pi}{2p})\bigr) = 4.37`$ bits.<sup>[computed](../code/calc/terms/generator_rings.py)</sup> [Peikert, 2016](https://eprint.iacr.org/2016/351) traces the known weak instances of ring-LWE to errors that are much narrower than, and shaped differently from, those of the hardness theorems. In the tensor basis our rows are LWE samples with independent errors, so no nonzero integer combination of their coefficients has an error narrower than one coefficient's. No attack exploiting either gap is known to us. Table 1 lists the cost of the first method.

### Standard distributions

**Table 1.** Changes toward standard distributions.<sup>[estimated](../code/calc/margins/rings.py)</sup>

The figures are bits of cost for the primal attack on plain LWE, which ignores the cycle. The three models, in order, are the core-SVP model, the gate model, and the core-SVP model under the prediction for modules, taking the low end of that prediction's range, which is roughly one bit wide. For errors by the standard's method the estimate uses the geometric mean of their widths in the tensor basis, 5.2 and 2,300. Every modulus listed is one where the certified bounds met the signing thresholds in all of 18 to 30 blocks, across four to six tables of uniform rows, with prime sizes emulated in the certificate of the tree's engine ([runs](../code/prototypes/graupel-moduli/runs.txt)). If a row's figures belong to a different modulus, that modulus is stated in the row.

| Key | Modulus in bits | Core; gates; core for modules | Other cost |
|-|-|-|-|
| $`\mathsf{sk}`$ as specified | 928.6 | 209; 238; 191 | |
| a smaller fifth special prime at levels 19 and up | 918.7 | 212; 241; 194 | four derivations move up one level, two derived keys take bounds up to 93,922 for 84,400, and the last stage needs a Frobenius key derived at level 12 |
| errors by the standard's method, at width 3.2 | 928.6 | 209; 238; 191 | norms of errors grow 2.8 times, and key generation's masks on them 5.3 times by the bound that the proof of key generation uses (3.7 at the usual norm of the projection); tested bounds 4.3 times |
| errors at the standard's width | 949 | 206; 234; 188 | norms grow 1,256 times and tested bounds about 1,930 times; four derivations move up one level, and derived keys take bounds up to 108,586 for 84,400<sup>[computed](../code/calc/graupel/rings_moduli.py)</sup> |
| $`\Pr[0] = 1/2`$ | 962; 30 of 30 blocks pass | 201; 230; 184 at 955.5 | fewer gates in key generation, whose proof needs new constants |
| uniform ternary | 967; 30 of 30 blocks pass | 200; 229; 183 at 959.4 | new constants |
| uniform ternary at the standard's width | 980 | 197; 226; 180 | both |
| Gaussian, 3.19 | 1,024; 30 of 30 blocks pass | 186; 216; 170 at 1,015 | no cheap sampler in MPC |
| $`\mathsf{ok}`$, degree 15,360 | 226.4 | 216; 243; 205 | |
| ML-DSA-65 | | 182; 206 | |
| ML-KEM-768 | | 182; 205 | |

Counting other attacks brings the ML-DSA-65 row down to 181 and 204, the ML-KEM-768 row down to 174 and 196, and Graupel's rows down by roughly one bit ([margins](margins.md)). Both long-lived keys, as specified, stay above ML-DSA-65, even when the comparison uses their third figure. Making the ternary $`\mathsf{sk}`$ denser adds noise. With the two densities, blocks pass at 955.5 and 959.4 bits when the top keys use the spare bits in their special primes, and at 962 and 967 when they leave them unused, as the specified modulus chain does at 928.6 ([runs](../code/prototypes/graupel-moduli/README.md)). At the first two moduli, the ones whose figures Table 1 gives, the denser secret loses 7 to 8.5 bits, most of the margin measured by the third figure. Measured that way, the fully standard form falls one to two bits below ML-DSA-65's 182. The MPC engine's lattice instances cost 325 bits or more in the core-SVP model ([margins](margins.md#instances), Table 14, the rows of unaided Moulin), before [a factor 2<sup>12</sup>](../proofs/graupel-keygen.md) is applied for their number in each key generation that is started.

## Smudging noise

Opened values include the errors of their ciphertexts, and honest parties each add a Gaussian. At the lock, the Gaussian has width 4.25 and [the error bound](../code/calc/graupel/proof-numbers.py) is $`2^{-43.63}`$ in the same units, a ratio of $`2^{45.7}`$. For $`2^{74}`$ values, noise with errors at this bound and noise without them are at a statistical distance of approximately $`2^{-10}`$ from each other, which is too large. The usual flooding argument ([Boneh et al., 2018](https://eprint.iacr.org/2017/956), Lemma 3.2) adds up the ratio of error to noise value by value and ends in a vacuous bound. The proof replaces it with a Rényi divergence step of order 4,096, whose divergence for the openings as a whole is $`2^{-5.42}`$ nat.<sup>[computed](../code/calc/graupel/proof-numbers.py)</sup> [Agrawal, Stehlé and Yadav](https://eprint.iacr.org/2022/634) apply the same technique to threshold signatures. The step bounds one probability, that of a forgery. It comes before the lattice game hops of signing, whose reductions can all check whether that event has occurred. The terms for the PRF and for the MPC engine are not under the Rényi power. Thus the step can do without both the transform of [Boudgoust and Scholl](https://eprint.iacr.org/2023/016) and the argument of [Chowdhury et al.](https://eprint.iacr.org/2022/1625) from public sampleability, a property that [Bai et al.](https://eprint.iacr.org/2015/483) state explicitly (section 4.1).

None of the published attacks on threshold decryption applies here.<sup>sketch</sup>

- [Passelègue and Stehlé](https://eprint.iacr.org/2024/1984) attack key-dependent noise by choosing both plaintexts and circuits. The circuit here is fixed, and the bound on the shift holds for arbitrary dependence on the keys.
- The decryption-failure attacks of [Checri et al.](https://eprint.iacr.org/2024/116) and [Cheon et al.](https://eprint.iacr.org/2024/127) hinge on failures that vary with the key. Blocks are refused on public values only, and whether decoding fails is determined by the opened sum, which the Rényi step accounts for.
- For chosen values, the bound is evaluated at the worst challenge, the worst matrix of the lock, and rows whose adversarial errors reach their tested norm. Lagrange weights operate modulo the ciphertext modulus and contribute no noise. The noise from one honest party is enough for any set of signers.
- An average-case bound would not be enough, as the coordinator can discard blocks after evaluating them and corrupt parties can align their errors.

When the error bound is exceeded, the loss starts out small, so long as plaintexts keep decrypting correctly. If the final error were $`2^2`$, $`2^4`$, $`2^6`$ or $`2^8`$ times the bound, the best order would be approximately 1,200, 300, 76 and 19, in that order, with losses of 0.32, 1.26, 5.04 and 19.97 bits on lattice terms around $`2^{-192}`$.<sup>[computed](../code/calc/security/generator-rings.py)</sup> These losses are for the Rényi term of the lock only. The step leans on [the code that certifies the noise](../code/graupel/fhe/src/noise.rs), floating-point arithmetic included, and on tail bounds of $`2^{-130.9}`$ on the norms of the keys.<sup>[Lean](../lean/Graupel/Witness/Correct.lean#L46 "Graupel.Evaluator.fine_rare")</sup>

## Open problem

The circular-security assumption at $`\mathsf{sk}`$ is open. We know no reduction for it, and none for the case of the square only or of the automorphisms only.
