# Rime: proofs for the variants

This file proves the following properties of the Rime variants: the ML-DSA-87 constants (Theorem V1), Gaussian pieces (Theorem V2), keys from seeds and share repair (Lemma S1, Theorem V3), estimates of the share (Lemmas E1 to E5, Theorem V4), why masks rule out identifiable abort (Proposition V5), unforgeability and names in the open form (Theorems V6 and V7), the schedule for two signers (Proposition V8), the shortest linear sharing (Theorem B1), the minimum cost of an excuse in the clear (Theorem B2), a bound on several challenges for one nonce and a form that attains it (Propositions B3 and B4), and renewal for committees fixed at key generation (Theorem P1). Read [the main proof](rime.md) before this file. Each variant modifies a few games of that proof. [The specification of variants](../specs/rime-variants.md) lists their steps. Section 10 of this file defines renewal, and section 11 describes what Lean covers. The Glaze proofs ([glaze-variants.md](glaze-variants.md), [glaze-joined.md](glaze-joined.md), [glaze-groups.md](glaze-groups.md), [glaze-group-keys.md](glaze-group-keys.md), [glaze-committees.md](glaze-committees.md), [glaze-block-keys.md](glaze-block-keys.md) and [glaze-narrower-key.md](glaze-narrower-key.md)), [adaptive-rime.md](adaptive-rime.md), [the quantum proof](rime-quantum.md) and [the lower bounds](lower-bounds/README.md) build on these results. We use the model, notation, games and Lemmas 1 to 12 of the main proof. Each letter is scoped to the section that defines it.

## 1. Scope and claims

Unless a section says otherwise, all claims are for a classical adversary. They assume up to $`T - 1`$ corrupt parties chosen before the run begins, dealerless key generation, an untrusted coordinator, concurrent sessions and $`Q_s = 2^{64}`$. For quantum queries, [another file](rime-quantum.md) sorts out which of them hold. Besides the assumptions of the main proof on identity signatures, ML-KEM-1024 and $`F`$, the theorems end at these:
- MLWE at the distribution of a piece, which section 5 in turn reduces to grid MLWE or to MLWE with continuous errors;
- SelfTargetMSIS at the stock parameters of the verifier's set, and MSIS for the strong form;
- for repair, IND-CCA of ML-KEM-1024 at many decapsulations, with a premise on helpers (section 4);
- for the open form, unforgeability of session keys and PRF′ (section 6), and MSIS and two measured rates for names (section 7).

All forms share one weak win: no honest party approved the forged message. The second notion, which varies with the form, says which challenge inputs count as given away. With Gaussian pieces an input is given once each honest signer has responded. With keys from seeds, repair and estimates, it is given once all of them have set the input's flag. In the open form it is given once all of them have bound the session. On ML-DSA-87, and under the schedule for two signers, the notion is the one of whichever form is run.

Under the second notion the flip puts its factor $`M/(M-1)`$ into the bounds. This factor reaches 3.5 on ML-DSA-87 (Theorem V1), 6.7 in suite 6 (Theorem V2) and 4 with estimates (Theorem V4). With estimates, suite 7 brings in the factor $`1 + 2^{-15}`$, which continuous errors multiply by $`1 + 2^{-14}`$. At an advantage of $`2^{-192}`$ the rows of suite 8 lose 11 to 12.1 bits. The grid loses at most 2.04 bits beyond that, or 0.04 with the cheaper step of section 5. At $`N = T`$ Gaussian pieces divide the lattice terms by $`p_{\rm pass}`$ (section 3).

Theorem 3 of the main proof, which handles adaptive corruption, treats the static bound as a black box. Hence it applies to the forgery bounds of sections 2 to 6 and 8, and to repair if a new device serves one place only (section 4). The factor for renewal is given in section 10.

## 2. The ML-DSA-87 parameter set

**Assumptions.** MLWE of shape (8, 7) at the distribution of a piece, and SelfTargetMSIS and MSIS of ML-DSA-87. SelfTargetMSIS has the verifier's two hash calls, and [the step to the published form](ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard) with one oracle costs a classical solver with $`Q`$ calls $`(Q + 2)^22^{-512} + (Q + 3)2^{-331}`$ more, which the bounds here leave out.

**Theorem V1.** The theorems of the main proof hold with the constants of Table 1.

*Proof.* No step reads the shape of $`\mathbf{A}`$ but through these constants and the guess in step 7 of the proof of Theorem 5, where $`5^{-2048} \lt 2^{-4000}`$ takes the place of $`9^{-1536}`$. The inputs that Games 3 and 5 program keep their lengths of 202 and $`144 + 32N`$ bytes, which differ from 64 and 1,088. ∎

**Table 1.** Constants of the proof.<sup>[computed](../code/calc/rime/variant_constants.py)</sup>

| Constant | ML-DSA-65 | ML-DSA-87 | Source |
|-|-|-|-|
| $`\zeta V`$; a matrix that is not good | $`1183^2`$; $`2^{-219}`$ | $`941^2`$; $`2^{-290}`$ | computed |
| coefficients of a nonce; of a mask (Lemmas 3, 4) | 2,816; 1,280 | 3,840; 1,792 | FIPS 204 |
| exponent of Lemma 6 | 6,000 | 8,000 | computed |
| filter; chance of a pick | $`64^2`$; 0.9885 | $`78^2`$; 0.9872 | Lemma 9(b) |
| key check (Appendix B): $`\tau`$ and the two constants of its last test | 49, $`336^2`$, 4 | 60, 208,860, 5 | specification |
| $`\varepsilon_3/Q_a`$, for 2,330 failed trials | $`2^{-443}`$ | $`2^{-442}`$ | computed |
| challenges | $`2^{225.3}`$ | $`2^{257.0}`$ | FIPS 204 |
| bound of SelfTargetMSIS | 724,481 | 769,537 | $`2\gamma_2 + 1 + 2^{12}\tau`$ |
| bound of MSIS on the first part | 1,048,182 | 1,048,334 | $`2(\gamma_1 - \beta - 1)`$ |
| failure of Sample | $`2^{-120}`$ | $`2^{-119}`$ | computed |

**Cost on ML-DSA-87.** A stock ML-DSA-87 key has $`\eta = 2`$, not 4, and the variance of a coefficient accordingly falls from 6.67 to 2. $`\gamma_1`$ and $`\gamma_2`$ are as before. The dimension and $`\tau`$ are larger, and the nonce is slightly narrower. The net effect on the shift $`c\mathbf{s}^{(i)}`$, in units of the nonce's standard deviation, is a scaling by about 0.75, both on average and at its bound. $`\ln M`$ is scaled by 0.72 to 0.73. For up to five parties and $`a = 4096`$, $`\Lambda`$ does not exceed 1,634 in suite 3 or 808 in suite 4. Commitments grow by a third and responses by two fifths. Even so, from three signers upwards each signer sends fewer bytes than on ML-DSA-65. At 3 of 5 a signer sends 190 kB (267 kB on ML-DSA-65) in the masked form. With accept bits first, where an announced attempt counts as signed, a signer at 3 of 5 sends 53 kB (71 kB on ML-DSA-65).<sup>[computed](../code/calc/rime/rows.py)</sup>

**Larger groups.** The main proof holds for any $`T`$ and $`N`$ whose row meets the conditions of Lemmas 3, 4 and 10 and of Appendices B and C. The 26 rows of suites 2 and 4 above five parties, which send accept bits first so that an announced attempt counts as signed, meet them, with $`\Lambda \le 1{,}636`$ and the sampler inside its bound.<sup>[computed](../code/calc/rime/larger_groups.py)</sup> The figures that the main proof gives beside Theorem 1 are for up to five parties. On the larger rows $`\Lambda_{\rm s}`$ reaches 0.042, so the factor 1.51 becomes at most 1.56, and adaptive corruption costs up to 6.4 bits for each of the two wins.<sup>[proof](rime-carried.md#3-the-smaller-adaptive-factor)</sup> The rates of combining on these rows are fitted, not measured end to end, and Lean does not cover these rows.

## 3. Gaussian pieces

**Assumptions.** MLWE with a discrete Gaussian secret at the variances of a piece. These are 54.1 to 64.0 and 2.15 to 2.34 in suite 5, and 1.02 to 2.02 and 0.44 in suite 6. This is not ML-DSA's own instance. No reduction from that instance is known, since the second part is narrower.

Suites 6 and 8 trade the margin that ML-DSA-87 leaves for a saving in bytes. Their hidden piece is narrower than a stock ML-DSA-87 key (in suite 8, conditioned on the estimates). The key is therefore weaker than a relying party would infer from its format: by classical core-SVP a narrow piece costs 230.1 bits and a piece on the grid 229.2, against 250.6 for a stock key.<sup>[estimated](../security/margins.md#instances)</sup>

**Theorem V2.** The theorems of the main proof hold for suites 5 and 6, with $`p_{\rm pass} \lt 1`$ at $`N = T`$, and with $`2^{-1490}`$ in place of $`2^{-4000}`$ in Theorem 5.

The main proof takes any distribution of pieces, counts the hidden piece among the outputs of Sample (Lemma 4), and pays for the redraw in the last step of Lemma 1. The figures of its Appendix C on the sampler hold at all variances of suites 5 to 9, and e stays under the $`2^{58}`$ that Lemma 4 needs.<sup>computed for the sampler in [suite 5](../code/calc/rime/sampler.py) and [suites 6 to 9](../code/calc/rime/variant_sampler.py), and for e in [suites 5 to 8](../code/calc/rime/variant_constants.py) and [suite 9](../code/calc/rime/open_names.py)</sup> Suite 6 takes the constants of Table 1. The rate $`p_{\rm pass}`$ is 0.83 or more in suite 5 and 0.76 or more in suite 6.<sup>[measured](../code/calc/rime/variant_rates.py)</sup> In suite 5, $`\Lambda \le 1642`$ at $`a = 4096`$, which with $`1/p_{\rm pass}`$ gives the factors 1.8 on MLWE and 6.3 on SelfTargetMSIS for the released win. In suite 6, $`\Lambda \le 504`$ at $`a = 256`$, and at the best order the Rényi step loses 2.5 to 3.4 bits at an advantage of $`2^{-192}`$.<sup>[computed](../code/calc/rime/variant_constants.py)</sup>

## 4. Keys from seeds, and repair

**Assumptions.** Those of the main proof. Repair reads IND-CCA at many decapsulations, and adds a premise on helpers.

**Lemma S1 (keys from seeds).** Let $`N \gt T`$, and let $`\mathcal{U}_C`$ be the sets $`U`$ of $`T-1`$ parties that contain $`C`$. (a) All holders of a set in $`\mathcal{U}_C`$ are honest. (b) Any two honest parties $`i, l`$, also $`i = l`$, both hold some set in $`\mathcal{U}_C`$. (c) No private message from or to a corrupt party carries the seed of such a set. (d) Lemma 1 holds with the same terms.

*Proof.* (a) and (c) follow since a holder lies outside $`U \supseteq C`$. (b) The $`N - 2 \ge T - 1`$ parties other than $`i`$ and $`l`$ include $`C`$, so $`T - 1`$ of them that contain $`C`$ form a set that both hold. (d) In Appendix A of the main proof, let the seeds of $`\mathcal{U}_C`$ take the place of the roots, of the outputs of give and of the one hidden seed. A query is bad if it equals an honest input under piece/key, pair or dkg/deal that holds such a seed, unless it is the protocol's own call on an honest copy of that seed. A query names its place, so it meets at most $`Q_{\rm run}`$ such inputs, each with probability $`2^{-256}`$. Add the seed identifiers to B1. The abort on entries of round 3 now covers honest dealers alone, whose entry holds 64 new bytes of the image pad. All honest runs then hold one list of identifiers, and (V8) tests each seed before a key is derived, so both ends of a pair hash one input. By (b) this input holds a hidden seed, and it names the pair. So the keys are independent uniform strings that enter $`F`$ alone. ∎

The rest of the main proof reads key generation only through Lemma 1 and through parts that keys from seeds leave unchanged: steps 3 and 4 of Appendix A, the lengths of programmed inputs and the locks. So Theorems 1 to 4 hold for suites 11 and 12 as they do for suites 2 and 4. Theorem 5, on cloned runs of key generation, holds for keys from seeds too, with the premises of repair read over all gids on the description ([Theorem D](resets-rime.md#5-keys-from-seeds)).<sup>proof</sup>

[The proof against quantum queries](rime-quantum.md#6-keys-from-seeds-and-repair) exploits the 96-byte digest of a coin. A reduction may answer queries under this prefix with a 64-byte value $`x`$, a random function of the input, followed by the coin XORed with a random function of $`x`$. Barring collisions of $`x`$, these answers form a random oracle, and the reduction extracts corrupt coins from their digests without observing queries. The technique is due to [Unruh, 2015](https://eprint.iacr.org/2014/587), and [Alamati, Maram and Masny](https://eprint.iacr.org/2023/1126) and [Lai et al.](https://eprint.iacr.org/2024/1574) put it to the same use.

**The model of repair.** The adversary may also call Request and Restore on new honest seeds and Help on any share, with any inputs (Request aborts on data that Check refuses). A new device serves one place. A party acts through all its devices, and it is honest only if all of them are. That a new device serves one place is a premise, which section 4 of the specification states as a duty. Under adaptive corruption it lets the reduction of Theorem 3 know at its first step whether it runs this device. The new premise, which no party can test, is this: for an honest $`p`$, check (V19) passes at an honest helper only for a key that Request gave on an honest device for this gid and $`p`$. Let $`Q_r`$ bound the calls of the three steps, and let $`Q_k`$ be the number of requested keys times the largest number of devices that help for one key, where a device counts once for each place that it serves.

**Theorem V3.** For an honest $`p`$, and outside the events priced in (c): (a) Restore fails or boxes the seeds that $`p`$ certified. (b) On recovery data that Check accepts, with the gid of Request, it passes on any $`N`$ messages or fewer that include those of $`T`$ different honest parties for $`p`$ and the key of Request. (c) The bounds on forgery hold with $`\varepsilon_{\rm once}`$ raised by

```math
Q_k \big( \mathsf{Adv}_{\rm CCA'} + 2^{-174} + Q_h 2^{-256} \big) + Q_h Q_r 2^{-256} + Q_h (N Q_k + 2)\, 2^{-512},
```

where CCA′ is IND-CCA of ML-KEM-1024 at up to $`N Q_r`$ decapsulations, and $`2^{-174}`$ bounds its failure rate.

*Proof.* (a) An identifier has one seed, and Load repeats the calls that passed at the certification. (b) A set $`U`$ that misses $`p`$ has $`T - 1`$ parties, so it misses one of $`T`$ helpers. (c) A message to a corrupt $`p`$ holds only sets that miss $`p`$, so none of $`\mathcal{U}_C`$. For an honest $`p`$, add the prefix repair to the hashes of an honest seed in B5, and abort at four more events. A query holds a new honest seed ($`Q_h Q_r 2^{-256}`$). A box opens that no step returned, which guesses a mac or its pad ($`2 Q_h 2^{-512}`$). A query under wrap holds the key of a ciphertext between honest parties. A query under pad holds one of the $`N`$ values of wrap that such a ciphertext gives, one for each sender that a message may name ($`Q_h N Q_k 2^{-512}`$). For the third event guess the key pair and the helping device, embed ek and the ciphertext, and send other ciphertexts to the oracle. Help draws no fresh bytes, so a repeated call adds no ciphertext, and Coins hash the helper, $`p`$ and ek, so other calls are independent. Now the wrapped seeds are uniform strings. A ciphertext that reaches Restore before its helper has sent it is read alike: for each honest sender that a message may name, draw the wrapped string first, and let the pad follow from the seeds that this sender certified. The game decides the test of a changed message without hidden seeds. Under the same sender and ciphertext such a seed passes exactly where its 32 bytes are unchanged. Elsewhere a pass makes the call of SeedId a bad query of Lemma S1. A repair makes no view and no gid, so $`Q_g`$ does not move. ∎

Restore performs many decapsulations under one key. [The quantum proof](rime-quantum.md#6-keys-from-seeds-and-repair) assumes IND-CCA directly for that number of decapsulations. Alternatively, following [Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2022/365), it could be bounded from three quantities:
- IND-CPA of the inner encryption scheme;
- the spread of its ciphertexts;
- the difficulty of finding, from the public key, a plaintext whose encryption causes a decryption failure.

**Wrong approvals.** Suppose a helper $`i`$ confirms the adversary's key for $`p`$. Then $`i`$ reveals all pieces that both it and $`p`$ hold, and with them their pair key. After that, the tags and gates of that key protect no copied signer. Represent each wrong approval by an edge $`ip`$ in a graph on the $`N - f`$ honest parties. The adversary does not have the sets $`U \supseteq C`$. It gets a set $`U`$ once some edge misses $`U`$, so it has the key once the graph has no vertex cover of $`T - 1 - f`$ vertices. For 3 of 5 it needs 4, 2 and 1 wrong approvals at $`f = 0, 1, 2`$,<sup>[measured](../code/calc/security/attacks-rime-repair.py)</sup> and for 4 of 5 it needs 10, 6, 3 and 1.<sup>[computed](../code/calc/rime/variant_figures.py)</sup> Against $`T - 1`$ corrupt parties one wrong approval is enough. The same is true of all repairs where any $`T`$ helpers rebuild a share. The Shamir-share repair of [Laing and Stinson, 2017](https://eprint.iacr.org/2017/1155) assumes secure channels to the true owner (section 4.1). A repair revokes nothing, since the old device keeps its share. Any $`N - T`$ parties that refuse can block a repair. Handing a share to a new owner needs a record, shared by all helpers, of everyone who ever held it or was approved for it.

## 5. Estimates of the share

A signer need not use rejection to hide anything that the proof gives the adversary. The proof hands the adversary every estimate, so a signer may subtract any function of its estimates from its share and hide only the residual. In return the hidden piece must remain wide *given* the estimates, and pieces are drawn with a larger width to allow for this.

Table 2 counts the squared length of what is hidden, in units of one piece at the width that MLWE sees. No choice gets below 1: for $`U = S \setminus \lbrace i \rbrace`$ signer $`i`$ carries $`\mathbf{s}_U`$ whole, and given everything else that piece keeps this width.

**Table 2.** Suite 7. The last three rows serve Lemma E2.<sup>[computed](../code/calc/rime/variant_figures.py)</sup>

| $`T`$ of $`N`$ | 3 of 5 | 4 of 5 | 4 of 7 | 5 of 7 | 5 of 9 | 6 of 9 | 7 of 10 |
|-|-|-|-|-|-|-|-|
| share under the even split | 2.11 | 1.75 | 4.31 | 3.67 | 10.04 | 8.71 | 11.75 |
| residual | 1.50 | 1.42 | 1.71 | 1.66 | 1.96 | 1.87 | 1.94 |
| least possible (Theorem B1) | 1.36 | 1.28 | 1.52 | 1.48 | 1.66 | 1.64 | 1.67 |
| $`M`$ | 1.645 | 1.721 | 1.814 | 1.920 | 2.034 | 2.139 | 2.259 |
| $`\sigma_{\rm gap}`$, first part | 0.242 | 0.242 | 0.117 | 0.156 | 0.066 | 0.114 | 0.087 |
| $`\sigma_{\rm gap}`$, second part | 0.060 | 0.061 | 0.031 | 0.039 | 0.031 | 0.031 | 0.031 |
| $`\log_2 \Lambda_{\rm grid}`$ | −15.8 | −15.8 | −16.9 | −15.9 | −17.1 | −17.0 | −17.1 |

**Assumption (grid MLWE).** Fix a width $`\sigma_0`$ for each part. Draw $`\mathbf{A}`$ uniform, and a stacked vector $`\bar{\mathbf{x}}`$ whose coefficients are discrete Gaussians of width $`\sigma_0`$ on the grid $`\frac{1}{64}\mathbb{Z}`$. Split it into its integer part $`\lfloor \bar{\mathbf{x}} \rfloor`$ and its fraction $`\bar{\mathbf{x}}_{\rm fr}`$. The problem is to tell $`(\mathbf{A}, \bar{\mathbf{x}}_{\rm fr}, \bar{\mathbf{A}} \lfloor \bar{\mathbf{x}} \rfloor)`$ from the same with a uniform last entry. In words, this is MLWE whose integer secret is Gaussian around known, random, fractional centres. The widths are (7.17, 1.470) in suite 7, (7.26, 1.480) at 6 of 9, and about (1.01, 0.66) in suite 8.

**Theorem V4.** Theorems 1 to 4 hold for suites 7 and 8 in the reading of Corollary 2, with the constants of Table 1 in suite 8, with $`\varepsilon_{\rm once}`$ raised as in Theorem V3 (c), with at most ten more vectors in $`\Lambda_{\rm s}`$ and with

```math
\varepsilon_{\rm core} = \varepsilon_2 + e^{\Lambda/a} \Big( e_{\rm s}^{(T+2)Q_a}\, e^{\Lambda_{\rm grid}} \big( \mathsf{Adv}_{\rm grid} + \varepsilon_3 + Y + 2^{-304} \big) \Big)^{1 - 1/a_0} .
```

In suite 7, $`\Lambda_{\rm grid} \le 2^{-15.8}`$ and $`\Lambda \le 1635`$ at $`a = 4096`$, and $`\Lambda_{\rm s}`$ reaches 0.027 at 7 of 10. So the factors are at most 1.54 on grid MLWE and 3.9 on SelfTargetMSIS. In suite 8, $`e^{\Lambda_{\rm grid}} \le 2^{2.04}`$ and $`\Lambda \le 78`$ at $`a = 24`$. These rows are sized for small orders, and the Rényi step loses 11 to 12.1 bits at the best one, at an advantage of $`2^{-192}`$.<sup>[computed](../code/calc/rime/variant_constants.py)</sup>

The proof works on one coefficient at a time. Write $`\varphi_{\sigma^2}`$ for the normal density of variance $`\sigma^2`$, and put $`\vartheta(\sigma^2) = 2\sum_{x \ge 1} e^{-2\pi^2 \sigma^2 x^2}`$. By Poisson summation the sum of a shifted $`\varphi_{\sigma^2}`$ over the integers lies in $`1 \pm \vartheta(\sigma^2)`$, and it is at least 1 with no shift.

The $`N - T + 1`$ holders of $`U^\ast`$ are honest. The estimates that contain $`\mathbf{s}_\ast`$ are those of their pairs and their own. Strip the known pieces from each. This leaves *bare estimates* $`\hat{g}_m = \iota s + e_m`$, where $`\iota`$ is 1 in the first part and 4 in the second, and the noise $`e_m`$ has variance $`\sigma_m^2`$.

**Lemma E1 (the piece given the estimates).** From Game 6 on, the noises $`e_m`$ are exact, and independent of each other, of $`\mathbf{s}_\ast`$ and of $`\mathbf{A}`$. Given the bare estimates, a coefficient of $`\mathbf{s}_\ast`$ with prior variance $`\sigma_p^2`$ is a discrete Gaussian on $`\mathbb{Z}`$ with variance $`\sigma_\ast^2`$ and centre $`s_{\rm c}`$:

```math
\frac{1}{\sigma_\ast^2} = \frac{1}{\sigma_p^2} + \sum_m \frac{\iota^2}{\sigma_m^2}, \qquad s_{\rm c} = \sum_m \varrho_m\, \hat{g}_m, \qquad \varrho_m = \frac{\iota\, \sigma_\ast^2}{\sigma_m^2} .
```

*Proof.* By Lemma S1 each noise comes from its own random function, at a purpose and label that every Load reads alike. No message of key generation reads an estimate. Complete the square. ∎

The distribution matches that of [Hint-MLWE](https://eprint.iacr.org/2023/623). The Hint-MLWE reduction begins with an integer secret of smaller width and adds a Gaussian around $`s_{\rm c}`$. As printed, its Theorem 1 allows the integer secret at most half of the variance. A tighter use of the same step has one condition, that the added Gaussian smooth the integers, as in Lemma E5. For a factor under 2 this still uses up a variance of 0.7 out of 2.16 in the second part. The instance at which the proof ends becomes narrower as a result, and about four bits are lost.<sup>[estimated](../code/calc/rime/continuous_errors.py)</sup> The grid gets by with a much smaller gap, because $`s_{\rm c}`$ is itself spread evenly modulo 1.

**Lemma E2 (from the grid to the estimates).** Let $`\sigma_{\rm gap}^2 = \max(\max_m \varrho_m^2, 2^{-10})`$ and $`\sigma_0^2 = \sigma_\ast^2 - \sigma_{\rm gap}^2`$. There is a map from instances $`(\mathbf{A}, \bar{\mathbf{x}}_{\rm fr}, \mathbf{b})`$ to triples $`(\mathbf{A}, \hat{g}, \mathbf{t}_\ast)`$. On a real instance $`\mathbf{t}_\ast`$ is the image of some $`\mathbf{s}`$, and each mass of the true pair $`(\mathbf{s}_\ast, \hat{g})`$ is at most $`e^{\Lambda_{\rm grid}}`$ times that of $`(\mathbf{s}, \hat{g})`$. On a uniform instance $`\mathbf{t}_\ast`$ is uniform and independent of $`(\mathbf{A}, \hat{g})`$. Here $`e^{\Lambda_{\rm grid}}`$ is the product over all coefficients of

```math
\frac{\big(1 + \vartheta(64^2\sigma_0^2)\big)\, \mathcal{Z}_{\max}}{\big(1 - \vartheta(\sigma_\ast^2)\big)\big(1 - \vartheta(64^2 \sigma_0^2 \sigma_{\rm gap}^2/\sigma_\ast^2)\big)}, \qquad \mathcal{Z}_{\max} = \big(1 + \vartheta(\sigma_{\rm gap}^2 + \sigma_p^2 - \sigma_\ast^2)\big) \prod_m \big(1 + \vartheta(W_m)\big).
```

The index $`m`$ runs over the noises and then the piece, read as one more term with weight $`1 - \sigma_\ast^2/\sigma_p^2`$ and variance $`\sigma_p^2`$. Further $`V_0 = \sigma_{\rm gap}^2`$, $`V_m = V_{m-1} + \varrho_m^2 \sigma_m^2`$ and $`1/W_m = 1/\sigma_m^2 + \varrho_m^2/V_{m-1}`$.

*Proof.* For each coefficient draw $`\hat{g}`$ and an integer $`y`$ with weight $`\Pr[\hat{g}] \cdot \varphi_{\sigma_{\rm gap}^2}(y - x_{\rm fr} - s_{\rm c})`$, where $`\Pr[\hat{g}]`$ is the true mass, and call the total $`\mathcal{Z}(x_{\rm fr})`$. Output $`\mathbf{t}_\ast = \mathbf{b} + \bar{\mathbf{A}}\bar{\mathbf{y}}`$. The map reads $`\mathbf{b}`$ in this last step alone, which gives the uniform case. On a real instance put $`s = \lfloor x \rfloor + y`$ and $`y' = y - x_{\rm fr}`$, so that $`x = s - y'`$.

1. The mass of $`(s, \hat{g})`$ is $`\Pr[\hat{g}]`$ times the sum over $`y'`$ on the grid of $`\varphi_{\sigma_0^2}(s - y')\varphi_{\sigma_{\rm gap}^2}(y' - s_{\rm c})`$. Each term is divided by $`\mathcal{Z}`$ and by the normaliser of $`x`$, which is at most $`64(1 + \vartheta(64^2\sigma_0^2))`$.
2. The product of the two densities is $`\varphi_{\sigma_\ast^2}(s - s_{\rm c})`$ times a normal density in $`y'`$ of variance $`\sigma_0^2\sigma_{\rm gap}^2/\sigma_\ast^2`$. Its sum over the grid is at least 64 times the last factor of the denominator.
3. The centre $`s_{\rm c}`$ is a weighted sum of independent discrete Gaussians, the noises and the piece. For each of them, $`\varphi_{\sigma_m^2}(e)\varphi_{V_{m-1}}(x - \varrho_m e)`$ is $`\varphi_{V_m}(x)`$ times a normal density in $`e`$ of variance $`W_m`$. Summing out $`e`$ costs the factor $`1 + \vartheta(W_m)`$. The last sum, over $`y`$, has the variance $`\sigma_{\rm gap}^2 + \sigma_p^2 - \sigma_\ast^2`$. So $`\mathcal{Z} \le \mathcal{Z}_{\max}`$.
4. By Lemma E1 the true mass is at most $`\Pr[\hat{g}] \cdot \varphi_{\sigma_\ast^2}(s - s_{\rm c})/(1 - \vartheta(\sigma_\ast^2))`$. Divide. ∎

Take the largest weight first. Then $`W_1`$ is near 1 or more, since $`\sigma_{\rm gap} \ge \varrho_1`$, and every later $`W_m`$ is at least $`\sigma_\ast^2`$. In suite 7 the term $`\vartheta(W_1) \le 2^{-26}`$ leads. In suite 8 the second part has $`\sigma_\ast^2 = 0.44`$ and $`\vartheta(0.44) \approx 2^{-11.5}`$. This term enters twice, in the denominator and through the last $`W_m \approx \sigma_\ast^2`$, which gives the factor 4. The map samples by rejection: it draws the piece and the noises truly, and accepts with probability $`\sum_y \exp(-(y - x_{\rm fr} - s_{\rm c})^2/2\sigma_{\rm gap}^2)/1.3`$, which is 0.06 or more on average, for each fraction. With 4,096 trials, 448-bit coins and draws cut at 22 deviations it errs by at most $`2^{-307}`$.<sup>[computed](../code/calc/rime/grid_map.py)</sup>

**A cheaper step in suite 8.** The map ties $`x_{\rm fr}`$ to $`-s_{\rm c}`$ within $`\sigma_{\rm gap}`$, so the two terms $`\vartheta(\sigma_\ast^2)`$, in the true normaliser and in $`\mathcal{Z}`$, cancel near the centre. The factor of Lemma E2 is reached only where $`s`$ lies 80 or more deviations away, and a Rényi step is far cheaper in suite 8. Let $`X`$ be the ratio of the true mass of $`(\mathbf{s}_\ast, \hat{g})`$ to the map's. Coefficients are independent under both, so $`\ln \mathbb{E}X^{a'-1}`$, under the true distribution, is a sum over coefficients. At $`a' = 2^{14}`$ exact masses give at most $`(a' - 1) 2^{-5.6}`$ in all, at each row of suite 8. All else in the game is drawn from this pair by the same code. Hölder's inequality then bounds the chance of a win before the step by $`(e^{2^{-5.6}} \mathrm{Pr}')^{1 - 2^{-14}}`$, where $`\mathrm{Pr}'`$ is the chance after it. At an advantage of $`2^{-192}`$ this costs 0.04 bit in place of 2.04.<sup>[computed](../code/calc/rime/grid_map.py)</sup>

**Lemma E3 (signing reads the residual).** Lemmas 8 to 12 hold with the residual, divided by $`L`$ and $`4L`$ in its two parts, in place of the share.

*Proof.* A failed draw of a noise, like a failed (V9), stops a certification, so step 7 of Appendix A moves both into the win at no cost. Lemma 9 reads only the vector that the key check took, and this vector is fixed before any commitment. The share less the residual is a function of the signer's estimates, and each estimate is a bare one plus known pieces, or holds no $`\mathbf{s}_\ast`$. So the residuals of $`S^\circ`$ sum to $`\mathbf{s}_\ast + \mathbf{s}''`$, with $`\mathbf{s}''`$ known from $`\hat{g}`$. In Lemma 11 the summed response has the weight $`\varphi_{h\Sigma}(\bar{\mathbf{z}} + c\mathbf{s}'')`$, and Lemma 3 holds at every real centre. Masks hide how the sum splits. After Game 11 only $`\mathbf{t}_\ast`$ and $`\hat{g}`$ read $`\mathbf{s}_\ast`$. Lemma E2 passes to the map's output at $`e^{\Lambda_{\rm grid}}`$, and grid MLWE makes $`\mathbf{t}_\ast`$ uniform. The solver for SelfTargetMSIS draws its own fractions and runs the map for $`\hat{g}`$. ∎

**Origin of grid MLWE.** Grid MLWE is, up to rounding, the normal form of *MLWE with continuous errors* at two widths. In that problem the secret $`\mathbf{x} \in R_q^\ell`$ is uniform. Each sample has the form $`(\mathbf{a}, \langle \mathbf{a}, \mathbf{x} \rangle + e \bmod q)`$, where $`e`$ has real, normally distributed coefficients. Samples on the other side have the form $`(\mathbf{a}, u + e \bmod q)`$, with $`u \in R_q`$ uniform and an error $`e`$ drawn from the same distribution, so the two sides show the same fractions. An instance consists of $`\ell + k`$ samples. The first $`\ell`$ have the variance $`\sigma_0^2 - 2^{-10}`$ of the first part, and the remaining $`k`$ have the variance $`\sigma_0^2 - 2^{-10}`$ of the second part. The distinguishing advantage is written $`\mathsf{Adv}_{\rm cont}`$.

**Lemma E4.** $`\mathsf{Adv}_{\rm grid} \le (1 + 2^{-14})\mathsf{Adv}_{\rm cont} + 2^{-99}`$. So Theorem V4 holds with the right side in place of $`\mathsf{Adv}_{\rm grid}`$.<sup>proof; the inequality in Lean, for absolute advantages and a reduction that reads exact reals, at the sizes of [ML-DSA-65](../lean/Glaze/Game/Proof/Decision.lean "Glaze.Game.Decision.Link") and of [ML-DSA-87](../lean/Ml87/Glaze/Game/Statement/Decision.lean)</sup>

*Proof.* Write the samples as $`(\mathbf{A}_0, \mathbf{b}_0)`$ and $`(\mathbf{A}_1, \mathbf{b}_1)`$. The ring splits into 256 fields, so $`\mathbf{A}_0`$ is singular with probability at most $`256/(q-1) \lt 2^{-14.9}`$, and the reduction then gives up in both cases. Else $`\mathbf{A} = -\mathbf{A}_1\mathbf{A}_0^{-1}`$ is uniform. Round each coefficient of $`\mathbf{b}_0`$ and $`\mathbf{b}_1`$ to the grid, by a discrete Gaussian of variance $`2^{-10}`$ around it. In units of the grid this variance is 4, so a real error becomes a grid value whose masses lie within $`1 \pm 2\vartheta(4)`$ of those at variance $`\sigma_0^2`$, where $`\vartheta(4) \lt 2^{-112.9}`$. Output $`\mathbf{A}`$, the fractions, and $`\lfloor \mathbf{b}_1 \rfloor + \mathbf{A}\lfloor \mathbf{b}_0 \rfloor`$. The rounding commutes with integer shifts, so on both sides the fractions are those of the rounded errors. On real samples the secret cancels, which leaves the image of the integer parts of these errors. On the other side the uniform integers in $`\mathbf{b}_1`$ make the last entry uniform and independent of the fractions. So each side of the output lies within $`2^{-100.5}`$ of the same side of grid MLWE, for up to 3,840 coefficients. Inputs to 200 binary places suffice. ∎

The same steps, read as ratios of masses, give a form with no additive term, if an exact draw counts as one step. A test that accepts the two sides of grid MLWE with the chances $`p`$ and $`p'`$ has $`p \le (1 + 2^{-14})(\mathsf{Adv}_{\rm cont} + p')`$. So Theorem V4 also holds with $`(1 + 2^{-14})(\mathsf{Adv}_{\rm cont} + \varepsilon_3 + Y + 2^{-304})`$ as its inner sum. Lean has this form of the link at the sizes of both sets.<sup>Lean, at [ML-DSA-65](../lean/Glaze/Game/Statement/Continuous.lean "gridLink") and at [ML-DSA-87](../lean/Ml87/Glaze/Game/Statement/Continuous.lean "gridLink")</sup>

**Relation to published problems.** This is how [Brakerski and Döttling](https://eprint.iacr.org/2020/119) state decisional LWE for errors on the torus (section 2.4). Here it is used over modules and at two widths. In normal form it becomes [MLWE with a rounded secret](whiteout.md#2-assumptions). That is MLWE with rounded Gaussian coefficients, whose fractions are also made public. Conditioned on its fraction, an integer coefficient is a discrete Gaussian around a known centre. Suppose the proof of Lemma E4 omits the step to the grid and takes the nearest integer where it took the floor. It then bounds the advantage against that form by $`(1 + 2^{-14})\mathsf{Adv}_{\rm cont}`$.

The problem here and [Definition 4.6 of Langlois and Stehlé](https://eprint.iacr.org/2012/090) part ways on one point. In theirs the other side is a uniform real value. The gap between the two advantages is at most the distance of the fractions from uniform. In their Theorem 4.7 the errors exceed the smoothing parameter of the integers, a regime in which this distance is negligible. At our widths it is not negligible. For $`n`$ coefficients of deviation $`\sigma`$ it is approximated by $`\sqrt{n/\pi}\,e^{-2\pi^2\sigma^2}`$, that is, $`2^{-57}`$ at 1.47 and $`2^{-8}`$ at 0.66.<sup>[computed](../code/calc/security/ladder-rows.py)</sup> A distinguisher that inspects the fractions gets this much advantage over uniform reals. A bound shaped like theirs would therefore be uninformative below these figures, whereas the same distinguisher has zero advantage on our form. Lemma E5 bounds a chance rather than an advantage. With it, any theorem that concludes at our form picks up a second endpoint, MLWE with integer errors.

**Lemma E5 (from integer errors).** In each part let $`\sigma^2`$ be the variance of the real errors, take $`\sigma'^2 \lt \sigma^2`$, put $`W = \sigma'^2(\sigma^2 - \sigma'^2)/\sigma^2`$, and let $`\vartheta(W) \lt 1`$. Let $`\mathsf{Adv}_{\rm int}`$ be the advantage against MLWE of the same shape with discrete Gaussian errors on $`\mathbb{Z}`$ of variance $`\sigma'^2`$. If a test accepts real samples with chance $`p`$ and the other side with chance $`p'`$, then $`p \le \kappa(\mathsf{Adv}_{\rm int} + p')`$, where $`\kappa`$ is the product of $`(1 + \vartheta(W))/(1 - \vartheta(W))`$ over all coefficients.<sup>proof; [Lean](../lean/Glaze/Game/Statement/Integer.lean) has another form, in normal form and straight to the grid, on the eight rows of Glaze's Table 3 with $`T \lt N`$ and, in [its finer form](../lean/Glaze/Finer/Game/Statement/Integer.lean), on its seven rows for ML-DSA-65 with cells of 11 bits, at deviations 7.15 and 1.22 and the factor 2.15</sup>

*Proof.* Add a real normal of variance $`\sigma^2 - \sigma'^2`$ to each coefficient of the samples, and read a uniform value as a uniform value plus an integer error. An integer error plus this normal has at $`x`$ the density $`\varphi_{\sigma^2}(x)\sum_k\varphi_W(k - x\sigma'^2/\sigma^2)/(1 + \vartheta(\sigma'^2))`$, and the sum lies in $`1 \pm \vartheta(W)`$. Use the lower bound on real samples and the upper bound on the other side. There the ratio $`(1 + \vartheta(W))/(1 + \vartheta(\sigma'^2))`$ is at least 1, since $`W \le \sigma'^2`$, so it may multiply both terms. ∎

Apply the lemma to the reduction of a theorem, read as one test. A bound whose inner term is $`(1 + 2^{-14})(\mathsf{Adv}_{\rm cont} + Y')`$, where $`Y'`$ bounds the win on the other side, then also holds with $`\kappa(1 + 2^{-14})(\mathsf{Adv}_{\rm int} + Y')`$. The factor $`\kappa`$ stays under 2 from the integer widths (7.12, 1.21) to those of suite 7, from (7.15, 1.22) to Pingo's (7.2, 1.475), and from (6.98, 1.10) to the ramp's (7.04, 1.403).<sup>[computed](../code/calc/rime/continuous_errors.py)</sup> By the classical core-SVP method of the round-3 Dilithium specification, at the cheaper of the primal and the dual attack, these integer instances cost 3.8 (4.1 at 6 of 9), 3.8 and 5.0 bits less: grid MLWE in suite 7 costs 183.4 to 183.7 bits, and its integer instance at the widths (7.12, 1.21) costs 179.5.<sup>[estimated](../code/calc/rime/continuous_errors.py)</sup> Since $`W \le \sigma^2/4`$, the lemma gives nothing at the deviations 0.9 and 0.66 on eight rows, where $`\kappa`$ passes $`2^{200}`$ for every split that it admits. A Rényi step on the real side gives a better ending, in a last game whose solver draws the fractions of the added normal. At advantages from $`2^{-192}`$ to $`2^{-249}`$ it reaches 0.9 from the integer deviation 0.64 for 27 to 31 bits, against about 9 for the narrower instance, and it costs over 130 bits at 0.66.<sup>sketch; [computed](../code/calc/rime/continuous_errors.py)</sup> So at these two widths we count the problem as an assumption of its own, as we do grid MLWE.

These theorems close at an instance that is not the one in ML-DSA. Convolutions like these are all we have for reaching this instance from MLWE with integer errors, and they begin at narrower widths. Signatures are centred on $`c`$ times the estimated part, and a large set of them reveals the estimates; the proof permits this. Unidentified cheaters grow more expensive as the group gets larger. Take suite 7 with a coordinator that redraws the signer set at random whenever a session fails. With one such cheater, the mean number of sessions to a first message is 2.6 to 5.7. With $`N - T`$ of them it is 11 at 3 of 5 and 191 at 7 of 10.<sup>[computed](../code/calc/rime/spoilers.py)</sup>

## 6. The open form: unforgeability

**Masks and identifiable abort.** We fix two parties $`l, l'`$ and a coordinator outside that pair. Set $`\mathbf{x}`$ to $`(q-1)/2`$ in one coefficient and to zero in the rest. In world A, party $`l`$ adds $`\mathbf{x}`$ to its response in any session with $`l'`$, and in world B it is $`l'`$ that does so. Everything else runs honestly.

**Proposition V5.** For each efficient rule on the coordinator's view, the chances that it names $`l`$ in the two worlds differ by at most $`2(\varepsilon_{\rm once} + Q_g \varepsilon_{\rm run}) + \sqrt{n}\,2^{-57.5}`$, where $`n`$ bounds the mask vectors of the pair. At $`n = 2^{73}`$, which is 512 for each of $`2^{64}`$ sessions, the last term is $`2^{-21}`$.<sup>[computed](../code/calc/terms/rime_variants.py)</sup>

*Proof.* After Game 3, $`F`$ under the key of the pair is a random function, so its masks $`\mathbf{r}`$ on distinct labels are independent, and flags do not read them. Let $`l`$ add $`\mathbf{r}`$ and $`l'`$ subtract it. The view of world B at $`\mathbf{r} + \mathbf{x}`$ on each label is the view of world A at $`\mathbf{r}`$. The shift moves one coefficient, a 10-byte integer reduced mod $`q`$, whose masses lie within a factor $`1 + 2^{-57}`$ of each other. So a shifted vector has a Kullback–Leibler divergence of at most $`2^{-114}`$ from an unshifted one, these add over the $`n`$ vectors, and Pinsker's inequality gives the last term. ∎

In these sessions the sum leaves the range of $`\mathbf{z}`$ and they fail, even though $`l`$ is honest in world B. Any rule that spares honest parties therefore lets this cheater through, and the open form of Rime gets rid of the masks as a result. Like [Mithril](https://eprint.iacr.org/2026/013), it puts each piece entirely in one signer's hands. Like the work of [del Pino, Espitau, Niot and Prest](https://eprint.iacr.org/2025/871), it verifies responses against public images; [Hermine](https://eprint.iacr.org/2026/419) is a follow-up to that preprint.

**Assumptions.** We assume those of Theorem V2, plus two more. EUF′ denotes the problem EUF of the main proof for a single session key. PRF′ states that the blocks of $`F`$ on $`2^{76}`$ independent uniform key–label pairs are indistinguishable from uniform. If $`F`$ is modelled as a random oracle, an attack on PRF′ has to guess the 768 bits of some pair.

**Definition.** An *opened win* is a forgery whose challenge input is not the pick of a live attempt of a session bound by all its honest signers. Consequently an input is exposed only after every honest signer has approved the message and the signer set. This notion is weaker than the released win, because a signature on an attempt that an honest signer excused is not counted as a win.

**Theorem V6.** In suite 9, for the weak and the opened win, with EUF′ left out for the weak one,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + Q_g \Big( \varepsilon_{\rm run} + (N - f)\,\mathsf{Adv}_{\rm EUF'} + \frac{\varepsilon_1' + 2\,\mathsf{Adv}_{\rm PRF'} + \varepsilon_A + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}}{p_{\rm pass}} \Big).
```

Here $`\varepsilon_1' = Q_{\rm off} Q_h (2^{-382} + K' 2^{-510}) + Q_s T K' 2^{-241}`$ with $`K' = K + 4`$. The term $`\varepsilon_{\rm core}`$ is the one from Theorem 1, with $`e_{\rm s}^{2Q_a}`$ in place of $`e_{\rm s}^{(T+2)Q_a}`$, $`2^{-4557}`$ in place of $`2^{-6000}`$, and the smallest $`M`$ in the row. For $`a = 4096`$, every row has $`\Lambda \le 1598`$.<sup>[computed](../code/calc/rime/open_names.py)</sup> If two accepted signatures on the same challenge input also count as a win, the bound gains the term $`Q_g(Q_h 2^{-256} + \mathsf{Adv}_{\rm MSIS})`$, because the solver of Theorem 2 holds every secret and reads no signing step. The resulting notion is not strong unforgeability, since one session exposes up to $`K`$ inputs.

**The rule in real numbers.** Let $`\alpha = e^\theta`$ be the ratio of the accept test, $`\bar{\nu}^2 = 2\mathit{Qb}/Z`$ a public ceiling on $`\nu^2`$, and $`p_F = \mathit{Phi}/2^{64}`$ the forcing level, where Phi is the printed value times $`2^{48}`$. For a secret standard normal $`\mathsf{g}`$ put

```math
\tilde{\alpha} = \alpha\, \Xi, \qquad \Xi = \exp\big( -\tfrac12 (\bar{\nu}^2 - \nu^2) - \mathsf{g} \sqrt{\bar{\nu}^2 - \nu^2} \big), \qquad \mathbb{E}\, \Xi = 1 .
```

When the committed coin $`u`$ lies below $`p_F`$, the signer responds or abstains, and this case contributes $`\min(p_F, \tilde{\alpha})`$ to the probability of a response. For $`u \ge p_F`$ it responds or excuses itself. This case raises the probability to $`\alpha`$, or to $`\tilde{\alpha}`$ when $`\alpha \lt p_F`$, insofar as its mass $`1 - p_F`$ permits. Both choices are made by a private coin.

In the plain test the coin cannot be opened. A rejection there reveals $`u \ge \alpha`$, and $`\ln \alpha`$ has width $`\nu`$, which depends on the share. Here, by contrast, an excuse reveals only $`u \ge p_F`$. The blur $`\Xi`$ has the same purpose. Without it the abstention rate tracks $`\nu`$: at 2 of 3 it changes from 0.0024 to 0.0057 as $`\nu`$ goes from $`0.7\bar{\nu}`$ to $`\bar{\nu}`$.<sup>[computed](../code/calc/rime/variant_figures.py)</sup>

**Lemma O1 (the total).** For each nonce the chance to respond, over the coins and the blur, lies in $`[\min(1, \alpha) - 2^{-55}, \min(1, \alpha)]`$.

*Proof.* If $`\alpha \ge p_F`$, the total is $`\min(\alpha, 1 - p_F + \min(p_F, \tilde{\alpha}))`$, which is at most $`\min(1, \alpha)`$ and falls short of it by at most $`(p_F - \Xi)^+`$. If $`\alpha \lt p_F`$, the total is $`\min(1, \tilde{\alpha})`$, whose mean falls short of $`\alpha`$ by at most $`\mathbb{E}(p_F \Xi - 1)^+`$. Tilting the measure by $`\Xi`$ turns $`\Xi`$ into $`1/\Xi`$, so this equals $`\mathbb{E}(p_F - \Xi)^+`$. It grows with the width of $`\ln \Xi`$, which is at most $`\bar{\nu}`$, and is under $`2^{-55.4}`$ there.<sup>[computed](../code/calc/rime/variant_figures.py)</sup> The discrete $`\mathsf{g}`$ and the roundings add under $`2^{-59}`$ (Lemma N1 of [rime-names.md](rime-names.md)). ∎

**Lemma O2 (three fixed rates).** Let $`\mathbf{A}`$ be good, let the share pass the key check, and let $`(1 - \zeta)\bar{\nu}^2 \ge \nu_{\max}^2`$, as on each row. On each coset and for each $`c`$ that passes the filter, the outcome against a draw with the rates $`1/M`$, $`p_A`$ and $`1 - 1/M - p_A`$ costs at most $`2^{-75.2}`$, where $`p_A = \mathbb{E}(p_F - e^{-\bar{\nu}\mathsf{N} - \bar{\nu}^2/2}/M)^+`$. Given an excuse, $`u`$ is uniform on $`[p_F, 1)`$.

*Proof.* The rate of responses follows from Lemma O1 as in Lemma 8(b). For abstentions put $`x = \langle \bar{\mathbf{y}}, \mathbf{v} \rangle_\Sigma + \mathsf{g}\sqrt{\bar{\nu}^2 - \nu^2}`$, so that $`\ln\tilde{\alpha} = -x - \bar{\nu}^2/2 - \ln M`$. The joint density of $`(\bar{\mathbf{y}}, x)`$ is $`\varphi_{\bar{\nu}^2}(x)`$ times a normal density in $`\bar{\mathbf{y}}`$ with covariance $`\Sigma - \mathbf{v}\mathbf{v}^\top/\bar{\nu}^2 \succeq (1 - \nu^2/\bar{\nu}^2)\Sigma \succeq \zeta\Sigma`$. By Lemma 3(a), $`x`$ given the coset is within $`e_{\rm s}`$ of a centred normal of variance $`\bar{\nu}^2`$. The discrete $`\mathsf{g}`$ and the roundings move the rate by under $`2^{-59}`$. Taylor's bound of Lemma 8(b), summed over three outcomes, gives the cost. An excuse is the event $`u \ge p_F`$ together with an event that does not read $`u`$. ∎

Each row sets $`p_F`$ so that $`K p_A = 2^{-4}`$, and then $`p_F M`$ lies between 0.80 and 0.98.<sup>[computed](../code/calc/rime/variant_figures.py)</sup>

**Lemma O3 (one simulated signer).** In each $`S`$ the least party $`i_S`$ of $`S \setminus U^\ast`$ is honest and carries $`\mathbf{s}_\ast`$ whole, and no other share reads it. Call a state *hidden* if it belongs to $`i_S`$ for the $`S`$ of its Commit. When a hidden state binds a session, each other digest of the list has a known preimage or never gets one, and no other hidden state binds this session.

*Proof.* Commit names $`S`$, so the game knows the hidden states at Commit and runs all other states on real values. Take the digest at the place of some $`l \ne i_S`$. A preimage for this place is an input on $`(\mathit{gid}, l, S)`$. Either it lies in the log, which holds the calls of states that are not hidden, or it comes late (Lemma 4). The game never programs such an input later, since it programs the digest of a hidden state on $`(\mathit{gid}, i_{S'}, S')`$, which differs from $`(\mathit{gid}, l, S)`$. For the last claim, ssid fixes $`S`$, so a hidden state that binds it belongs to $`i_S`$ and finds its own digest at the place of $`i_S`$ (V13). Two states of $`i_S`$ have different seeds sd and so different digests, outside the aborts at equal seeds and at collisions. ∎

*Proof of Theorem V6.* Games 1 to 4 are those of the main proof without pair keys. Three things change.

1. *Session signatures.* Abort if an honest Sign on the guessed view passes (V20) on a session that some honest signer has not bound. This abort comes after step 5 of Appendix A and before the redraw, so its term is not divided by $`p_{\rm pass}`$. The abort at equal seeds in two offers, which change 2 prices, is made just before it. Handles and tokens are then distinct, so each rnd serves one signature. A session key signs only what its owner binds, so the abort costs $`(N - f)\mathsf{Adv}_{\rm EUF'}`$.
2. *Lazy seeds (Game 5).* Each Offer draws uniform digests and hashes them into hd. A state that is not hidden draws its seeds at Commit and programs them. A hidden state sends uniform cm and sw. At Reveal, where aud is known, it draws its pairs of key and label, programs the four audited seeds and the pad, and never programs a live nonce seed. At an excuse it programs the seed of the coin. These inputs have 212 bytes, not 48 or 832, so Lemma 12 does not meet them. A query under nonce-seed, coin-seed or commit names its place, so it can meet one 48-byte seed of each offer. With equal seeds in two offers this stays under $`Q_{\rm off} Q_h 2^{-382}`$. Any other query returns one of the $`2K'`$ digests of an offer, or its cm or handle, with probability under $`Q_{\rm off} Q_h K' 2^{-510}`$. Live pairs enter $`F`$ alone, so PRF′ makes their strings uniform. Commit decides on spare pairs whether a draw fails, and Reveal draws each pair given no failure, in two trials. Both fail with probability PRF′ plus $`Q_s T K' 2^{-241}`$. The two uses of PRF′ come before the aborts of Game 4, which their solvers could not test.
3. *One signer (Games 6 to 12).* Game 6 replaces at most $`Q_a`$ live nonces, $`Q_s`$ vectors of blurs and $`\mathbf{s}_\ast`$, which $`\Lambda_{\rm s}`$ covers. Call a session complete when its hidden state binds it. By Lemma O3 the sum less the pads is then the hi of this state plus a fixed vector mod $`2^B`$. Each coefficient wraps once or not at all, so an interval of HighBits holds at most $`2^{20} + 2`$ values, and Lemma 6 follows with $`2^{48}((2^{20} + 2)/q)^{1536} \lt 2^{-4557}`$. All challenge inputs of hidden states are therefore fresh. A live nonce is read in three steps: image, outcome, and the response itself. Lemma O2 prices the outcome. Lemma 8(c) prices the response, with $`d_0 = 2^{-55}`$ and one more term $`e^{2a\epsilon_{\rm clip}} a^2 d_0 \epsilon_{\rm clip}`$, since the rule may also fall short where $`\alpha \ge 1`$. Lemma 10 pays its mean with $`h = 1`$, and Lemma N2 of [rime-names.md](rime-names.md) sums the costs. No responses are summed, so Game 10 and its factor $`e_{\rm s}^{TQ_a}`$ drop. An ideal response $`\bar{\mathbf{z}}`$ lies on the coset of $`\mathbf{w} + c\mathbf{t}^{(i)}`$, and res is $`\mathbf{w}`$ less its decoded top bits less $`\mathbf{z}'`$. So Short and Spread read simulated values alone. For the flip, the opened win says that some honest signer never bound the session. So by change 1 no honest Sign on it passed (V20), and no outcome of $`i_S`$ has shown. Split the outcome into the accept bit and a second coin, and flip the bit. ∎

Lean proves bounds for these wins with its own terms, in exact form, including against quantum queries. In Lean an input is exposed only if, additionally, an honest Sign passed its checks. Identity and session keys are brought in through a game in which the forger names rnd.<sup>[Lean](../lean/Rime/Main.lean "Rime.openFormForgery")</sup>

## 7. The open form: names

**Model.** The coordinator is honest and keeps the rules of [the specification](../specs/rime-variants.md#6-the-open-form). Its channels authenticate every message and each carries the replies of one signer alone, while frames link each reply to the key, the step and the request. The adversary is classical. It reads the channels and replies last. $`F`$ is a random oracle. We require $`f \le \min(N - T, T - 1)`$, which gives every piece an honest holder. By a *batch* we mean the $`T`$ commitments requested for one signer set. Failures are counted in (c), and suspicions in (d), only when every honest signer approves the batch, keeps its states and replies in time. We measure two rates of the key and use them as hypotheses. The first is the rate $`p_c`$ at which honest responses combine. The second is a bound of $`2^{-13.1}`$ on the rate at which Spread fails on them.<sup>[measured](../code/calc/rime/long_keys.py)</sup>

**Theorem V7** (in brief; [rime-names.md](rime-names.md#1-model-and-theorem) has the full statement and the proof).

- (a) No honest party is convicted, except with probability $`Q_{\rm off}^2 2^{-385} + Q_h^2 2^{-512}`$.
- (b) Assume MSIS and consider a batch in which every signer sends a value at each step and every value passes the judge. An attempt whose nonces are derived from their seeds, which would sign under honest play, and at which no cheater has an excuse, either signs or contains a corrupt abstention.
- (c) For the six sizes with $`N \gt T`$, batches fail without naming a cheater at a rate of at most $`2^{-6.5}`$ to $`2^{-4.9}`$. The rate is at most $`2^{-6.2}`$ to $`2^{-4.2}`$ when batches that name an honest party are also included. Over $`n_b`$ batches the counts exceed $`n_b`$ times these rates by no more than $`3.8\sqrt{n_b}`$, except with probability $`2^{-40}`$ plus the terms of the theorem, outside which (d) and (e) hold too. One of these terms is the chance of a key with worse rates, estimated near $`Q_g 2^{-41}`$, or $`2^{-17}`$ at the $`Q_g = 2^{24}`$ of the main proof's figures.
- (d) Under honest play a signer is a suspect in at most $`2^{-10.8}`$ of its batches.
- (e) With $`T`$ honest parties that approve, keep their states and their channels, and reply before the coordinator's timer, a message takes at most 2.05, 3.10, 4.15, 2.07, 3.34 and 2.13 batches on average at 2 of 3, 2 of 4, 2 of 5, 3 of 4, 3 of 5 and 4 of 5. [ROAST](https://eprint.iacr.org/2022/550) ends surely within $`N - T + 1`$.

Here is the argument. Because the handle binds a cheater's seeds before the salt, its nonces are either honestly distributed or malformed, and audits detect malformed ones at a hypergeometric rate. The session identifier hashes aud. As a result its coins are fresh and fall below $`p_F`$ independently. At such an attempt the cheater has no excuse, and any short response other than the honest one would solve MSIS. It is left to respond or abstain, and if it abstains more often than honest signers do, it is named.

**Table 3.** What fails without each part.<sup>[measured](../code/calc/security/attacks-rime-names.py) on the reference, except for the first row</sup>

| Part | Without it |
|-|-|
| $`S`$ in the digest | A state could turn out to be hidden after other sessions list it. |
| session signatures | The adversary puts its own seed at an honest signer's place and responds for it. |
| aud in ssid | One signer's attempt is audited while another responds to it. |
| seeds under the handle | A cheater searches for nonces and coins that suit it. |
| aud after Commit | A cheater knows which attempts are audited and which are forced. |
| a new blur for each attempt | The rate of abstentions follows the share. |
| audits | Nonces that are too wide fail every session, and no cheater is named. |
| frames | A handle of another key, or a stored reply to another request, convicts an honest party. |
| links that carry a signer's own replies alone | A party that relays bytes of others is convicted on them. |
| Spread | Corrupt holders of a long piece fail 42, 71, 50 and 88% of the sessions with nobody named, at 3 of 3, 4 of 4, 4 of 5 and 5 of 5.<sup>[measured](../code/calc/security/attacks-rime-long-pieces-open.py)</sup> |

**Limitations.** A careful cheater goes silent or abstains, so it remains a suspect and is never convicted. A name convinces one coordinator. If a piece is held only by corrupt parties, (b) to (e) do not apply. A nonce seed alongside its response reveals the share immediately, and a coin alongside its response reveals it over $`2^{18}`$ to $`2^{22}`$ sessions.<sup>[measured on a model](../code/calc/security/attacks-rime-open-coin.py)</sup>

## 8. Two signers save a round

**Proposition V8.** Each bound on forgery holds unchanged under the schedule for two signers.<sup>proof; in part in [Lean](../lean/Rime/TwoSigners/Main.lean "Rime.TwoSigners.Main.same"), see Table 4</sup>

*Proof.* The game gives the coordinator and the network to the adversary, who may send any request at any time. It can deliver the remote Reveal, read the reply, send the Sign request that the schedule forms, and pass both replies on together. So each adversary against the schedule gives one in the game, with the same honest steps and the same output. The remote signer binds ssid when its Reveal passes, also if its Sign then aborts and nothing leaves. ∎

An honest local signer beside a corrupt coordinator needs a process whose memory, store, source of fresh bytes and approvals the coordinator can neither read nor write.

The names of Theorem V7 extend to this setting. The remote Sign is moved to the moment at which the coordinator would request it, or dropped if the coordinator never requests it. A remote cheater sees the challenges before opening. But cm binds its pad seed and hd binds its nonces, which leaves it a choice only between its single reply and being named.<sup>sketch</sup>

Messages run in the order of [2Schnorr](https://www.ndss-symposium.org/ndss2003/proactive-two-party-signatures-user-authentication/), where the server commits before the message and sends its opening with its share. This order does not scale past two signers. With three or more, two of them are remote, and neither can respond before receiving the other's opening. With $`T - 1`$ corrupt parties, three steps have to happen in sequence. The message has to reach one signer, that signer's opening has to reach another, and the response has to come back. The only way around this is for the scheme to introduce entropy once the message is known, or to violate some other hypothesis of [the bound on rounds](lower-bounds/rounds.md#12-ways-out-and-limits-of-the-bound). The path spans two network delays if one signer hosts the coordinator and one is remote. It spans three on a mesh, and four through a coordinator on a host that runs no signer.

## 9. Distance from optimal

The section has three bounds. The first two take Gaussian keys and real arithmetic as given. They therefore compare the rows to an ideal and make no claim about the rows as such. The third limits what a proof can permit when several challenges share one nonce. Since the section defines no steps for a party, it carries no table of inputs.

### 9.1. The shortest linear sharing

**Model.** Take one coefficient. All secrets are centred and jointly Gaussian, so they are vectors of a Hilbert space whose inner product is the covariance. Each set $`U`$ of $`T - 1`$ parties has a *view*, a subspace, and $`\sigma_U`$ is the deviation of the key $`s`$ given this view. For each signer set $`S`$ and $`i \in S`$, signer $`i`$ hides a value $`x_{S,i}`$ that lies in the view of each $`U \ni i`$. The values of $`S`$ sum to $`s`$ less a value that lies in every view. Shares and residuals both fit, with all estimates put into every view. This model widens, from a subspace for each party to a view for each set, the Hilbert space program of [Dibert and Csirmaz, 2014](https://eprint.iacr.org/2012/411) (section 7).

Let $`\mathbf{a}`$ be the vector with entries $`1[i \notin U]/\lvert S \setminus U \rvert`$ over the $`n_U = \binom{N}{T-1}`$ sets $`U`$, for one pair $`(S, i)`$. Let $`P_m`$ project on the $`m`$-th eigenspace of the Johnson graph on these sets, of dimension $`d_m = \binom{N}{m} - \binom{N}{m-1}`$, for $`0 \le m \le \min(T-1, N-T+1)`$.

**Theorem B1.** The mean of $`\mathrm{Var}(x_{S,i})`$ over all $`(S, i)`$ is at least $`\mathcal{F}(T, N)`$ times the square of the mean of $`\sigma_U`$, where

```math
\mathcal{F}(T, N) = \frac{1}{n_U} \Big( \sum_m \sqrt{d_m}\, \lVert P_m \mathbf{a} \rVert \Big)^2 .
```

Replicated pieces with correlated values attain the bound. Further $`1 = \mathcal{F}(T, T) \le \mathcal{F}(T, N) \le \mathcal{F}(T, N+1) \lt 4`$.<sup>Lean for [the bound](../lean/LowerBounds/Looks/Statement.lean), and for [a sharing that attains it and the order](../lean/LowerBounds/Looks/Least/Statement.lean); proof for the form as replicated pieces</sup>

*Proof.* Let $`\phi_U`$ be the unit vector along the part of $`s`$ orthogonal to the view of $`U`$, and let $`\Gamma`$ be the Gram matrix of these vectors, which has a unit diagonal. Put $`p_{S,i}(U) = \langle x_{S,i}, \phi_U \rangle`$. It is 0 for $`U \ni i`$, and its sum over $`i \in S \setminus U`$ is $`\sigma_U`$. Projection on the span of the $`\phi_U`$ gives $`\mathrm{Var}(x_{S,i}) \ge p_{S,i}^\top \Gamma^+ p_{S,i}`$, and this form is jointly convex in $`(p, \Gamma)`$. Average over all permutations of the parties. The permutations that fix $`S`$ and $`U`$ act transitively on $`S \setminus U`$, over which $`p`$ sums to $`\sigma_U`$. So the mean of $`p`$ is $`\bar{\sigma}\mathbf{a}`$, for the mean $`\bar{\sigma}`$ of $`\sigma_U`$. The mean of $`\Gamma`$ is invariant, so it is $`\sum_m g_m P_m`$ with $`g_m \ge 0`$ and trace $`\sum_m g_m d_m = n_U`$. Cauchy–Schwarz bounds $`\sum_m \lVert P_m \mathbf{a} \rVert^2/g_m`$ below by $`\mathcal{F}`$, with equality for $`g_m`$ proportional to $`\lVert P_m \mathbf{a} \rVert/\sqrt{d_m}`$. (If one of these is zero, take a limit.)

For this choice draw pieces $`s_U`$ with precision matrix $`\Gamma`$, give $`s_U`$ to all parties outside $`U`$, and split evenly. The set $`U`$ knows every other piece, so $`\sigma_U^2 = 1/\Gamma_{UU} = 1`$, and a share has the variance $`\mathbf{a}^\top \Gamma^{-1} \mathbf{a} = \mathcal{F}`$. Dropping a party from this sharing for $`N + 1`$ leaves one for $`N`$, whose sets have the same views, which gives the order in $`N`$. At $`N = T`$ the vector $`\mathbf{a}`$ is a unit vector, with $`\lVert P_0 \mathbf{a} \rVert^2 = 1/T`$ and $`d_1 = T - 1`$, so $`\mathcal{F} = 1`$.

For the limit expand $`\mathbf{a}`$ over subsets $`W \subseteq S \cap U`$ by Möbius inversion. A set $`W`$ of size $`m`$ has the coefficient $`1/(T\binom{T-1}{m})`$ if it misses $`i`$, and $`-1/(T\binom{T-1}{m-1})`$ if it holds $`i`$. As $`N`$ grows, the indicator of $`W \subseteq U`$ has mean square about $`\binom{T-1}{m}/d_m`$, its parts in lower eigenspaces vanish after the weight $`d_{m'}`$, and different $`W`$ become orthogonal. So $`d_m \lVert P_m \mathbf{a} \rVert^2/n_U`$ tends to $`1/T^2`$ for $`m = 0`$ and to $`1/(mT)`$ otherwise. The limit is $`(1 + \sum_{1 \le m \lt T} \sqrt{T/m})^2/T^2`$, which is below 4 since $`\sum_{m \lt T} m^{-1/2} \le 2\sqrt{T-1} - 1`$. ∎

Estimates are a way to correlate the pieces with no dealer. Conditioned on them, the precision matrix of the pieces is $`\mathbf{I}/\sigma_p^2`$ with one rank-one term added for each estimate. In suite 7 the residuals come in 10% to 18% over the bound (Table 2). This is largely because a signer restricts itself to the estimates that it can derive itself.<sup>[computed](../code/calc/rime/variant_figures.py)</sup> The bound admits real weights. The open form takes integer weights, and we have no matching bound for those.

### 9.2. What an excuse in the clear must cost

**Model.** Take one attempt of one honest signer, in coordinates where the nonce $`\bar{\mathbf{y}}`$ is standard normal. The key has independent centred normal coefficients, and $`\mathbf{v} = c\mathbf{s}^{(i)}`$ has covariance $`\mathbf{C}_c`$, with trace $`\nu_0^2`$ for each $`c`$ and operator norm at most $`\varkappa`$. The signer fixes a value $`o`$ that is independent of nonce and key, and $`c`$ is independent of all three. It responds and shows $`\bar{\mathbf{z}} = \bar{\mathbf{y}} + \mathbf{v}`$, with probability $`p`$. Or it shows $`o`$, which must pass a public test on $`(o, c)`$. Or it abstains, with probability $`p_A`$. Private coins are allowed. On average over keys, what shows, together with $`c`$, is within statistical distance $`\varepsilon`$ of a distribution that does not depend on the key. The *forcing rate* $`p_F`$ is the least, over all values $`o`$, of the chance that the test fails.

**Theorem B2.** Let $`\varkappa \le 10^{-3}`$ and $`\nu_0^2 \ge \varkappa(1 + \varkappa)`$, and let $`\mathsf{Q}`$ be the upper tail of the standard normal. For all $`x \ge \nu_0 + 1/2`$,

```math
p_F\, \mathsf{Q}\big( x\sqrt{1 + \varkappa} - \nu' \big) \le p\, \mathsf{Q}(x) + p_A + 2\varepsilon, \qquad \nu' = \big( \nu_0^2/(1 + \varkappa) - \varkappa \big)^{1/2} - 2^{-180} .
```

*Proof.* Fix $`c`$, put $`g(\bar{\mathbf{z}})^2 = \bar{\mathbf{z}}^\top \mathbf{C}_c \bar{\mathbf{z}}`$, and let $`\mathcal{H}`$ be the set of $`\bar{\mathbf{z}}`$ with $`\langle \bar{\mathbf{z}}, \mathbf{v} \rangle \ge x g(\bar{\mathbf{z}})`$, which depends on the key. For a fixed $`\bar{\mathbf{z}}`$ the ratio $`\langle \bar{\mathbf{z}}, \mathbf{v} \rangle/g`$ is standard normal over keys. So the key-free distribution, whose responses have mass at most $`p + \varepsilon`$, gives $`\mathcal{H}`$ at most $`(p + \varepsilon)\mathsf{Q}(x)`$, and real responses give it at most $`\varepsilon`$ more.

Now take $`\bar{\mathbf{z}} = \bar{\mathbf{y}} + \mathbf{v}`$ with no rejection. Given $`\bar{\mathbf{z}}`$, the product $`\langle \bar{\mathbf{z}}, \mathbf{v} \rangle`$ is normal with mean and variance both equal to $`\bar{\mathbf{z}}^\top \mathbf{C}_c(\mathbf{I} + \mathbf{C}_c)^{-1} \bar{\mathbf{z}}`$, which lies in $`[g^2/(1 + \varkappa), g^2]`$. So $`\bar{\mathbf{z}}`$ falls in $`\mathcal{H}`$ with probability at least $`\mathsf{Q}(x' - g')`$, for $`x' = x\sqrt{1 + \varkappa}`$ and $`g' = g/\sqrt{1 + \varkappa}`$. This function of $`g'`$ rises, and it is convex up to $`x'`$. Cut $`g'`$ at $`x'`$ and apply Jensen's inequality. As a function of a standard normal, $`g'`$ is $`\sqrt{\varkappa}`$-Lipschitz, so its variance is at most $`\varkappa`$, and its second moment lies in $`[\nu_0^2/(1 + \varkappa), \nu_0^2]`$. Hence its mean is at least the root in $`\nu'`$, and by Gaussian concentration the cut, which lies 1/2 or more above the mean, lowers it by at most $`e^{-1/8\varkappa} \lt 2^{-180}`$. The test fails with probability $`p_F`$ or more, on an event that reads $`(o, c)`$ alone and leaves a response or an abstention. So real responses give $`\mathcal{H}`$ at least $`p_F \mathsf{Q}(x' - \nu') - p_A`$. ∎

At the rates of suite 9 and $`\varepsilon = 2^{-64}`$, the bound puts a ceiling of 0.86 to 0.991 on $`p_F M`$.<sup>[computed](../code/calc/rime/variant_figures.py)</sup> The rule of section 6 lies 1.2% to 5.7% below this ceiling.<sup>[computed](../code/calc/rime/excuses.py)</sup> Accordingly, a cheater is forced at a lower rate than the one at which an honest signer responds. The bound says nothing about the following cases:

- rules that decide several attempts jointly;
- values $`o`$ that depend on the nonce;
- simulators given the image of the key;
- zero-knowledge proofs.

### 9.3. Several challenges on one nonce

When a signer is allowed to [choose among several challenges](../ideas/test-split/stretching-local-rejection.md) for one nonce, it rarely rejects. Its co-signers must then answer whichever challenge it goes with. This puts a limit on $`J`$.

**Proposition B3 (a bound on proofs).** Let all co-signers of an honest signer be corrupt, and let what they hold be drawn efficiently from $`\mathbf{A}`$ and $`\mathbf{t}_\ast`$ alone, so with no estimates of the share. After its commitment $`\mathbf{w}`$ has opened, let the adversary query $`J`$ distinct challenge inputs and pick one in secret, and let the signer accept challenge $`k`$ with probability $`p_k`$. Take a simulator that holds no short preimage of $`\mathbf{t}_\ast`$, runs straight-line and can be restarted. If it errs by at most $`\iota`$ on each test on a uniform $`\mathbf{t}_\ast`$, then $`p_1 + \dots + p_J \le 1 + (J + 1)\iota + \binom{J}{2}\mathsf{Adv}`$, where $`\mathsf{Adv}`$ is against MSIS for $`[\mathbf{A} \vert \mathbf{I} \vert \mathbf{t}_\ast]`$ at twice the bound on responses. A bound on its error at the true $`\mathbf{t}_\ast`$ gives one at a uniform $`\mathbf{t}_\ast`$, with the advantage against MLWE added to $`\iota`$. If the simulator loses a factor $`\mathsf{L}`$, the sum stays under $`1 + 3\eta`$ for $`0 \lt \eta \le 1`$, on sessions that are independent and alike given the key, if it is good on a test that counts passes in $`n \ge 6J\eta^{-2}\ln(4J\mathsf{L}/\eta)`$ of them and $`\iota + nJ\mathsf{Adv} \lt \eta/(4J\mathsf{L})`$.<sup>[proof](lower-bounds/reject-talk-steps.md#3-one-answer-for-each-opened-image)</sup>

**Proposition B4 (the bound is met).** Let $`J \le M`$, and let the labels of masks hash the pick. Then a corrupt chooser is simulated straight-line, at $`J`$ times $`\Lambda`$. The weak notion keeps its form. For $`J \ge 2`$ the factor $`M/(M-1)`$ of the flip becomes $`(M-1)/(M-2)`$.<sup>sketch</sup>

*Reason.* At completion, arm the attempt with probability $`JM^{-h}`$, draw $`k^\ast`$ uniformly, and tie the last honest commitment to $`c_{k^\ast}`$ by the loop of Lemma 11. The view before the pick does not depend on this. At a pick $`k`$ all honest flags are 1 exactly if the attempt is armed at $`k`$, which has probability $`M^{-h}`$, and else they are drawn given that not all are 1. For the flip take $`h = 1`$, a pick $`k`$ with flag 0 and a forgery at $`k'`$. The input $`k'`$ is programmed with mass $`1/M`$ and unprogrammed with mass $`1 - 2/M`$. ∎

The case of an honest chooser is open: it needs a bound on a sum of exponentials over a coset. In no form does Rime use the three options below on stock pieces; they illustrate where these limits apply.

- *Two signers, one round trip.* The local signer opens before the remote one picks, so B3 gives $`J \le M`$, which is under 2 for $`N \le 6`$ on ML-DSA-65 (1.59 to 1.93).<sup>[computed](../code/calc/rime/rows.py)</sup> So two challenges have no straight-line proof there.
- *Two signers, two round trips.* The remote signer sends $`J`$ challenge hashes for each attempt and opens after the local signer's pick, which escapes B3, so a corrupt chooser is simulated straight-line.<sup>sketch</sup> The hashes cost bytes, and Steer can no longer pick by predicted hints.
- $`J = 2`$ *for $`T \ge 3`$.* The form needs $`M \gt 2`$, and the factor $`(M-1)/(M-2)`$ of its flip grows without bound as $`M`$ nears 2. Up to five parties the rows on ML-DSA-65 have $`M`$ from 1.75 to 2.34.<sup>[computed](../code/calc/rime/rows.py)</sup>

**Crossing commitments.** One could pair each of $`K`$ commitments of one signer with each of the other's, for $`K^2`$ challenges. In Rime this meets B3, and it also leaks. Let $`\mathbf{v} = c\mathbf{s}^{(i)}`$ and $`\mathbf{v}' = c'\mathbf{s}^{(i)}`$ be nearly orthogonal. A response accepted under $`c`$ has mean $`-\mathbf{v}'`$ if the public flag under $`c'`$ is 1, and $`\mathbf{v}'/(M-1)`$ if it is 0. So each further flag on a nonce is worth $`1/(M-1)`$ unrejected samples.<sup>[proof](local-levers.md#2-two-tests-on-one-nonce), Proposition 2(b)</sup> At 2 of 3 with $`K = 4`$, least squares gives a corrupt co-signer the share after about $`2^{25}`$ responses, scaled from runs at $`K = 256`$ and 512. A coordinator with no corrupt signer, which has the opened sums, gets the key after about $`2^{27.5}`$ signatures, scaled from a run at $`K = 1{,}024`$.<sup>[measured, scaled](../code/calc/security/attacks-rime-crossed-commitments.py)</sup>

## 10. Renewal for fixed committees

The definition and proof of renewal for committees fixed at key generation make up this section. The specification does not include renewal, and the crate does not implement it. Its proof is classical and is lifted by [the quantum proof](rime-quantum.md). Its figures are derived from suite 7.

A key names generations 0 to $`N_{\rm gen} - 1`$, all with one row and $`N \ge 2T - 1`$, so that each set has an honest holder. All values of a generation follow from the seeds of the one before, so repeated or parallel resharings show nothing new. A description has the version 4, which Rime's (V1) refuses. After the length of the name and $`K`$ come $`N_{\rm gen}`$ and the generation $`e`$, in one byte each, and for $`e \gt 0`$ the gid of the *parent*. **In every generation (V1) refuses $`N_{\rm gen} \gt 1`$ unless $`N \ge 2T - 1`$, the suite has estimates and the row is one that is sized for this $`N_{\rm gen}`$. Key generation refuses a generation other than 0.** Version 4 takes suite 7 only, and $`T`$, $`N`$ and $`N_{\rm gen}`$ pick the row. Three rows are sized for $`N_{\rm gen} \gt 1`$, in the columns of that suite.<sup>[computed](../code/calc/rime/options.py)</sup> The figures on the sampler hold at their variances.<sup>[computed](../code/calc/rime/variant_sampler.py)</sup>

```text
N_gen = 2:  3 5 95520 4037 18 165600000 22662 263680000000 911600000 28 -34403000000 9 | 426 286 133618 50043
N_gen = 4:  3 5 195607 8222 47 174600000 23250 396780000000 1858000000 28 -34403000000 10 | 867 583 133672 50042
N_gen = 2:  4 7 87703 3678 76 133900000 23621 1043900000000 4452000000 30 -34893000000 10 | 882 594 162889 48320
```

Primes mark the new generation. For each old set $`U`$ and new set $`U'`$:

```text
sid' = H("next", [sid]);      link(U, U') = H("link", [seed_U, sid, U, U'], 32)
H("grow", [link, sid, U, U']) gives a check value (64 bytes), a part (32 bytes) and a pad (one value mod q for each place of the first part, 24 bytes each)
a_U = first part of s_U + sum over U' of pad(U, U')          summary_U = H("summary", [the check values of U, a_U])
seed'_U' = sum over U of part(U, U') mod 2^256               b_U' = first part of s'_U' + sum over U of pad(U, U')
dif' = dif + sum of a_U - sum of b_U'  (mod q),  with dif = 0 in generation 0
new key pair of place p:  from HK("renew", [new seed, gid, empty string, 0, p, empty string])
Coins'(seed, i, ek) = HK("renew", [seed, gid, pid', i, p, ek])
Wrap'(key, i, ct, x) = x xor HK("pad", [HK("renew/wrap", [key, gid, pid', i, p, ct])], length of x)
entry of l = identifier || pack_q(b_U') || summary, for each U' that l deals
public' = rho || sid' || identifiers || summaries || pack_q(t) || pack_q(dif')
gid' = HK("group", [pid', view_1 of the N entries from view_0 = pid', HK("public", [public'])])
```

Each generation but the last lists a summary for each seed. In steps 14 and 19 of key generation the summaries follow the identifiers, in their order. A summary hashes the joined check values, in the order of $`U'`$, and pack_q($`\mathbf{a}_U`$). Above generation 0 the recovery data carry view_1 in place of view_4. A resharing has four rounds.

1. *Help.* Each new party draws a new seed and shows its identity key and an ML-KEM key. Old parties send each new party $`p`$, as in a repair but under Coins′ and Wrap′, the links of the sets $`U`$ that they hold and the sets $`U'`$ that $`p`$ holds. Any $`T`$ honest ones suffice, so the coordinator asks all $`N`$. A holder of $`U`$ publishes its check values and $`\mathbf{a}_U`$.
2. *Pass.* Party $`p`$ unwraps its links, forms seeds, keys and estimates under sid′ and runs (V9). It signs HK("renew/pass", [pid′, p]) in a fourth context, "rime/keygen/pass".
3. *Entries.* On $`N`$ valid passes each party sends its entry.
4. *Certification.* Each party forms the public data and gid′, and certifies as in steps 20 to 22 of key generation.

The pads cancel, so $`\mathbf{s}_1`$ is dif′ plus the first parts of the new pieces. Signing is unchanged, except that the coordinator adds $`c \cdot \mathrm{dif}'`$ to $`\mathbf{z}`$. Tables A and B are [tables of inputs](../specs/definitions.md). The base is suite 7 with its repair: sections 5, 6, 8 and 10 of [the specification](../specs/rime.md) and sections 4 and 5 of [its variants](../specs/rime-variants.md). The test against passing faults reads a public image, so it is not defined above generation 0.

**Table A.** The steps of the base, in all generations. Refusals and repeats are those of the base. The coordinators of key generation and repair hold no secret, and all that they take is free. The group forms each description under the duties of section 5 there.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each party | the list of rows | trusted | public, and fixed once |
| take a description | all fields, own place | trusted and tested | from the caller, as in the base; (V1) with the version 4, $`e \lt N_{\rm gen}`$, the tests above, $`N`$ distinct keys and the own key at this place |
| key generation | generation | tested | it is 0 |
| | replies 1 to 4 | as the base | (V2) to (V7), with keys from seeds; lengths count the summaries |
| | summaries | formed if held, else free | each holder of $`U`$ forms the summary and refuses another before it certifies |
| Check | recovery data | tested | (V10), with (V1) but for the own place; $`e`$ fixes the layout of the public data, with images at $`e = 0`$ and as public′ above it; gid and pk are formed |
| Load | identifiers | formed | (V8): each held seed has the listed identifier, and at $`e = 0`$ its piece has the listed image; keys and estimates follow from seeds and sid; (V9) |
| Recover, also after a restart | seed; after a repair also place and box | trusted | the own store, which holds no run |
| | recovery data | as the base | this Check, the mac and this Load |
| store | recovery data | tested | only data on which Recover or Restore has passed, in the same act; it keeps the first data for each gid |
| before it acknowledges, approves or confirms | expected place, published gid | trusted and tested | from the application and from the group, as in the base; the place is that of Recover; each description has its own published gid, which it compares before an approval or a confirmation, also for a renewal, and not before an acknowledgement |
| acknowledge | gid | formed | data that it has stored |
| publish a gid, at the group | pid; confirmed data | trusted; as the base | valid for this pid; it stores them first |
| Request and Restore of a repair | all fields | as the base | with this Check and this Load; both refuse at a device that has stored a Request of a resharing or data of another description |
| Help of a repair | gid, $`p`$, ek; confirmation | as the base; trusted | (V19), where a confirmation for a renewal does not serve, and a confirmation is a word under [rule (W)](second-committees-rime-nunatak.md#11-games-premises-and-counts) |
| steps of a session | all fields | as the base | under the gid of a process that passed Recover; no step reads dif |
| coordinator of a session, relying party | pid, gid | trusted | published by the group, above generation 0 under the premise that the group is true; a party that has the key on record compares pk with it |
| | confirmed data | as the base | this Check and $`N`$ acknowledgements give pk, $`\mathbf{t}`$ and dif; ML-DSA.Verify |

**Table B.** A resharing. Help and Publish keep no state and answer as often as they are asked, but for the record of section 4 of the variants, which the host keeps on disk for all processes of the party. It covers both and goes only after the call that wrote it has given a message or a refusal that reads no seed. Publish needs no confirmation, so whoever reaches a party can hold this record by asking, and the transport should authenticate requesters. Pass starts a run in memory, which a refusal or a restart ends, and the party may start again at Pass. Each signature takes 32 fresh bytes as rnd. A device is one seed with its store. A host that serves again does so as a new device.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| Request, at a new party | seed, parent's gid, place $`p`$ | trusted | from the owner; the seed is new and serves one description and one place, which no step tests in full; all three are stored before the keys show, and a repeat with other values is refused; it refuses at a device that has stored a box or recovery data |
| Help, at an old party | gid | picked | the key whose share it has loaded by Recover, which gives $`i`$, sid, seeds and all sets |
| | new description | tested | it decodes, and names this gid as the parent, the own generation plus one, which lies below $`N_{\rm gen}`$, and the own suite byte, $`T`$, $`N`$ and $`N_{\rm gen}`$; its other fields are free |
| | pid′ | formed | from this description |
| | $`p`$, ek | tested | $`1 \le p \le N`$, and $`p = i`$ is allowed; ek is valid |
| | confirmation | trusted | the application confirms (gid, pid′, $`p`$, ek) for a renewal; a confirmation for a repair does not serve; it is a word under rule (W) |
| | own seed, held seeds | tested | (V27), on the mac of the box that Recover opened, with the limits that section 4 of the variants states |
| Publish, at an old party | gid | picked | as in Help, and not in the last generation; check values and $`\mathbf{a}_U`$ are formed |
| | own seed, held seeds | tested | as in Help, with the piece drawn again from its seed in each run, and the values that it sends give the summary that its data list for $`U`$, since a Publish on a wiped seed, piece or table of the draw shows the first part of $`\mathbf{s}_U`$ |
| Pass | seed, gid, place | trusted | the own store; dk is formed |
| | description | trusted and tested | as in Table A; it names this gid as the parent; pid′ is formed |
| | parent's data | tested | Check; they have this gid; the helper's test of the new description, which shares no key with the parent's |
| | published values | tested | those of every $`U`$, each with the summary that the parent's data list; a summary names no run, since check values hash sid and $`U`$ |
| | at most $`N`$ messages | free | a sender from 1 to $`N`$, also $`p`$ or one that stands twice, fixes the sets and the length; others are dropped; it unwraps under its own gid, pid′ and $`p`$ |
| | links | tested | a link counts if it gives its check value; it aborts unless it has one for every $`U`$ and every $`U'`$ that it holds |
| | sid′, seeds, pieces, keys, estimates | formed | a failed draw aborts; (V9) comes before the signature |
| Entries | passes | tested | one for each place $`l`$, under key $`l`$ of its description, on pid′ and $`l`$; a pass names no run or receiver, since it states a fact that pid′ fixes |
| Certification | $`N`$ entries | formed if held, else free | those for the sets that it holds equal its own values; all have their lengths and ranges |
| | $`\rho`$, $`\mathbf{t}`$, dif, sid′, $`\mathbf{a}_U`$ | formed | from the parent's data and the values that passed in this run; at $`e = 0`$, $`\mathbf{t}`$ is the sum of the images |
| coordinator of a resharing | parent's gid, new description; parent's data | trusted; tested | from the group; Check, and the data have this gid |
| | published values | tested | as in Pass, so that it hands on true ones |
| | all else | free | it holds no secret, forms view and public data as the parties do, and names nobody |
| retire, at a device that has stored data | pid′ | trusted | from the group, once it has published a gid for pid′, which lists honest devices at all places outside the set of its generation |
| | confirmed data | tested | valid for pid′, with $`N`$ acknowledgements |
| | data of the parent | tested | Check; they have the gid that pid′ names; their public data equal those that it has stored under the gid published for its own description, or all that it has stored if there is none; then it destroys seed, box and processes, and with them each key on this seed |
| give up, at a device that ran Request here or for a repair | a word of its owner | free | only while it has stored neither recovery data nor a box; it destroys its seed |

*The model.* A set $`C_e`$ of fewer than $`T`$ places is fixed first for each generation $`e`$. A place counts over all its devices and all approved resharings, dropped ones included. For a new place outside the set of its generation, helpers confirm only keys of honest devices on new seeds, and an honest device joins only a description that lists such devices at all these places. The premise of repair holds in each generation, with honest read as outside $`C_e`$. A group is data that Check accepts. It is *true* if it has generation 0 and the description of Definition 1, or if its parent is true and it lists honest devices at all places outside the set of its generation. Honest devices under a parent that is not true can certify and acknowledge a key of the adversary, and no step shows it. The wins and the counts read all true groups that hold the forged key. Fix $`U^\ast_e \supseteq C_e`$, and write $`\mathbf{s}_\ast^{(e)}`$ for its piece.

**Theorem P1.** For $`l = 1, \dots, N_{\rm gen}`$ let $`\varepsilon_{{\rm core}, l}`$ be the term of Theorem V4 at $`l`$ times the precision $`1/\sigma_\ast^2`$ of Lemma E1, with the gap taken from the weights of the noises alone. Then, for the weak and the released win in the reading of Corollary 2,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once}' + Q_g \Big( N_{\rm gen} \big( \varepsilon_{\rm run} + 2^{-160} \big) + \sum_{l=1}^{N_{\rm gen}} \big( \varepsilon_1 + \varepsilon_A + e^{\Lambda_{\rm s}}\, \varepsilon_{{\rm core}, l}^{\,1 - 2^{-14}} \big) \Big),
```

where $`\varepsilon_{\rm once}'`$ adds to $`\varepsilon_{\rm once}`$ the terms of Theorem V3 (c), $`Q_r \mathsf{Adv}_{\rm EUF}`$, $`Q_h 2^{-256}`$ and $`Q_r 2^{-512}`$ (a forged entry that guesses an unsent identifier), and $`\Lambda_{\rm s}`$ counts the hidden pieces and noises of all generations. Here $`Q_r`$ counts the steps of resharings too, with one call of Help for each new party, $`Q_k`$ is the number of requested keys times the largest number of encapsulations that honest helpers make to one key, and $`NQ_r`$ stands for $`NQ_k`$. In $`\varepsilon_{\rm once}`$, $`f = \lvert C_0 \rvert`$, and in $`\varepsilon_{\rm run}`$, $`f`$ is the least $`\lvert C_e \rvert`$.

*Proof.* Add sid, check values, summaries and the digests of passes to B1, and passes to B3. Fix the group of generation 0 that Lemma 1 singles out. The steps below speak of its devices, and of those whose parent, or whose own gid after a repair, is this group or a true group that descends from it. All other devices hold values that the adversary knows or that belong to another key, and run real code.

1. *One value.* All honest devices at one place of a generation hold the same seeds, keys, estimates and outcome of (V9). By induction: a summary that an honest holder tested fixes the check values and $`\mathbf{a}_U`$, a check value fixes its link, and all else is a function of links and sid. No label reads a gid. The name gid′ hashes all entries, and each has an honest holder that certified it, so a true group lists the true dif′.
2. *Hidden links.* The adversary lacks link($`U, U'`$) exactly when $`U \supseteq C_e`$ and $`U' \supseteq C_{e+1}`$, and such links travel between honest devices alone (Theorem V3, read for Coins′ and Wrap′). That proof needs one plaintext for each set of coins. The prefixes of renewal give this, and so does pid′: under Coins and Wrap of repair, a corrupt old place $`p`$ could name the key of the honest new place $`p`$ in a repair, get the same pad over seeds that it holds, and read a hidden link; in plays this gave the key, 3 of 3, from bytes at full size.<sup>[measured](../code/calc/variants/rime_fixed_inputs.py)</sup> Count them and the seeds of such sets as hidden values. A query names sid and the sets, so it meets one of them at most. Parent before child, each hidden link gives a fresh part, so each hidden seed is uniform, and Lemma S1 holds in every generation. A device under a parent outside this chain gets no hidden link, since its key and the wrap hash the parent's gid. Likewise a helper may meet a key that an honest device made for another place or parent, and that device reads the pad at its own gid and place.
3. *What a resharing shows.* The pad between $`U^\ast_{e-1}`$ and $`U^\ast_e`$ is within $`2^{-160}`$ of uniform and enters two values. So draw $`\mathbf{a}`$ of $`U^\ast_{e-1}`$ uniformly, which frees its summary from the piece. Then $`\mathbf{b}`$ of $`U^\ast_e`$ is this value, less the first part of $`\mathbf{k}_e - \mathbf{k}_{e-1}`$, plus known values, for $`\mathbf{k}_e = \mathbf{s}_\ast - \mathbf{s}_\ast^{(e)}`$. No other message of a resharing ties the two pieces. As $`\mathbf{t}`$ is kept, signing in generation $`e`$ also shows the second part of $`\mathbf{k}_e`$, so step 5 gives away both parts.
4. *The split.* Let $`l \ge 1`$ be the first generation in which a draw or (V9) fails at Pass on an honest device that holds $`U^\ast_l`$, or $`N_{\rm gen}`$ if there is none. By step 1 that place never signs a pass, so $`\mathbf{b}`$ of $`U^\ast_l`$ never leaves and no true group of generation $`l`$ or later exists. Split the win by $`l`$. Below $`l`$, holders go on whether or not these pass, and a failure is a loss. Generation $`l`$ runs real code on a piece that is independent of $`\mathbf{s}_\ast`$, and the game stops if that $`\mathbf{b}`$ would leave.
5. *Estimates.* Give away $`\mathbf{k}_1, \dots, \mathbf{k}_{l-1}`$, both parts. Each is $`\mathbf{s}_\ast`$ plus independent noise of variance $`\sigma_p^2`$, and given $`\mathbf{k}_e`$ a bare estimate of $`\mathbf{s}_\ast^{(e)}`$ is one of $`\mathbf{s}_\ast`$. So Lemma E1 holds at $`l`$ times the precision. Lemma E2 holds for any weights and any gap, and the noises go first in its chain.
6. *Signing.* In generation $`e`$ the residuals of $`S^\circ`$ sum to $`\mathbf{s}_\ast - \mathbf{k}_e`$ plus known values, which is the form that Lemma E3 needs. Tokens and session identifiers hash gid, so sibling groups share keys and no label.

*Free fields and repeats.* The other fields of a new description enter pid′ alone, and a helper's plaintext reads none of them. So a repeat of Help gives the same bytes or new coins, and Publish gives the same bytes. A summary or entry that one party takes as free has an honest holder, who certifies the same gid. The adversary may choose the parent that an honest device is given (step 2). Each test of a message, a published value, a pass or an entry is decided as in Theorem V3 or on public values, and (V9) has one outcome, so a refused try shows nothing more and counts in $`Q_r`$. No step of the proof reads retiring or giving up. ∎

On the three rows, at $`a = 4096`$, $`\Lambda`$ is at most 1,167, 497 and 901, $`M`$ is 2.00, 2.68 and 2.33, and $`\Lambda_{\rm grid} \le 2^{-15.9}`$.<sup>[computed](../code/calc/rime/options.py)</sup> Lemma 4 gives $`\Lambda_{\rm s} \lt 0.003`$. The sum over $`l`$ has $`N_{\rm gen}`$ terms, so the factor on SelfTargetMSIS is at most 2.7, 4.6 and 2.5 for the weak win and 5.4, 7.3 and 4.4 for the released one. Grid MLWE enters at $`N_{\rm gen}`$ widths, and the narrowest, at $`l = N_{\rm gen}`$, is (7.17, 1.470), (7.24, 1.484) and (7.17, 1.470).<sup>[computed](../code/calc/terms/rime_variants.py)</sup>

By step 5 the variances of pieces and noises must grow by the factor $`N_{\rm gen}`$ from the first day, as the lower bound on refresh predicts. A signer sends 49 and 114 kB at 3 of 5 for two and four generations, against 30, and 179 kB at 4 of 7 for two, against 64. At 3 of 5 a helper's message has 2.7 kB, the values that the old committee publishes have 43 kB, and the entries of the new one 38 kB, beside its keys, signatures and boxes.<sup>[computed](../code/calc/rime/options.py)</sup>

**Progress.** Pass finds all links in any $`N`$ messages or fewer that include those of honest helpers at $`T`$ places. Outside B1, B3 and the events of step 2, retiring does not lose the key in use. Take the highest generation on whose data an honest device of the chain retired. The parent's public data were its own, so they list the true summaries, and as $`N \ge 2T - 1`$ some honest device of that pid′ needed a hidden link. By step 2 the parent lies in the chain, and by step 1 the $`N - T + 1 \ge T`$ or more honest devices of that pid′ hold true seeds and data, and the group holds their confirmed data. None of them gives up, and none retires, since that would be on data of a higher generation. A device of a dropped group that has stored its data has the public data of its siblings. It retires once the next generation is confirmed, never in the last one, and counts toward its place.<sup>proof, under the premises of the rows on retiring</sup>

Renewal leaves old committees able to sign, and any $`T`$ seeds of one generation reconstruct the key whenever they are read. At 3 of 5 the old committee still produced signatures after a resharing, and a third old seed recovered the first part of the key. After a retirement, neither occurred.<sup>[measured](../code/calc/variants/rime_fixed_inputs.py)</sup> Reading a machine that has kept its seed counts toward both generations at the same time. As a consequence, renewal is useful only where old seeds are destroyed, and destroying them is not enforced by any protocol. The sets $`C_e`$ span all approved resharings. The helpers therefore need a shared record of who held each place or was approved for it. The sets may also be chosen while the game runs, under the same count and subject to three requirements:

- a device serves one place of one generation, both named at its first step;
- helpers confirm for a place only keys of its own devices;
- honest devices join only descriptions that list at each place a device of that place.

Guessing the sets then costs at most $`\binom{N}{T-1}^{N_{\rm gen}}`$ in the weak win. At 3 of 5 with four generations this is 13.3 bits.<sup>[proof](adaptive-rime.md#5-committees-fixed-at-key-generation)</sup> The $`N`$ new parties must all be online. A check that fails by chance ends the chain, since a rerun reproduces the same values, and the rows relax the check to compensate. At 3 of 5 it failed on 17 of 96,000 fresh sharings with two generations and on 12 of 96,000 with four. These are rates of 1.8 and 1.3 in 10,000, both with an error of 0.4. At 4 of 7 it failed on 9 of 48,000. On the row of suite 7 at 3 of 5, the check failed at some party in 30 of 4,000 sharings. It failed at the holders of one piece in 17 (under $`2^{-7.2}`$ at 95%).<sup>[measured](../code/calc/rime/option_keys.py)</sup> With a label on gid, each sibling group would draw fresh noise on the same sums, and the precision would grow without limit.

### Moves with rules dropped

[A toy](../code/calc/variants/rime_fixed_inputs.py) runs through the moves of Table C. It treats the following as ideal:

- the KEM;
- the identity signatures;
- the toss and private messages of key generation;
- (V9) in plays.

The toy does not model these parts:

- (V27) and the host's record;
- the tests of ek and of the description in Recover;
- the confirmed data at Request of a repair;
- the expected place and published gid before an approval.

When dif was dropped, Combine output no signature. Within plays, three things hold:

- (V9) fails at the points the play dictates;
- one coefficient of each first part is a linear form;
- each certified group makes its estimates known, as many signatures would.

Under this view the hidden piece has a residual width after honest chains through all generations. On the three rows this width is 7.17, 7.24 and 7.17. When false links are mixed in, the width is still 7.17 after 40 resharings. If check values are not tested, it drops to 3.06 after 10 resharings and 1.58 after 40.<sup>[measured](../code/calc/variants/rime_fixed_inputs.py)</sup>

**Table C.** Moves of a lying coordinator beside $`T - 1`$ corrupt places in each generation, at 3 of 5. Each row says what a move gives with the rules of that row dropped. Rules that an entry joins are dropped together. *The key* means that the view fixes the coefficient; in all such rows but that on $`\rho`$ the adversary also formed the first part of the key from bytes at full size (21 of 21, and 0 under all rules). *Narrow* means a width under 7.1, or under 2.5 on stock pieces; a recovery of the key from narrow views is not played. The key was *lost* if honest devices held it at fewer than $`T`$ places, also on the data that the group had stored. *False* means that all $`N`$ certified data with a false $`\mathbf{t}`$ or dif′.<sup>[measured](../code/calc/variants/rime_fixed_inputs.py)</sup>

| Step | Rule dropped | What showed or passed |
|-|-|-|
| (V1) | $`N \ge 2T - 1`$, at 4 of 5 on a row made for the play (suite 7's, at three times the variances); a row for this $`N_{\rm gen}`$; the same with estimates | narrow |
| key generation, Check | generation 0 and the layout together; summaries | the key was lost; false |
| Load | identifiers, in key generation; the same with those at Certification, before a repair | $`T`$ honest helpers failed to repair a place; narrow |
| store, acknowledge | tests first; stored data, where devices then give up | a device could not give up; the key was lost |
| Request and Restore of a repair | no Request of a resharing, at both steps; no data of another description, at Restore | the key was lost in each: Recover found fewer than $`T`$ places, since the stored place and box hid the first box, though these devices kept their seeds |
| | no Request of a resharing, at Restore, after an earlier Request of a repair | a new device took a box of the parent, and the resharing stalled |
| Help of a repair | no confirmation for a renewal | the key |
| Request | one Request; an empty store; the same with no key of the parent at Pass | the key was lost |
| Help | the share of its gid, with the comparison of the published gid; the next generation; $`T`$; $`N`$; pid′ is formed; $`1 \le p \le N`$ | the key |
| | the confirmation; $`p`$ in it; ek in it; pid′ in it; its kind; gid in it and the test of the parent, together and each alone | the key |
| | the last generation, in Help and Publish | the key |
| | $`N_{\rm gen}`$ at both ends, or at Pass with pid′ in Wrap′ (if draws from one key on two rows are independent); the suite at both ends with (V1) | narrow |
| labels | prefixes apart from repair, with pid′ in Coins′ and Wrap′; $`p`$ in Coins′, with ek there or with $`p`$ in Wrap′; gid and pid′ in both; $`U'`$ in a link | the key |
| | gid and pid′ in Wrap′; no pid′ in sid′; no pid′ in the label of estimates | narrow |
| | check values in a summary; $`\mathbf{a}_U`$ in it | narrow; false |
| Pass | the gid of the parent's data; own names in Wrap′; check values; all links; sid′ is formed | narrow |
| | the summary; $`N`$ messages | narrow and false; a party unwrapped 40 |
| | no key of the parent, where the parent's devices ran Request before their first Recover | the key was lost |
| | the parent that the description names; where new devices serve a second key on the keys of an earlier Request, the stored gid in description, data and Wrap′ together, or in the data alone if the seeds of the second key leak | the key was lost |
| | (V9) first; at Entries, $`N`$ passes; their signatures; pid′ in them | $`\mathbf{b}`$ left beside a failed check |
| Certification | own $`\mathbf{b}`$; the view in gid′; $`\mathbf{t}`$, dif or $`\mathbf{a}_U`$ are formed | false |
| | own summaries, with four generations; $`\rho`$ is formed | narrow; the key |
| coordinator | published values | one false holder stalled the run |
| retire | pid′; the gid of the parent; own public data, at new devices, under a made-up parent and under a second key | the key was lost |
| | the group stores first; acknowledgements at the group | no confirmed data were left |
| | acknowledgements at the device and at the group, where new devices then give up; the same with the store of the group, where none gives up | the key was lost |
| give up | no stored data | the key was lost |

Some attacks have another setting. The attack on $`T`$ counts corrupt places by the false description, and the one on the last generation takes $`T`$ places of a generation that has no set. In those on $`N`$ and on the range of $`p`$ the application confirms a key of the adversary for a number that is no place of the new description, which for $`N`$ has four places, so that the fifth, an honest place, is under no premise. In those on the next generation and on pid′ in Help it confirms one under a description of a later generation, in which this place is corrupt. In those on gid in the confirmation alone and on the parent in Help alone it confirms one in a word that joins the gid of one key to a description under another, and counts the place by the key that is not protected. In the one on pid′ in a pass, the device at an honest new place has a made-up parent and passes on a description of its own with the same keys. In the one on the parent that a description names at Pass, all new devices have a made-up parent. Pass reads *this gid* as the stored one, in the helper's test too. The attacks on $`N`$ messages and at the coordinator have no corrupt new place, and the one on identifiers in key generation has one corrupt place.

In the attacks at Request and Restore, and in those at Pass on a key of the parent and on the keys of an earlier Request, an owner gives one seed a second use, against the duty on new seeds. The tests stop these moves only at devices that have stored a Request of a resharing or data that the test reads, or whose key the parent lists. Elsewhere only the duty bars them. The attacks on gid and the parent in Help and on gid in both its labels, and three at retiring, use a second key on the same devices that is not protected, and in those on the labels and at retiring the group publishes it while its helpers are asked; Theorem P1 does not cover such a key. Where new devices serve a second key whose seeds leak, only the test on the parent's data stops the move on the keys of an earlier Request. In the row on $`\rho`$ a piece that has served under two matrices counts as shown. No signature is made there, and the play assumes that many signatures show its image.

## 11. What Lean covers

The development in [lean/Rime](../lean/Rime/Main.lean) bounds these games through separate chains, with its own terms and constants, and states no margin. It shares the model and limitations of [section 7 of the main proof](rime.md#7-what-lean-proves-and-quantum-adversaries). Its paragraph on satisfiable premises does not carry over: at ML-DSA-87 [a run in toy worlds](../lean/Rime/Mldsa87/Witness/Game.lean "Rime.Mldsa87.MaskedForm.Witness.claims") stands at 22 of the 48 rows of suites 3, 4 and 6, and for suites 7 and 11 [the runs of the inner game](../lean/Rime/Estimates/Repair/All.lean "Rime.Estimates.Repair.proved_and_witnessed") end at a response. In the forgery games, the figures for both hashes apply to classical adversaries. For ML-DSA-87 the bounds stop at the verifier of the games, and those of the masked form on both hashes also hold where its SampleInBall reads on, at $`2^{-331}`$ per classical call ([`lead`](../lean/Rime/Mldsa87/ReadsOn/Main.lean#L5 "Rime.Mldsa87.MaskedForm.Model.ReadsOn.Main.lead")). The verifier [agrees with Verify of FIPS 204](../lean/Rime/Mldsa87/Standard/Main.lean "Rime.Mldsa87.Standard.claim") whenever ExpandA ends within 448 turns and SampleInBall within [256 bytes](../lean/BOUNDS.md#s4), and no theorem there transfers a bound across.

**Table 4.** What Lean covers.

| Claim | In Lean | Left out |
|-|-|-|
| V1 and V2, suites 3, 4 and 6 | the weak and released wins, [exact for classical and quantum adversaries](../lean/Rime/Mldsa87/Proof/Game/All.lean "Rime.Mldsa87.MaskedForm.Model.claims") ([with accept bits first](../lean/Rime/Mldsa87/Proof/Flags/All.lean "Rime.Mldsa87.MaskedForm.Model.Flags.claims") too) and [in numbers](../lean/Rime/Mldsa87/Proof/Numbers.lean "Rime.Mldsa87.MaskedForm.Numbers.claims"); the masked form also under [adaptive corruption](../lean/Rime/Mldsa87/Proof/Adaptive/All.lean "Rime.Mldsa87.MaskedForm.Model.Adaptive.claims") and, for the weak win, with [wanted attempts](../lean/Rime/Mldsa87/Proof/Wanted/All.lean "Rime.Mldsa87.MaskedForm.Model.Wanted.claims"); its strong win in [the inner game](../lean/Rime/Mldsa87/Masked/AllBytes.lean "Rime.Mldsa87.MaskedForm.Joined.all") | the strong win in the forgery game; adaptive corruption in suite 4; refusals with reasons; Recover on other descriptions; bound sessions; the identity scheme as code; rows of suite 4 above five parties; a lower bound on $`p_{\rm pass}`$ at $`T = N`$ in suite 6 |
| V2, suite 5 | [the weak and released wins](../lean/Rime/Main.lean "Rime.unforgeable"), as for suite 1 | a lower bound on $`p_{\rm pass}`$ at $`T = N`$ |
| V3 (c) and V4, suites 7 and 11 | [the weak, released and strong wins](../lean/Rime/Estimates/Main.lean "Rime.Estimates.unforgeable") in a forgery game with keys from seeds and repair, where a set flag counts as a release, with a quantum number on typed oracles alone; [the step to grid MLWE](../lean/Rime/Estimates/Lemmas.lean "Rime.Estimates.lemmas") at a factor of at most $`1 + 2^{-14}`$, by exact draws | adaptive corruption; options; rows of suite 11 above five parties; V3 (a) and (b); Lemma E4 on this definition of grid MLWE; the sampler of the map; the identity scheme as code; the step from the games' verifier to the standard's |
| V6, suite 9 | [the weak, opened and strong wins](../lean/Rime/Main.lean "Rime.openFormForgery"), where an opened attempt is excused, so that the strong win is not strong unforgeability | adaptive corruption; EUF-CMA of hedged identity and session keys; a lower bound on $`p_{\rm pass}`$ at $`T = N`$ |
| V7 (a), suite 9 | on typed oracles, [no honest party is convicted](../lean/Rime/Main.lean "Rime.noFraming"), but for a hash collision, repeated fresh bytes or a collision of $`F`$ | a bound on the collision of $`F`$ under a chosen key; V7 (b) to (e) |
| V8, suites 1, 2 and 5 | with and without bound sessions, the weak and released wins are [as likely as in the game](../lean/Rime/TwoSigners/Main.lean "Rime.TwoSigners.Main.same"), with a joint message read as two moves; for suites 1 and 5 also [the numbers](../lean/Rime/TwoSigners/Main.lean "Rime.TwoSigners.Main.numbers") and [the exact quantum bounds](../lean/Rime/TwoSigners/Main.lean "Rime.TwoSigners.Main.quantumBounds") | the strong win; adaptive corruption; the other suites; names |

Some bounds in Table 4 terminate at EUF-CMA of the hedged identity signer, namely those for suites 7 and 11, the numbers and the quantum bounds for V8, and forms of those for suite 5 and of the numbers at ML-DSA-87. These bounds contain a term for the probability that this signer gives up, or, in the quantum number for suites 7 and 11, a cap on that probability. For ML-DSA-87 this probability is not bounded in Lean ([bounds](../lean/BOUNDS.md#s14)). The remaining forgery bounds at ML-DSA-87 and the bounds for suite 9 allow the forger of identity keys to choose rnd and contain no such term.

Where Lemmas E4 and E5 and Theorem B1 are stated, their Lean forms are named. All other claims, including those for suites 8 and 12, Proposition V5, Theorem B2, Propositions B3 and B4 and Theorem P1, are supported only by the written arguments.

## Credits

Section 4 adopts the technique of [Unruh, 2015](https://eprint.iacr.org/2014/587) for coin digests. The proofs treat IND-CCA under many decapsulations as a black box. It could be reduced to IND-CPA along the lines of [Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2022/365). Share repair resends pieces from their other holders and tests them, as the recovery of subshares in [APSS](../references.md#apss05) (section 4.4) does, and [Stinson and Wei, 2016](https://eprint.iacr.org/2016/855) repair shares that are made of several pieces. It is best compared with the repair of Shamir shares by [Laing and Stinson, 2017](https://eprint.iacr.org/2017/1155). Beside section 10, [Hermine](https://eprint.iacr.org/2026/419) offers proactive security on short shares for Raccoon signatures, and defines unforgeability for it. Section 5 is founded on the distribution of [Hint-MLWE](https://eprint.iacr.org/2023/623) and the torus formulation of [Brakerski and Döttling](https://eprint.iacr.org/2020/119). It contrasts its problem with Definition 4.6 of [Langlois and Stehlé, 2015](https://eprint.iacr.org/2012/090). Lemma E4 takes the normal form of [Applebaum, Cash, Peikert and Sahai](../references.md#acps09), which Langlois and Stehlé carry to modules (Lemma 4.24), and rounds real errors by a narrow discrete Gaussian after [Peikert, 2010](../references.md#peikert10), whose convolution of Gaussians also underlies Lemma E2. The open form of section 6 borrows from [Mithril](https://eprint.iacr.org/2026/013) the practice of giving each piece to one signer. From [del Pino, Espitau, Niot and Prest](https://eprint.iacr.org/2025/871), whose work continues as [Hermine](https://eprint.iacr.org/2026/419), it borrows the testing of responses against public images. The schedule in section 8 is ordered as in [2Schnorr](https://www.ndss-symposium.org/ndss2003/proactive-two-party-signatures-user-authentication/). Theorem B1 broadens the Hilbert space program of [Dibert and Csirmaz, 2014](https://eprint.iacr.org/2012/411).
