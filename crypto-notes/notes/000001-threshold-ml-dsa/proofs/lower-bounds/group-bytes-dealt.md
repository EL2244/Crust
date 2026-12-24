# Seeds and dealings: dealt terms, and the entropy of an image

*This file proves two steps of [What seeds and dealings can save](group-bytes.md), hereafter GB: the count for dealt terms (GB's Proposition 3), and the count of holders (GB's Proposition 2(a)), the second derived using only the widths of a term. Notation follows GB. The figures are computed by [a script](../../code/calc/bounds/group-bytes-dealt.py).*

Both results give lower bounds on the communication a group needs when its nonces are prepared from dealt material.

Theorem 1 is structural. Assume that every nonce is a fixed linear combination of terms, that no term has more than $`g`$ holders, and that each counted message and share is an affine function of its sender's holdings. Under these assumptions, each row of a response requires $`f`$ more senders than its length. In addition, the terms underlying a batch have to be distributed widely enough that an average signer transmits a fixed fraction of every response. With 17 signers of whom 8 are corrupt, this fraction is no less than 0.210, 0.135 and 0.124 when terms have one, two and three holders respectively. Each figure is the minimum over all partitions of a response into rows, rounded down.

Theorem 3 is information-theoretic. If no message is sent in advance, then regardless of the messages' form, the holders of a nonce's terms must jointly transmit no fewer bits than the nonce's image carries, measured at the precision to which the coordinator learns it. For ML-DSA-65 parameters the bound lies between 10,620 and 11,242 bits (Table 1). Consequently, a term whose messages are no longer than 480 bytes needs three holders.

Theorem 1 models hashes as ideal and lets the adversary corrupt the coordinator and any $`f`$ signers. Its premise of soundness is (D4), the statement that no algorithm running the corrupt parties' steps plus linear algebra modulo $`P`$ outputs, with probability at least 1/2, a nonzero linear form on $`\mathbb{Z}_P^{1280}`$ along with that form's value at $`\mathbf{s}_1`$. Theorem 3 is set in the model of GB's Proposition 2, treating ExpandA as ideal, and its lower bound on the bits sent is the entropy of the image under a uniform matrix, less what the accuracy of the coordinator's value leaves unknown. The bound holds except on a $`2^{-40}`$ fraction of the matrices.

## 1. Dealt terms

**The class.** $`T`$ signers and a coordinator sign in batches of $`k`$ responses. Any $`f`$ signers may be corrupt together with the coordinator, and $`h = T - f`$. Values lie in $`\mathbb{Z}_P`$ for an odd prime $`P`$. (For a modulus with an odd prime factor, reduce all maps modulo this factor and read (D4) there. Powers of two lie outside.) The 1,280 values of a response are cut into $`R`$ rows of lengths $`m_r`$, and $`m = 1280/R`$ is the mean length. Hashes are ideal, so the challenges of a batch are independent and uniform. A *fixed* matrix is public and set before the batch, and reads no term, message or challenge.

- (D1) *Terms.* The first parts of the nonces, less any public shift, are $`\mathbf{y}_j = \sum_a\Lambda_{ja}\mathbf{u}_a`$ for a fixed $`k \times n`$ matrix $`\Lambda`$ of scalars and terms $`\mathbf{u}_a`$ that are independent of each other and, taken together, of all keys and coins. Term $`a`$ is held by at most $`g`$ signers, and is *full*: the differences of its possible values span $`\mathbb{Z}_P^{1280}`$.
- (D2) *Messages ahead.* Before the challenges the parties talk in any number of rounds, and signer $`i`$ sends $`M_i`$ values in a batch. For fixed keys and coins each sent value is an affine function of the sender's terms and of the values that it has received. Messages that no such value, no share and no $`\mathbf{e}`$ below reads other than through the challenge (commitments, links, tags) are free and are not counted.
- (D3) *Responses.* For each challenge $`c`$, with its own refusals skipped, signer $`i`$ forms one share $`x_i`$ for each row from its state and $`c`$, affine in the same sense. Row $`r`$ of $`\mathbf{y}_j + c\mathbf{s}_1`$ is $`\mathbf{D}\mathbf{x} + \mathbf{e}`$. Here $`\mathbf{D}`$ is a fixed $`m_r \times T`$ matrix for each $`j`$ and $`r`$, and the coordinator forms $`\mathbf{e}`$ from $`c`$ and the values that it received ahead, again affine in them. A signer sends its share if its column of $`\mathbf{D}`$ is not zero.
- (D4) *Sound.* Take any set $`C`$ of $`f`$ signers with the coordinator, in an honest batch. No algorithm that runs their own steps and linear algebra modulo $`P`$ outputs, with chance 1/2 or more, a nonzero linear form on $`\mathbb{Z}_P^{1280}`$ and its value at $`\mathbf{s}_1`$. (A guess of one coefficient of a stock key is right with chance 1/9.)

**Theorem 1.** In this class each $`m_r`$ is at most $`h`$, and for each response the mean signer sends at least the share

```math
\frac{m + f}{mT} + \frac1m\max_{g \le u \le m}\frac{m - u}{u}\binom{h - g}{u - g}\Big/\binom{h}{u}
```

of 1,280 values, with the maximum over integers $`u`$, read as 0 if there is none. For $`g = 1`$ this is at least $`\frac1T + \frac1h + (\frac{f}{T} - \frac1h)/m`$, which does not rise with $`m`$ if $`fh \ge T`$. At $`T = 17`$ and $`f = 8`$ the least values over all $`R`$, rounded down, are 0.210, 0.135 and 0.124 for $`g`$ = 1, 2 and 3.<sup>proof; figures [computed](../../code/calc/bounds/group-bytes-dealt.py)</sup>

*Proof.* For a set $`C`$ let $`H`$ be the other $`h`$ signers.

1. *Senders.* Let a row have fewer than $`m_r + f`$ senders. Choose $`C`$ so that fewer than $`m_r`$ of them lie in $`H`$. Some $`\pmb{\lambda} \ne 0`$ then kills the columns of $`\mathbf{D}`$ in $`H`$. Take two challenges that differ in one sign, so $`c - c' = \pm2X^l`$. The nonce cancels, and $`\pmb{\lambda}^\top`$ times the row of $`(c - c')\mathbf{s}_1`$ follows from $`\pmb{\lambda}^\top(\mathbf{D}\mathbf{x} + \mathbf{e})`$ at $`c`$ and $`c'`$. This reads only shares of $`C`$ and $`\mathbf{e}`$, which $`C`$ and the coordinator form for both challenges. The form is nonzero, since $`X^l`$ permutes coefficients up to sign. This breaks (D4). So $`m_r + f \le T`$, and a response takes $`1280 + fR`$ shares or more.
2. *Rank.* Let $`\Lambda`$ have rank under $`k`$ on the terms held inside $`H`$. Some $`\pmb{\lambda} \ne 0`$, fixed ahead, kills these columns, so $`C`$ knows $`\sum_j\lambda_j\mathbf{y}_j`$, and the responses give $`(\sum_j\lambda_jc_j)\mathbf{s}_1`$. The factor is zero for at most one value of the last challenge with $`\lambda_j \ne 0`$, a chance of $`2^{-225}`$, or $`K`$ times this if that challenge is picked among $`K`$ fresh ones. This breaks (D4) too. So $`k`$ terms held inside $`H`$ have independent columns.
3. *Values ahead.* Let $`U`$ be a set of $`u \le m`$ signers and $`\rho(U)`$ the rank of $`\Lambda`$ on the terms held inside $`U`$. Fix keys, coins, challenges and all other terms. By induction on the rounds all values are affine in the terms inside $`U`$, and all values outside $`U`$, among them $`\mathbf{e}`$ and the shares of other signers, are affine in the list of values that $`U`$ sends ahead. So each row of the batch, read modulo the columns of its $`\mathbf{D}`$ in $`U`$, is an affine function of this list. On possible values this map of the terms agrees with $`\Lambda`$ followed by the quotients. Both maps are affine and the terms are full and independent, so they agree everywhere. On $`\rho(U)`$ independent rows of $`\Lambda`$ the second map is onto, and each quotient keeps $`m_r - u`$ dimensions or more. Hence $`\sum_{i \in U}M_i \ge \rho(U)(1280 - Ru)`$.
4. *Average.* Each of the $`k`$ terms of step 2 is held inside at least $`\binom{h - g}{u - g}`$ of the $`\binom{h}{u}`$ sets $`U \subseteq H`$, and $`\rho(U)`$ is at least the number of them inside $`U`$. So the mean of $`\rho(U)`$ over these sets is at least $`k\binom{h - g}{u - g}/\binom{h}{u}`$. For a uniform $`H`$ the set $`U`$ is uniform, and the mean of the left side in step 3 is $`u`$ times the mean $`M_i`$. Divide by $`1280k`$, and add the shares of step 1 over $`1280T`$. $`\square`$

The scope of Theorem 1 is its linear class. It does not cover counted messages that are non-affine, nor moduli that are powers of two. Free messages, for instance commitments, links and tags read only via the challenge, belong to the class regardless of their form.

## 2. The entropy of an image

Let $`q = 8{,}380{,}417`$, let $`\mathbf{A}`$ be uniform in $`R_q^{6 \times 5}`$ (with ExpandA ideal), and let $`\mathbf{y} \in R_q^5`$ and $`\mathbf{n} \in R_q^6`$ have independent coefficients, drawn apart from $`\mathbf{A}`$. Let two draws of a coefficient agree with chance at most $`p_1`$ in $`\mathbf{y}`$ and $`p_2`$ in $`\mathbf{n}`$, and put $`\varrho = q^6p_1^5p_2^6`$. For the discrete Gaussian of deviation $`\sigma`$ between 100 and $`q/100`$ this chance is $`1/(2\sigma\sqrt{\pi})`$, up to a factor $`1 + 2^{-1000}`$. Weighted sums of draws at deviation 12.8, on the 13 lists of weights in the script, meet this value to nine places.<sup>[computed](../../code/calc/bounds/group-bytes-dealt.py)</sup>

**Lemma 2.** For all but $`2^{-40}`$ of the matrices, $`\mathbf{A}\mathbf{y} + \mathbf{n}`$ has an entropy of at least $`1536\log_2q - 256\log_2(1 + \varrho) - 40`$ bits.<sup>proof</sup>

*Proof.* Two draws collide if $`\mathbf{A}\pmb{\xi} = \pmb{\xi}'`$ for the differences $`\pmb{\xi}`$ and $`\pmb{\xi}'`$. Let $`\pmb{\xi}`$ vanish at exactly the set $`Z`$ of $`z`$ roots of $`X^{256} + 1`$ modulo $`q`$. Then $`\mathbf{A}\pmb{\xi}`$ is uniform on the vectors that vanish on $`Z`$, which number $`q^{6(256 - z)}`$. A polynomial that vanishes on $`Z`$ is a multiple of a monic one of degree $`z`$, so its top coefficients fix the other $`z`$. A coefficient of a difference takes each value with chance at most $`p_1`$ or $`p_2`$, by the Cauchy-Schwarz inequality. So the mean chance of a collision is at most $`\sum_z\binom{256}{z}(p_1^5p_2^6)^zq^{-6(256 - z)} = q^{-1536}(1 + \varrho)^{256}`$. Apply Markov's inequality, and note that entropy is at least the negative logarithm of this chance. $`\square`$

**Theorem 3.** Take the model of Proposition 2 of GB on such a matrix, with terms that are independent of each other and, taken together, of all keys and coins. Let a set of terms have first parts that sum to $`\mathbf{y} + \mathbf{v}`$, where $`\mathbf{v}`$ and the second parts, taken together, are independent of $`\mathbf{y}`$ given $`\mathbf{A}`$. Let $`\mathbf{n}`$ be a discrete Gaussian of deviation $`d'`$. Then the holders of these terms send at least

```math
I = 1536\log_2\frac{q}{\sqrt{2\pi\mathrm{e}(d^2 + d'^2 + 1/12)}} - 256\log_2(1 + \varrho) - 40
```

bits in sum. So one such term has $`I/\ell`$ holders or more, if messages have at most $`\ell`$ bits.<sup>proof</sup>

*Proof.* Condition on all other terms, keys and coins. Let $`\mathbf{V}`$ be the image of the sum of these terms plus a fresh $`\mathbf{n}`$. Only the messages of their holders move with them, so the total length bounds the information between $`\mathbf{V}`$ and $`\tilde{\mathbf{w}}`$. The entropy of $`\mathbf{V}`$ is at least that of Lemma 2, since an independent summand does not lower it. Given $`\tilde{\mathbf{w}}`$, the vector $`\mathbf{V}`$ is a known value plus an integer vector of mean square at most $`d^2 + d'^2`$ per coefficient. [The Gaussian guess](joint.md#6-the-price-in-calls) bounds the entropy of an integer of mean square $`\omega`$ by $`\frac12\log_2 2\pi\mathrm{e}(\omega + 1/12)`$. This bound is concave, so it holds in the mean over coefficients and conditions. $`\square`$

| deviation $`\sigma`$ of $`\mathbf{y}`$ | 545 | 600 | 608 | 947 | 1,532 |
|-|-|-|-|-|-|
| $`I`$ at $`d = 12{,}000`$ | 11,038 | 11,068 | 11,072 | 11,175 | 11,242 |
| $`d'`$ | 5,550 | 5,250 | 5,200 | 3,950 | 2,920 |
| $`I`$ at $`d = 15{,}000`$ | 10,620 | 10,643 | 10,646 | 10,722 | 10,771 |
| $`d'`$ | 5,900 | 5,550 | 5,500 | 4,170 | 3,050 |

**Table 1.** Bits, rounded down.<sup>[computed](../../code/calc/bounds/group-bytes-dealt.py)</sup> At a fixed $`d'`$ the value rises with $`\sigma`$.

If the terms hidden from $`f`$ parties hold such a $`\mathbf{y}`$ of deviation 608 or 947, as in section 4 of GB, the commitment takes 153 or 155 bytes from each of nine honest signers in the mean, at $`d = 12{,}000`$.<sup>[computed](../../code/calc/bounds/group-bytes-dealt.py)</sup> Over several distributions of $`\mathbf{y}`$ the exceptional matrices add up. The companion result, that values that add need $`f + 1`$ senders, is proved in [plain sums](plain-sums.md#2-theorems).

*Credit.* Lemma 2, a leftover hash bound on a split ring, follows [Lyubashevsky, Peikert and Regev](../../references.md#lpr13) (section 7). The counts come from the sources cited in GB.
