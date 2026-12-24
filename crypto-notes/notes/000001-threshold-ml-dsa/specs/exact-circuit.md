# The exact attempt as a circuit

This file specifies one attempt of ML-DSA-65 in which the rejection tests are evaluated on secret-shared values. Section 1 casts the attempt as an ideal algorithm. Section 3 casts it as a circuit over an arithmetic black box and follows the circuit with a list of the duties that an engine running it must meet against lying parties. [Yedoma's proof](../proofs/yedoma.md) uses the two tools of section 2, [the stateless signer's dealing](../proofs/stateless-dealing.md) takes the rounding of the commitment and the verdicts with their hints from section 3, and [the proof on Gyre's programs](../proofs/gyre-programs.md) runs the whole circuit on Gyre's engine. The idea is described in [the page](../ideas/test-hidden/exact-tests.md), and [the proof](../proofs/exact-tests.md) covers the ideal attempt. A [script](../code/calc/bounds/exact.py) constructs the circuit and evaluates it in the clear, with FIPS 204 as the reference.

## 1. The ideal attempt

Names and parameters are those of FIPS 204: $`q = 8380417`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = 261888`$, $`\beta = 196`$, $`\omega = 55`$. The parties share $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$, and $`\mathbf{A}`$ and all of $`\mathbf{t}`$ are public. Brackets mark hidden values, and brackets around a statement give 1 if it holds and 0 if not.

```text
Algorithm 1  Attempt(mu)
 1: [y] <- uniform on [-gamma1 + 1, gamma1]^1280
 2: [w] <- A [y]
 3: open w1 <- HighBits([w])
 4: ctilde <- H(mu || w1Encode(w1), 48);  c <- SampleInBall(ctilde)         in the clear
 5: [z] <- [y] + c [s1];  [r] <- [w] - c [s2]
 6: for each coefficient i of z: open a_i <- 1 if |z_i| < gamma1 - beta, else 0
 7: for each coefficient j of r:
 8:     open b_j <- 0 if |LowBits(r_j)| >= gamma2 - beta,
 9:                 else 1 + MakeHint(-(c t0)_j, r_j + (c t0)_j)
10: if some a_i = 0, or some b_j = 0, or more than omega of the b_j equal 2: return reject
11: open z;  h_j <- b_j - 1;  return (ctilde, z, h)
```

Lines 1 and 2 and most of line 3 can run before the message is known, but $`\mathbf{w}_1`$ is opened only after $`\mu`$ is fixed. The proof covers opening the marks $`a_i`$ and $`b_j`$ individually, so the verdict and the number of hints in line 10 are computed in the clear before $`\mathbf{z}`$ is opened. As in the proof, $`\mathsf{SampleInBall}`$ reads at most 256 bytes and returns a lighter challenge if they are exhausted; for a random hash this departs from FIPS 204 with probability $`2^{-425}`$ ([A.8 of Gyre](gyre.md#a8-duties-of-an-engine)). A signer repeats the attempt with fresh values until one is accepted, 5.14 times on average ([Kwiatkowski](../references.md#kwiatkowski26)).

## 2. Two tools

The first tool obtains both parts of the decomposition of $`w`$ from a single residue. Since $`32\gamma_2 = q - 1`$, the residue $`s = (q - 1)/2 - 16w`$, read in $`[0, q)`$, equals $`16\kappa + \mathsf{HighBits}(w)`$ with $`\kappa = \gamma_2 - \mathsf{LowBits}(w)`$ in $`[0, 2\gamma_2]`$. This is the masked Decompose of [Azouaoui et al.](../references.md#abc22) (Algorithm 7), in the form of [Coron, Gérard, Trannoy and Zeitoun](../references.md#cgtz23) (Algorithm 10), which [Quorus](../references.md#quorus) also uses. With $`e = (c\mathbf{s}_2)_j`$ and $`e' = (c\mathbf{t}_0)_j`$, both read centred, and $`u = \kappa + e`$, the tests of lines 8 and 9 become bounds on $`u`$:

- the coefficient passes exactly if $`197 \le u \le 2\gamma_2 - 197`$;
- a passing one sets a hint exactly if $`u \lt e'`$, or $`u \ge 2\gamma_2 + e' + [(\mathbf{w}_1)_j = 0]`$.

The second tool reduces a test on a hidden value to a test on a mask. A *mask* is a hidden $`R`$ uniform in $`[0, q)`$ whose 23 bits are shared too ([Damgård, Fitzi, Kiltz, Nielsen and Toft](../references.md#dfknt06)). The opening $`o = v + R`$ is uniform. For $`\vartheta_x = (o - x + 1) \bmod q`$, the value $`v`$ lies in the cyclic range from $`x`$ up to $`x'`$ if and only if $`R`$ lies in the range from $`\vartheta_{x'}`$ up to $`\vartheta_x`$. Hence

```math
[x \le v \lt x'] = [R \ge \vartheta_{x'}] - [R \ge \vartheta_x] + [\vartheta_{x'} \gt \vartheta_x],
```

and every test reduces to comparisons of the bits of a mask with public numbers. This is the interval test of [Nishide and Ohta, 2007](https://iacr.org/archive/pkc2007/44500343/44500343.pdf) (section 6.1), with the two comparisons combined linearly as in Rabbit ([Makri, Rotaru, Vercauteren and Wagh, 2021](https://eprint.iacr.org/2021/119), section 2.2); Quorus uses the same combination.

## 3. The circuit over an arithmetic black box

The engine holds elements of $`\mathbb{F}_q`$, applies linear maps at no cost, and supplies random bits, products and openings. One opening can show several small values, packed as the digits of one element: *22 to an opening* means 22 values in each. A *round* is one layer of bits, products or openings.

```text
Algorithm 2  Mask()
 1: draw bits [R_0], ..., [R_22];  [R] <- sum of 2^i [R_i]
 2: [P_j] <- [R_2j] * [R_2j+1] for j = 0, ..., 10                           11 products
 3: open AtLeast(R, q), 22 to an opening; if it is 1, drop this mask        18 products

Algorithm 3  AtLeast(R, thr), for a public thr < 2^23                       18 products, 4 rounds
 1: cut the bits into 11 pairs and the top bit; for each part, [above] and [equal]
    against the same bits of thr are linear in the bits and P_j
 2: in the lowest part, count equal as above
 3: join parts in a balanced tree, the lower half taking the larger share:
    above <- above_high + equal_high * above_low
    equal <- equal_high * equal_low, unless the join holds the lowest part
 4: return above at the root

Algorithm 4  Ahead()
 1: for each of 1,280 coefficients draw 20 bits as a number [U];  [y] <- [U] - gamma1 + 1
 2: run Mask() 4,376 times; keep the first 4,352 that stand, or start again
 3: [s] <- (q - 1)/2 - 16 A [y]
 4: for each of 1,536 coefficients, with a fresh mask R:
 5:     open D <- [s] - [R]
 6:     [wrap] <- AtLeast(R, q - D)                                         18 products
 7:     [B] <- [wrap] * ((1 - R_0)(1 - R_1) * (1 - R_2)(1 - R_3))           2 products
 8:     [E] <- [R mod 16] - [wrap] + 16 [B]

Algorithm 5  Respond(mu)
 1: open each E, five to an opening;  w1 <- (D + E) mod 16;  hash as in Algorithm 1
 2: for each coefficient of w, with a fresh mask R:
 3:     open o <- [s] - w1 + 16 [e] + [R]                                   hides v = 16 u
 4:     a <- 3152;  b <- q - 3152
 5:     g <- 16 e' if e' > 0, else 16 (2 gamma2 + e' + [w1 = 0]);  clamp g to [a, b] over the integers
 6:     [pass] <- [a <= v < b];  [hint] <- [a <= v < g] if e' > 0, else [g <= v < b]
 7:     [b_j] <- [pass] + [hint]                                            54 products
 8: for each coefficient of z, with a fresh mask R:
 9:     open o <- [z] + [R];  [a_i] <- [-524091 <= z < 524092]              36 products
10: open the b_j, 14 to an opening, and the a_i, 22 to an opening
11: decide and open z as in lines 10 and 11 of Algorithm 1
```

In Algorithm 4, $`s = D + R - q \cdot \mathit{wrap}`$ as integers and $`q \equiv 1 \pmod{16}`$, so $`D + E`$ gives the low four bits of $`s`$. In Algorithm 5, passing values of $`16u`$ fill $`[3152, q - 3153]`$, and failing ones fall in $`[-3137, 3136]`$ modulo $`q`$, outside that range.

An attempt takes 412,896 bits and products in all, in 13 rounds before the message and 7 after it, or 8 if it is accepted.<sup>[computed](../code/calc/bounds/exact.py)</sup> Each comparison runs its full tree, so the counts of bits and products do not depend on the inputs.

With an ideal engine the openings reveal nothing beyond the ideal attempt. Each $`D`$ and $`o`$ is uniform under its own mask, and each $`E`$ is determined by $`D`$ and the high bits. The flags of Algorithm 2 depend only on masks, so dropping a mask or starting again (probability about $`2^{-37}`$) reveals nothing and leaves the kept masks uniform. The remaining openings are the view and the signature of Algorithm 1. With an ideal engine the circuit is exactly the ideal attempt.<sup>[proof](../proofs/gyre-programs.md#3-the-textbook-circuit-is-good)</sup> Lemma 1 there gives the steps, for the form with triples, and [the script](../code/calc/bounds/exact.py) checks that the circuit agrees with FIPS 204.<sup>computed</sup>

Against lying parties the circuit is proved on [Gyre's engine](gyre.md), with each product after the message taken from a triple prepared in advance. There a forger against the circuit yields one in the stock game, for a typical matrix, once for each key generation and in addition to the engine's terms. Under an honest coordinator, with $`T`$ honest members that answer in time and hold approvals, false shares sent after the message are dropped.<sup>[proof](../proofs/gyre-programs.md#4-secret-tests-on-the-engine), Theorem B</sup> [Theorem A](../proofs/gyre-programs.md#2-the-engine-realizes-the-box) covers each good program; among its conditions, a good program has no product after the message. Neither theorem depends on the table below.

[Section 9 of the proof](../proofs/exact-tests.md#9-toward-an-engine) says what an engine owes. Key generation is the engine's: it gives the key its stock distribution and a uniform seed $`\rho`$ that nobody chooses, since a choice among $`m`$ seeds multiplies the bound by $`m`$. A restart of the engine depends only on coins that are independent of $`\mathbf{y}`$ and the key. The table details the other duties for an engine on sharings of degree $`f`$, with at most $`f`$ corrupt parties and $`T \ge 2f + 1`$, each with what a breach reveals, and [section 5 of Gyre's programs](../proofs/gyre-programs.md#5-which-rule-meets-which-duty) names the rule of the engine that meets each. Most duties have a common cause. An attempt may have $`T + f`$ holders and continue with any $`T`$ of them, and one honest share together with $`f`$ corrupt ones opens a value, so everything that one honest holder can be induced to send must be safe when the others continue without it. Eight attacks at full size among four holders ($`f = 1`$, $`T = 3`$) each omit one duty, taken from the seven rows marked in the last column. Each recovers the key in 2 of 2 runs, and none does when all duties are met.<sup>[measured](../code/calc/security/attacks-exact-tests-duties.py); sketch for the other rows</sup>

| Duty | A breach shows | Played |
|-|-|-|
| After the message a party opens nothing until all honest parties hold the same message and the same earlier openings: before the values $`E`$, before the values $`o`$ and before the marks and $`\mathbf{z}`$ | two forms under one mask, whose difference gives $`\mathbf{s}_1`$ or $`\mathbf{s}_2`$ in one attempt | yes |
| A party takes part in no product until all honest parties hold the same checked values of each opening that it reads, the masked values of products and factors among them | two views of $`o`$ under one set of product masks, which give the mask and $`\mathbf{z}`$ of a rejected attempt | — |
| No share leaves on a value that reads a reply until $`T`$ holders of the attempt have echoed that reply, each once, under the names of attempt, round and sharing; headers, dealers and holders are echoed in this way before the first share leaves, and replies to late products count as replies. Pads that read the view and a group of $`2f + 1`$ or more holders, as in [B.3 of Gyre](gyre.md#b3-products), serve in place of these echoes before the message if a use still waits for $`T`$ echoes of one view; after the message, in the rounds of a check too, they serve only in groups of $`T`$ or more, since for $`T \gt 2f + 1`$ two groups of $`2f + 1`$ need not share an honest holder | a false flag, under which a holder's next openings give the differences of the masks, and the first signature the key; a second header that fits a shifted point, which gives the bit under a square | yes |
| No share or part leaves before the holder has tested its dealt points against polynomials of degree $`f`$ that lie under the view, as in [B.2 of Gyre](gyre.md#b2-hello-and-dealing) | a point shifted by a known value, which gives the bit under a square | yes |
| A product of shares that opens whole is summed under pads or a fresh sharing of zero of degree $`2f`$, and so is a product under a mask unless the mask is a uniform sharing of degree $`2f`$ | bare points of a square, which give its root | yes |
| Each party computes $`\mu`$ from the message, all use the key's own $`\mathbf{A}`$ and $`\mathbf{t}`$ and one sharing of the key, which the view names from the first step of the attempt, so that an attempt made under one key or sharing is refused under another, and at most $`T + f`$ parties hold the values of an attempt | values of an attempt made under one key or sharing, used under another | yes |
| All bits, masks, products and openings made ahead pass the engine's check before $`E`$ or any $`o`$ opens, and each later value, the marks among them, opens only when every earlier product and opening of the attempt has passed. The check holds against a cheater who saw the true values, and runs on a challenge that is drawn after the values that it checks, over an extension field: over $`\mathbb{F}_q`$ alone its error is $`2^{-23}`$, which a cheater meets by grinding the hash | a mask known but for one of 24 values, after which $`D`$ and $`o`$ give $`c\mathbf{s}_2`$ | yes |
| A check that fails ahead of the message voids every value of the attempt and of its pools, the nonce among them, and values made ahead are disclosed only on the votes of $`T`$ of their holders, and no holder both votes and echoes toward a use, as in [B.4 and B.5 of Gyre](gyre.md#b4-check-and-lock) | a kept $`[\mathbf{y}]`$ under new masks, which loses $`\mathbf{s}_2`$ at the first signature | yes |
| An approval by a party's caller names the message and the sharing with its holders, a host holds one sharing for each name, and the name comes from the holder's own run of key generation or the share from the true dealer alone, on an authenticated link | [a false record under a known key](definitions.md#dealt-and-imported-keys) that came first, whose true point the openings of a batch give | — |
| An attempt is spent when the first echo of a message leaves, also after a restart. So it lives in the memory of one process, or a holder records on disk each reply that it takes before anything leaves on it, and each echo and vote before it leaves, and keeps these records until the values of the attempt, and all that its vote covers, are erased. A holder without these records or that memory takes no further part in the attempt and votes for no disclosure, of a batch or a pool, that reaches one of its values. A vote names what it discloses, no party joins twice under the name of an attempt, batch or pool, also after a restart, and a holder that is cloned or reset counts as corrupt. A holder echoes once and only an approved message, naming the attempt, its view, $`\mu`$ and the sharing, and no share of $`E`$ leaves a holder before $`T`$ holders, itself among them, have echoed its message on its view. Each later agreement by echoes is counted in the same way, and a holder echoes once in a round | a holder that has lost its records filling a group of $`2f + 1`$ on a false flag, which gives the differences of the masks, then $`\mathbf{y}`$ and the key | — |
| On an engine that multiplies after the message, a check that fails there ends the attempt with no disclosure and no replay, so nobody is blamed after the message and a cheater can end each attempt | a disclosure, which gives $`\mathbf{z}`$ and $`c\mathbf{s}_2`$ | — |
| A party releases its share of $`\mathbf{z}`$ only on its own verdict, uses each nonce for one attempt and each mask for one opening or product, and erases all values of the attempt with it, never showing them for an audit | shares of the nonce, of $`s`$ or of the masks, those of products among them, which stay worth the key after a signature or a rejection | — |

When every product after the message is taken from a triple prepared in advance, no check follows the message, and under an honest coordinator each round completes whatever the other parties send, outside the stops that Theorem A pays, once $`T`$ honest members have locked, take deliveries from the coordinator alone, answer in time and hold approvals.<sup>[proof](../proofs/gyre-programs.md#4-secret-tests-on-the-engine), Theorem B (b)</sup>

The agreements and checks add rounds to those of the algorithms. With triples prepared in advance, the circuit multiplies only before the message and afterwards opens only plain values, which is the form proved on Gyre's engine. For any other engine, and for one that multiplies after the message, the duties in the table are a sketch: the list is not proved complete, and it does not replace a proof that the engine realizes the box. The algorithms here are programs for the box and take no input from another party, so this file has no [table of inputs](definitions.md#descriptions-inputs-and-parameter-sets); that table belongs to the engine.
