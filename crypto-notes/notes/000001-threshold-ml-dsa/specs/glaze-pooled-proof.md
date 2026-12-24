# The batch proof of the pooled pick: specification

This page defines the relation and the batch proof for the pooled pick. They form steps 2 through 5 of [the pooled pick](../proofs/glaze-pooled-pick.md#protocol). These steps have a party fix its indices, draw its latents in the shells designated by a toss, prove them in one batch, and bind them to the computation on shares. [The proof of the pooled pick](../proofs/glaze-pooled-pick.md), [the bound on rounds](../proofs/lower-bounds/pick-rounds.md) and [the engine](glaze-pooled-engine.md) all make use of the relation, the shapes and the steps on this page. [The signer](glaze-pooled-pick.md) is specified elsewhere. Section 7 argues that the proof meets the premise that the pooled pick puts on it, in part as a sketch, and section 9 lists the inputs of a proof with the plays on dropped rules.

## 1. Conventions

$`P = 524{,}243 \cdot 2^{53} + 1`$, and $`\mathbb{E} = \mathbb{F}_P[x]/(x^4 - 3)`$ has 288 bits. An element of $`\mathbb{F}_P`$ takes 9 bytes, and bytes that encode a value of $`P`$ or more are refused. An element of $`\mathbb{E}`$ is its four coefficients. A draw of $`\mathbb{F}_P`$ reads 9 bytes and draws again when they encode $`P`$ or more. H_name is the hash of [Glaze's section 2](glaze.md) under the label glaze-pooled-proof/name, on parts with their lengths. Unless a width is named, a party takes 2 bytes, and the number of the group's row, a kind and the number of a tree take 1 byte each. Integers are little-endian in messages, in the parts of a hash and where they are read from its output. A vector $`f`$ of length $`2^k`$ is read in two ways: as the multilinear polynomial whose value at the bits of $`y`$ is $`f_y`$, and as the polynomial $`\sum_y f_yX^y`$. $`\mathrm{eq}(r, y)`$ is the product, over $`i`$, of $`r_i`$ or $`1 - r_i`$ as bit $`i`$ of $`y`$ selects.

A pool has $`n`$ nonces and a list of low inputs in the engine's order, each of a kind 0 to 5 (point, step, guard, fraction, exact test, coarse test). The engine's task fixes both. The range of a kind is that of low(e) in [the signer's Tables 2 and 4](glaze-pooled-pick.md#4-a-ready-pool), so it ends at 524,243 times $`2^{36}`$, $`2^{33}`$, $`2^{46}`$, 1, 1 or $`2^{41}`$. A *shape* $`(m, \ell)`$ is the first of (16, 15), (17, 15) and (18, 15) that holds $`n`$ nonces: these hold 253, 506 and 1,012 nonces, so a pool has at most 1,012. A *long column* has $`2^m`$ rows. It is cut into *short columns* of $`2^\ell`$ rows, and each short column into *blocks* of 256. The last block of each short column is uniform and enters no clause. The other rows are *used*, and place($`i`$) is the row of the $`i`$-th used one. Used block $`b \lt n`$ holds latent $`b`$, the next $`n`$ used rows hold the dithers, and the rest are fillers.

## 2. The relation

The row gives two values: $`\bar{m}`$, the mean of $`\Gamma`$ in steps of $`2^{-27}`$ (from 4,096 to 52,000), and $`D`$, the deviation of a dither in residues times $`2^{16}`$, with step / 2 + $`2^{32}`$ under $`2^{41}`$. In the code lines M0 stands for $`\bar{m}`$.

```text
spread = 4 M0^2 // 25      floor = ceil(3 M0 2^16 / 100)      top = 54 M0 2^16 // 10      least = isqrt(81 M0 2^29 // 100) + 1
sizes  = isqrt(25 M0 2^29)      H = ceil((2^29 + sizes // 2 + 2^21) / 2^14)      step = ((D + 2^44) >> 45) << 15
C[j]   = 2^17 cos(pi j / 256), rounded, by 512 rotations at 120 bits
a range [0, e) has L = max(2, ceil(bits(e - 1) / 15)) limbs with the weights 1, 2^15, ..., 2^(15 (L - 2)) and w = (e - 2^(15 (L - 1))) / (2^15 - 1),
         rounded up, or down for the slack at a root;   to split x take min(x // w, 2^15 - 1) as the last limb
```

**The table** has a row $`(a, \mathrm{lo}_a, \mathrm{hi}_a, 0)`$ for each $`a \le 188{,}163`$, with $`\mathrm{lo}_a = \lfloor 2^{44}Q((a + \frac12)2^{-14})\rfloor`$ for the upper tail $`Q`$ of the normal distribution, $`\mathrm{hi}_a = \mathrm{lo}_{a-1}`$ and $`\mathrm{hi}_0 = 2^{43} - 1`$. Then come the rows $`(v, 0, 0, 1)`$ for $`v \lt 2^{15}`$, $`(v, 0, 0, 2)`$ for $`v \lt 2^{12}`$ and $`(v, 0, 0, 3)`$ for $`v \lt H`$. Of the $`2^{18}`$ places, row $`i`$ stands at place($`i`$), and all other places repeat row 0. The columns of counts hold these places in order. An honest party writes the count of row $`i`$ at place($`i`$) and zero at the other used places, though no clause asks for these zeros. No value $`2^{44}Q`$ over one half lies within $`2^{-24}`$ of an integer, so every program that gives $`Q`$ within $`2^{-70}`$, cut at zero, gives this table.<sup>[computed](../code/calc/variants/pooled_batch_terms.py)</sup>

| Tree | Long columns | Others |
|-|-|-|
| 1, before the toss | $`J`$, the index; $`s`$, the side column | none |
| 2, after the toss | $`b`$, $`a`$, lo, $`d_1`$, $`d_2`$, $`d_3`$, $`d_4`$, $`u'`$, $`r_1`$, $`r_2`$, and $`2^{18 - m}`$ columns of counts | over $`\mathbb{E}`$: a mask $`\mathsf{M}`$ of length $`2^\ell`$, the pads $`\pi`$ and a mask $`\mathsf{M}'`$ of their length |

**Table 1.** The columns.

The side column holds limbs, by used places: $`\kappa_0 - \mathrm{least}`$ and $`\kappa_i + 2^{29}`$ in $`[0, 2^{30})`$; 128 errors $`\epsilon_i + 2^{25}`$ in $`[0, 2^{26})`$; $`\Gamma_i + 2^{17}`$ in $`[0, 2^{18})`$ for $`i = 1, \dots, 127`$; one slack in $`[0, 2^{30})`$; 128 slacks in $`[0, \mathrm{top} - \mathrm{floor}]`$; four masks $`\mu_k`$ in $`[0, P)`$; one limb $`e_n`$ for each dither; each low input, in the range of its kind; and zeros. $`\kappa`$, $`\epsilon`$ and $`\Gamma`$ are their own conjugates, with $`\Gamma_0 = \bar{m}`$. Put $`g = (1 - 2b)a`$ and let $`\sigma`$ be the shift of each row. The clauses are these.

```text
each used row:   (R1) b (b - 1) = 0          (R2) W (W + 2^44) = 0  for  W = 2^43 b + lo + d1 + 2^15 d2 - J - sigma
                 (R3) the table holds (a, lo, lo + d1 + 2^15 d2 + d3 + 2^15 d4, 0);   d1, d2, d3, d4, r1 and s under tag 1;   u' under 2;   r2 under 3
each latent:     (R4) kappa g = 2^30 (u' - 2^11) + 2^15 r2 + r1 - 2^14 H     modulo P and X^256 + 1
the key:         (R5) kappa^2 = 2^29 Gamma + epsilon       (R6) 2 (Gamma_1^2 + ... + Gamma_127^2) + slack = spread
                 (R7) 2^16 M0 + sum over i of C[(2k + 1) i mod 512] Gamma_i = floor + slack_k     for k < 128
the link:        (R8) t_k = sum of alpha_(k,n) beta_(k,j) u_(n,j) + sum of lambda_(k,i) x_i + mu_k     for k < 4
                      u = u' - 2^11;   x runs over the dithers  step g + e_n + 2^15 r1 + 2^30 u' - 2^41,  then Gamma_1..127, then the low inputs
```

(R2) says that the carry of $`J + \sigma`$ is a bit, and by (R1) and (R3) $`S`$ lies under $`2^{44}`$. All rows take $`D`$ = Cz of [the signer](glaze-pooled-pick.md#2-rows). At that $`D`$, a dither divided by its deviation lies within 0.93 steps of $`2^{-14}`$ of its $`g`$. So $`g`$ lies on the grid $`2^{-14}`$ and $`\kappa`$ on $`2^{-28}`$, and $`u`$ is within $`H/2^{16}`$ steps of $`\kappa g`$: 0.506 to 0.515 on the rows. Ranges that round up pass their ends by under $`2^{15}`$. $`\kappa^2`$ meets $`\Gamma`$ within $`1.001 \cdot 2^{-31}`$, and $`\Gamma`$ lies from $`0.03\bar{m}`$ to $`5.4\bar{m}`$ at each complex root, within $`3 \cdot 10^{-5}\bar{m}`$ for the rounded cosines. A low input passes its end by under $`2^{15}`$. The dealer tests (R5) to (R7) with each value in its range, in [Design](glaze-pooled-pick.md#3-keys); it takes a slack at a root only up to the largest sum of its limbs, which lies under top − floor by less than $`2^{15}`$. The dealer also tests the ranges of $`\kappa`$ and $`\kappa_0 + 2\sum_{i=1}^{127}\lvert\kappa_i\rvert \le \mathrm{sizes}`$ on the rounded root. So no party finds a miss after the deal.

## 3. Draws

```text
List:    a secret (32 bytes);   J = the top 44 bits of 8 bytes, for each row;   e_n = 15 bits;
         a low input = below(524,243) times its power of two, plus its low bits;   mu_k;   the random blocks
Input:   for each used row  S = (J + sigma) mod 2^44;   g~ = the normal value of Glaze's section 6, with no redraw under 2^96, on 192 bits whose top 44 are S,
         the 56 bits after S are drawn three times on each row, and a mask takes the first draw that keeps the tail at 2^-100 or more (the third with its last bit set);   b = the top bit of S;   a = |g~| 2^14, rounded
         the gaps S mod 2^43 - lo_a and hi_a - S mod 2^43 give d1..d4
         u = kappa~ g~ rounded to 2^-12, with the root kappa~ of Gamma at 96 bits;   r1, r2 from (R4) over the integers, with the kappa of Design (section 3 of the signer's specification)
         a dither = e_n + 2^15 down(y - e_n, 15) for y = ms(g', D, 120), where g' is g~ with 24 fresh bits under its 80, less half a step of 2^-80, at 104 bits (ms and down as in section 2 of the joined form);
           r1 and u' from its form in (R8), and r2 = 0;   fillers have u' = r1 = r2 = 0
         counts = how often each row of the table is looked up;   pads as in section 5;   M, M' and the random blocks
```

No other party repeats these draws, so the order and widths that these lines leave open are the implementer's choice, as long as each value is uniform on its range and reads bits of the coins that no other value reads. $`\mu_k`$, the random blocks and each coefficient of $`\mathsf{M}`$, $`\mathsf{M}'`$ and the pads that section 5 does not form are draws of $`\mathbb{F}_P`$. The nonce reads $`\tilde{g}`$ and $`\tilde\kappa`$, never their roundings. A party that finds a value out of range opens this one verdict and ends the pool.

## 4. Trees

A short column is the polynomial of its entries. In a code with $`2^{\ell + \varrho}`$ points, point $`p = 2^\ell s + i`$ is $`w^{s + 2^\varrho\mathrm{rev}(i)}`$, where $`w = 3^{524243 \cdot 2^{53 - \ell - \varrho}}`$ has that order and rev reverses $`\ell`$ bits. We call $`\varrho`$ the rate. Leaf $`p`$ holds the values of all short columns at point $`p`$, by long column and then by part, and then the four coefficients of $`\mathsf{M}`$, $`\pi`$ and $`\mathsf{M}'`$. A leaf or a node is 48 bytes of SHAKE256 on a block of 136 bytes (the label glaze-pooled-proof/leaf or glaze-pooled-proof/node, with zeros to 72 bytes, then a context of 64 bytes) followed by its bytes. The bytes of node $`i`$ are the digests $`2i`$ and $`2i + 1`$ of the level below. An opening lists the missing siblings by level, from the leaves up, in rising order.

```text
ctx_i = H_context(pool, party, i)       z_i = a draw of E from H_outside(ctx_i, root_i)
v_i   = the long columns of tree i, joined in order as one polynomial, at z_i       listed_i = 48 bytes of H_listed(ctx_i, root_i, v_i)
```

## 5. The argument

The state starts as H_statement(pool, view, numbers, kinds), where the view is that of step Prove and numbers holds party, $`n`$, $`m`$, $`\ell`$ and $`\varrho`$ (4 bytes each), $`\bar{m}`$ (8), $`D`$ (16) and the four sums. At each word draw, at the end of each round and each time it serves as a context, the state becomes H_transcript(state, all bytes sent since), also when none were sent. The values of one draw come in order from one stream H_challenge(state), and those of a point from bit 0 up.

**Pads.** A *padded* message is the value plus the next unused pad. So the verifier holds each value as a constant plus a sum of pads, and each of its tests is a linear *condition* on $`\pi`$. The vector $`\pi`$ has one pad for each message, then $`x_i, y_i, c_i = x_iy_i, a_i`$ for each of 57 products, then $`c' = \sum_ia_iy_i`$, then 87 free values. For a *product* of two held values $`A`$ and $`B`$ the prover sends $`X = A + x_i`$ and $`Y = B + y_i`$. Two conditions tie them, and the product is $`XY - Xy_i - Yx_i + c_i`$. A *round* of degree $`d`$ with base $`B`$ and mean $`\mathsf{m}`$ sends $`d`$ padded coefficients of $`B + \sum_ka_k(X^k - \mathsf{m})`$, takes a challenge $`r`$ and keeps the value at $`r`$. Rounds bind the top bit first.

```text
 1  send root_1, v_1, root_2, v_2;  test both listed digests;  draw alpha, beta;  a row (v0, v1, v2, tag) has the denominator alpha - v0 - beta v1 - beta^2 v2 - beta^3 tag
 2  Fractions.  2^19 leaves p / q:  leaf x < 2^18 is -count(x) over the row at place x;  leaf 2^18 + x, for x < 2^m, is the sum of the nine fractions of (R3);
    on random blocks p = 0 and q stays;  other leaves are 0 / 1.  Node x of a layer of 2^k nodes adds the nodes x and x + 2^k below, with no division.
    For k = 0..18:  draw lambda (at k = 0 it is 0, with no draw);  claim = p + lambda q (0 at k = 0);  k rounds of degree 2 with base claim and mean rho_i, on
    (p0 + lambda q0) q1 + p1 q0 under eq over the lower bits;  send p0 + lambda q0, p1, q0, q1 padded;  two products give the condition;  draw rho_k and interpolate
 3  Roots.  draw r (m - 8), s (8), eta, theta;  w_b = eq(r, n) on the block b of latent n, else 0;  send the slack of (R6) padded;
    8 rounds of degree 3 (base claim / 2, mean 1/2) over the roots psi^(2k+1), psi = 3^(524243 2^44) of order 512, on
    eq(s, k) (kappa (G + eta kappa) - V - eta epsilon - eta 2^29 Gamma) + theta Gamma^2,  with claim 256 theta (M0^2 + spread - slack),
    G and V the sums by w of g and of the right side of (R4);  send kappa, G, V, epsilon, Gamma at the point padded;  two products give the condition
 4  Rows.  draw lambda, two weights for (R1) and (R2), two for v_1 and v_2, six for the values of step 3 in the order sent, four for (R8), and theta', whose powers from 1 on weigh (R7).
    m rounds of degree 10 (base claim / 2, mean 1/2) on the sum of:  eq(rho, x) times the leaves' p + lambda q, the counts and both conditions off random blocks;
    each weight times its linear form in the columns (of degree 2 where it reads g);  z_i^x times the columns of tree i
 5  send each long column at the point, in the order of Table 1, and M at its lower l bits, padded;  17 products give the last condition;  draw gamma, one for each long column
    h = M + the sum of gamma_c eq(top bits of the point, part) times short column (c, part);   send h at the lower bits in the clear, with its condition
 6  draw eta_i, all from one stream;  send o_i = eta_i x_i - a_i in the clear, each with its condition;  add the condition  sum eta_i c_i - c' - sum o_i y_i = 0;
    draw sigma, whose powers from 0 on join all conditions, in the order in which they arose, to <A, pi> = a;  send nu = <A, M'>;  draw e;  send e pi + M' whole;  test its product with A against e a + nu
 7  Levels (fold, rate, positions, work) = (3, 5, 71, 18) and (l - 12, 6, 59, 18), for h with the weight eq at the lower bits of the point and the claim sent in step 5:
    cut h by its top bits into 2^fold columns, commit as in section 4 at their length and this rate, under the context state, with four coefficients for each column in turn;
    send the root;  draw z, send h(z);  open the tree before (step 8);
    draw xi;  add xi h(z) and xi^(i+1) times the value at point i = 1, 2, ... to the claim, and their powers to the weight;  fold rounds of degree 2 on h times the weight
    (base claim / 2, mean 1/2), in the clear
    after the last level send the 512 entries of h;  open the last tree, test its values against h, and test the claim
 8  Opening a tree:  a counter (4 bytes; the prover takes the least) whose hash, as a node with the label glaze-pooled-proof/work under the context state, has its lowest bits of work zero;  draw the named count of positions, 8 bytes each
    modulo the count of points, sort them and drop repeats;  send leaves and then nodes.  Trees 1 and 2 open in turn and share 87 positions after 20 bits of work, at rate 4:
    each gives h at its point by step 5, and e pi + M' must hold there.  A later tree gives the folded h by eq over its folds.
```

A condition is the held value or the claim less what is sent or formed for it; the sign matters because $`\nu`$ reads it. A condition of the form $`c + \langle A_j, \pi\rangle = 0`$ gives $`A_j`$ to $`A`$ and $`-c`$ to $`a`$. The claim of step 4 is $`p + \lambda q`$ plus each weight times its value, where (R1), (R2) and the left side of (R7) less its right side have the value zero. From it are taken $`\lambda`$ times the part of $`q`$ that the table's rows and the leaves 0 / 1 give, and the weighted constants of the linear forms, so these stand in no round. A product first adds the condition on $`A`$, then the one on $`B`$. In step 2 the products are $`(p_0 + \lambda q_0)q_1`$ and $`p_1q_0`$, and in step 3 $`\kappa(G + \eta\kappa)`$ and $`\Gamma\Gamma`$. In step 5, for the denominators $`D_1, \dots, D_9`$ in the order of shell, $`d_1`$ to $`d_4`$, $`u'`$, $`r_1`$, $`r_2`$ and $`s`$, they are $`q_i = D_{2i - 1}D_{2i}`$ for $`i = 1, \dots, 4`$, beside the sums $`p_i = D_{2i - 1} + D_{2i}`$; then $`p_aq_b`$, $`p_bq_a`$ and $`q_aq_b`$ for $`(a, b) = (1, 2), (3, 4), (1, 3)`$, which replace $`p_a`$ and $`q_a`$; then $`D_9`$ times $`\rho_{18}\prod_{i=m}^{17}(1 - \rho_i) \cdot (\mathsf{u}p_1 + \lambda q_1)`$ (for the last point $`\rho`$ of step 2, the $`\lambda`$ of step 4, and $`\mathsf{u} = 1 - \prod_{i=8}^{\ell - 1}r_i`$, which marks the used rows at the point $`r`$ of step 4); then $`b(b - 1)`$, $`W(W + 2^{44})`$ and $`(1 - 2b)a`$. In the rounds of step 4, eq reads $`\rho_0, \dots, \rho_{m-1}`$; the leaves and each column of counts carry eq of their upper bits, while (R1) and (R2) carry their weights in place of this second factor; and $`\mathsf{u}`$ is a factor of its own on $`p`$, the counts and both conditions. Refuse a proof of more than $`2^{19}`$ bytes, and a row whose step of the dither is under $`2^{41}`$. The proof is all messages in order; refuse bytes left over.

## 6. Steps

A party starts from a session of the engine that passed its final check. It refuses kits that name another identifier, last digest, group, set, party, entry or count, or a $`\log_2K`$ or radices other than those of its row. The group's name g holds the public key, $`\mathbf{t}_0`$, $`\mathbf{u}_0`$, the record of the row and the digest of the file. It stands in the engine's task, and so in the pool's identifier, and in the first view, and so in the toss. The view starts as H_start(g, row, identifier, last digest) and becomes H_view(view, request) at each step, with the sums alone at Check. The coins are H_coins(identifier, hedge(16 + step, view, 32 fresh bytes)), for the hedge of [the signer's section 3](glaze-pooled-pick.md), with steps counted from 0 in Table 2. Fresh bytes that are all zero are refused. Lists go in the order of the set, and a request with bytes missing or left over is refused. The request of List is empty, and each step reads the view after its own request, except the tests of proofs at Check. A padded share adds a draw of H_pad(pair key, identifier, view) toward each higher member and takes one off toward each lower one. The mask of the input $`\Gamma_i`$ is $`G_i`$, so its summed input also gives the products.

| Step | Request | Tests | Reply, with bytes |
|-|-|-|-|
| List | none | the clauses on the key | listed_1 and H_toss-commit(identifier, party, secret), 112 |
| Toss | all entries | own entry | the secret, 32 |
| Input | all secrets | own secret; each opens | listed_2, then each input less its mask, padded: latents, dithers, $`\Gamma`$, low inputs, $`\mu`$ |
| Prove | all listed_2, the sums | own entry; the algebraic tests of the own proof, before it leaves; trees and pads are then wiped | $`t_1, \dots, t_4`$ and the proof |
| Check | all $`t`$, then $`T - 1`$ proofs after their lengths (4) | own $`t`$; each proof | $`\delta - \phi`$, padded, 36 |
| Pledge | the sum | | H_check-commit(identifier, party, salt and three padded shares), 64 |
| Open | all commitments | own commitment | the salt and the shares as committed, 59 |
| Finish | all openings | own opening; each opens; three zero sums | none; the pool is ready, and last is the view |

**Table 2.** The toss is H_toss(view) at Input. A party's shifts are 6 bytes modulo $`2^{44}`$ for each of the $`2^m`$ rows, from H_shifts(toss, party). The weights of (R8) are draws of $`\mathbb{F}_P`$ from H_link(view) at Prove: all $`\alpha`$, all $`\beta`$, all $`\lambda`$, each by $`k`$.

At Check the four values $`\sum\alpha\beta[u] + \sum\lambda[x] + [\mu_k] - \sum_it^{(i)}_k`$ are claimed to be zero and are not opened. $`\delta`$ is two sums of their MAC shares under eight weights in $`\mathbb{F}_{P^2}`$ from H_check(view), by $`k`$ and then by sum, and its four values are both coordinates of the first sum and then of the second. The salt is the first 32 bytes of the coins. The shares at Pledge are the product plus the reported sum times the keys, for each of the cover's three values. Each step runs once and in order, and each failure ends the pool.

## 7. Why it meets Premise B

The lemmas below give the parts of [Premise B](../proofs/glaze-pooled-pick.md#setting-and-premises) on the relation and on honest proofs, and the argument for soundness, extraction and zero knowledge is a sketch, for exact draws. Hashes are random oracles throughout, each under its label and against classical calls. Corruption is static, $`Q_h`$ counts all calls, those of honest parties too, and honest parties keep the rules of Tables 2 to 4. Leaves, nodes and work are plain SHAKE256; their inputs begin with a label and zeros, and their lengths differ from those of ML-DSA's challenges, so we treat them as oracles of their own. Pools have distinct identifiers, so no honest party uses a context twice. The figures are computed by [one script](../code/calc/variants/pooled_pick_batch.py) for the relation and [one](../code/calc/variants/pooled_batch_terms.py) for the error terms.

**Lemma B1 (the clauses hold over the integers).** On values that meet (R1) and (R3), both sides of (R4) to (R7) lie under $`P/2`$ in size, and $`S = 2^{43}b + \mathrm{lo} + d_1 + 2^{15}d_2`$ is an integer in $`[0, 2^{44})`$.<sup>proof</sup> *Proof.* Each limb, $`a`$, lo, $`u'`$ and $`r_2`$ has its range from the table. The largest side is $`\kappa^2`$, under $`2^{68.3}`$. A row is looked up under $`2^{22}`$ times, so no sum of fractions vanishes by a multiple of $`P`$. $`\square`$

**Lemma B2 (the index needs no range).** Fix any $`J \in \mathbb{F}_P`$ and draw $`\sigma`$. Each $`S \in [0, 2^{44})`$ meets (R2) for at most one $`\sigma`$, and each $`\sigma`$ admits at most one $`S`$. (R2) holds modulo $`P`$ only. So $`S`$ takes each value with chance at most $`2^{-44}`$, jointly over the rows, and by (R3) $`a`$ names a cell of the grid that meets this shell.<sup>proof</sup> *Proof.* (R2) says $`S - \sigma \in \{J, J - 2^{44}\}`$. Two solutions for one $`\sigma`$, or for one $`S`$, would differ by $`2^{44}`$. Each solution is $`S = (J_0 + \sigma) \bmod 2^{44}`$ for the centred residue of $`J`$ taken modulo $`2^{44}`$, so an index out of range acts as one in range with forced failures. $`\square`$

A cheater's $`g`$ is thus within $`2^{-15}`$ of a value in its shell, and a shell is wider than a cell only in tails of probability under $`2^{-32}`$. Sixteen dithers at the top of their room and one honest one pass $`\ln 1.016`$ with probability under $`2^{-84}`$.<sup>[computed](../code/calc/variants/pooled_pick_batch.py)</sup>

**Soundness, extraction and zero knowledge** come with an error of $`Q_h(2^{-192} + 3h2^{-256}) + 2Q_h^22^{-384}`$ for $`h`$ honest signers.<sup>sketch; terms [computed](../code/calc/variants/pooled_batch_terms.py)</sup> The calls to the oracle give the word under a root. At most [97](../code/calc/variants/pooled_batch_terms.py) tuples of code words lie close to it, and the value at $`z_i`$ leaves at most one. This matters for tree 1: without it a cheater would choose among several index vectors after the toss. On a toy with two code words under one root, a cheater did so in 1 of 1 plays.<sup>[measured](../code/calc/variants/pooled_batch_toy.py)</sup> The play needs all positions inside the half of the tree that holds the chosen word, which takes $`2^{19}`$ calls on the toy and $`2^{107}`$ at full size. "Close" means agreement on a share $`(1 + \frac1{64})2^{-\varrho/2}`$ of the points of a code at the rate $`\varrho`$. The draws that join or fold columns rest on mutual correlated agreement of Reed–Solomon codes at this agreement, with the count of [Dao, Kominers and Thaler](../references.md#dkt26), and err with chance under $`2^{-244}`$ each. The largest error of one draw is that of the 87 positions after 20 bits of work, $`2^{-192.05}`$. The term for seeds stays under the $`Q_h2^{-251}`$ of Premise B up to $`h = 10`$. The simulator serves an honest party whose columns meet the relation. It reads only the statement, whose four sums the masks $`\mu_k`$ make uniform, lists roots of random digests, draws each message uniformly and sets only the leaves that open, all under this party's contexts. The extractor at a cheater's place reads calls under the contexts of that place only, where nothing is set, so it works beside simulated proofs. A proof that is accepted at an honest place on a digest that this party listed has the statement of the party's own proof, and none is accepted before it: only leaves that have opened have an input, and the 87 positions of another statement all fall among them with chance $`(87/2^{19})^{87} \lt 2^{-1092}`$ per call. A short column shows 87 values and at most four more through $`v_i`$, which its 256 top coefficients make uniform, as the 87 free values do for $`\pi`$. Finding the columns of tree 1 before its proof takes [a list decoder](../references.md#gs99), at up to $`2^{67.1}`$ products with [Koetter's interpolation](../proofs/aggregate-rounds.md#6-theorem-1-and-its-proof).<sup>[computed](../code/calc/variants/pooled_batch_terms.py)</sup>

**Lemma B3 (an honest proof).** It fails with chance under $`2^{-112}`$ over $`2^{68}`$ nonces of one party.<sup>proof, with [computed](../code/calc/variants/pooled_batch_terms.py) constants</sup> *Proof.* The sampler errs by $`2^{-80}`$ and edges of cells keep $`2^{-68}`$ from the edges between shells, and the cut lies at 188,162.7 steps, so the row of $`a`$ holds $`S`$. The rounding of $`\tilde{g}`$ moves $`\kappa g`$ by at most half of sizes. The rounding of $`\tilde\kappa`$ has length at most 8 steps, so its product with $`\tilde{g}`$ passes $`2^{21}`$ only 16 deviations out, and $`u`$ leaves 12 bits only 25 out. The prover divides by 171 challenges, and it finds no counter with chance $`e^{-4096}`$. Nothing else can fail on a key that the dealer tested. $`\square`$

A dither is the rounding of a normal value to a coset of $`2^{15}\mathbb{Z}`$ with a uniform offset. A cell is $`2^{-40}`$ deviations wide and holds $`2^{64}`$ points of $`g'`$, and the sampler's error is smooth between the tails $`2^{-k}`$. Two roundings put its centre at half a residue, which is $`2^{-56}`$ of [the deviation](../code/calc/variants/pooled_batch_terms.py) of $`2^{55.1}`$ residues. So elsewhere the masses at $`z`$ deviations differ from those of the normal distribution on the integers by a factor within about $`\lvert z\rvert2^{-56} + 2^{-60}`$ of one, which reads no key.<sup>estimated</sup> A difference between the proved values and the inputs survives the four sums with probability $`(2/P)^4`$.

## 8. What the caller must ensure

A party starts only from its own output of a session that passed under its own g, for a set and row on the dealer's list, and builds the shape and the kinds itself, from its own task. It gives 32 fresh secret bytes at List, Input and Pledge, and wipes them after the call. It never copies or restores its state, and it uses the pool only after Finish. No branch, index or division may depend on $`J`$, $`\tilde{g}`$, $`\kappa`$, $`\Gamma`$, a low input, $`e_n`$, the fresh bits of $`g'`$, a count, a pad, a mask, a random block, a share of a kit, a pair key, the name of the entry, or the secret of the toss or the opening of the pledge before it is sent. So a prover forms lo and hi from a scan of all 368 anchors and a series, and counts with a sorting network. A copy of a party that gives a second proof on one pair of trees reuses all pads and shows the witness.

## 9. Inputs of a proof, and what dropped rules give away

[Table B of the proof](../proofs/glaze-pooled-pick.md#inputs) gives the inputs of steps 2 to 5. Table 3 opens its test on proofs, and Table 4 lists the rules for the party that makes one. A verifier keeps no state of its own, no test of a verifier reads a secret, and a refusal ends the pool.

| | Step of section 5 | What comes in | Read as | Source and test |
|-|-|-|-|-|
| 1 | all | $`n`$, shape, rate, counts of positions, bits of work, $`\bar{m}`$, $`D`$, kinds, table, cosines | formed | from the own task and row; none of this comes from the proof |
| 2 | | pool, party, both contexts | formed | the own identifier; the party at the place of the proof |
| 3 | | both digests, view, shifts, weights of (R8) | formed | the lists kept at Toss and at Prove, at this place; shifts from the own toss, for the party of this place; the own view at Prove |
| 4 | | four sums | tested | under $`P`$; they enter the first state and (R8) |
| 5 | | length, bytes | tested | at most $`2^{19}`$; each field has the length that the shape and the positions give; none is missing or left over; each element is under $`P`$ |
| 6 | | each challenge | formed | from the state, which reads the statement and all bytes sent before |
| 7 | 1 | roots, $`v_1`$, $`v_2`$ | tested | they hash to the kept digests under the contexts; the values enter step 4 |
| 8 | | $`z_1`$, $`z_2`$ | formed | from context and root |
| 9 | 2 to 5 | padded coefficients and values | free | each takes the next pad; a round has the degree, base and mean that the verifier forms |
| 10 | | $`X`$, $`Y`$ of a product | tested | each product takes the next triple, and a condition ties each value to its held value |
| 11 | 2, 3, 5 | the end of a sumcheck | tested | one condition for each layer, with the claim zero at the root, one for step 3 and one for step 4; weights, table, shifts and the mark of random blocks at the point are formed |
| 12 | 5 | $`h`$ at the point | tested | a condition ties it to the padded columns, and it is the first claim of step 7 |
| 13 | 6 | $`o_i`$ | tested | a condition each, and one on all triples |
| 14 | | $`\nu`$, $`e\pi + \mathsf{M}'`$ | tested | as many entries as pads; its product with $`A`$; its value at each position |
| 15 | 7 | root of a level | free | under the state as context |
| 16 | | $`h(z)`$, values at positions | tested | they join the claim under powers of $`\xi`$ |
| 17 | | coefficients of a fold | free | two, with the base that the claim gives |
| 18 | | last 512 entries | tested | the claim, and their values at the last positions |
| 19 | 8 | counter | tested | the bits of work, under the state as context |
| 20 | | positions | formed | from the state after the counter; sorted, each once |
| 21 | | leaves, nodes | tested | they give the root under the context of their tree, at the depth of its code |

**Table 3.** The verifier of one proof.

| | Step | What the party draws or sends | Rule |
|-|-|-|-|
| 22 | List, Input | coins | one stream for each step, from a seed on 32 fresh bytes from the caller |
| 23 | | the last block of each short column | 256 uniform entries, where 92 are needed |
| 24 | List | masks $`\mu_k`$ | uniform in $`\mathbb{F}_P`$, each in one sum |
| 25 | Input | $`\mathsf{M}`$, $`\mathsf{M}'`$, pads, $`x_i`$, $`y_i`$, $`a_i`$, 87 free values | uniform; a pad serves one message, a triple one product, and no condition reads a free value |
| 26 | | values out of range | one verdict, before anything of this step leaves |
| 27 | Prove | proof | one for a pair of trees, on one statement; its own tests pass before it leaves; trees and pads are then wiped |
| 28 | all | contexts, statement | they name pool and party |
| 29 | List | $`J`$, $`e_n`$, low inputs, the secret | uniform, as in section 3 |
| 30 | | the clauses on the key | one verdict, which never fires on the dealer's entry |
| 31 | Input | normal values, dithers | in the shells that the own shifts name, as in section 3 |
| 32 | Prove | counters | the least that shows the work |

**Table 4.** The maker of a proof.

| Rows | Rule dropped | What passes or shows |
|-|-|-|
| 1 | shape formed; tags | no position is asked, or a larger mean is taken; a limb among the latents |
| 2, 28 | the party in contexts, statement and shifts; the pool in contexts and statement, with the view, shifts and weights of row 3 | a simulated proof at a cheater's place; a proof of another pool (the four sums then end the pool in both) |
| 3 | digests, shifts, weights formed | indices chosen after the toss; shells named by the request; a false input |
| 4 | sums under $`P`$; in the statement; also (R8) | a second string; a proof on a false latent (the four sums end the pool); a second statement on honest digests, with a false input |
| 5 | no byte short or left; values under $`P`$ | a second string; a proof on a tree that names nothing |
| 6, 20 | a challenge reads the bytes before it (for $`\alpha`$ and $`\beta`$ also view and sums) | counts, coefficients, $`h`$ or $`e\pi + \mathsf{M}'`$ are fitted to it |
| 7, 8 | each digest; $`v_1`$, $`v_2`$; the point reads the root | a late tree; the other code word after the toss or the weights |
| 10 to 14, 16, 18 | each condition or test but $`h(z)`$ | a false latent, limb or triple |
| 11 | (R1), (R2), each of nine lookups, (R4) to (R8) | that clause is broken |
| 19; 21 | work; paths | a tree under the agreement, in 1 of 2 plays; fitted leaves |
| 22 to 25 | fresh seeds, with the own key of the hedge known; random blocks; $`\mu_k`$; $`\mathsf{M}`$, $`\mathsf{M}'`$, $`a_i`$, one pad for each message | indices, the side column, sums of inputs or $`\kappa`$ at a point |
| 27 | one proof; own test | $`\kappa`$ at two points and all pads; a latent value after a fault |
| 29; 32 | uniform indices; the least counter | the signs of $`\tilde{g}`$; bits of an index |
| Table 2 | order, own entry with the own secret, secrets, own sums, proofs, zero sums | a steered toss; a false input |

**Table 5.** What passes or shows with a rule, or a set of rules, dropped, at small sizes, with the engine and the check on MACs ideal. No play succeeds under its rule.<sup>[measured](../code/calc/variants/pooled_batch_toy.py) on a toy</sup> A coordinator can put trees of its own at an honest place and prove there under all rules; the honest parties then hold unequal views, and the four sums end the pool. The cap on length guards memory, $`h(z)`$ saves the size of a list as a factor in the error of the positions, and the free values hide the opened values of $`\pi`$.

## Credit

The lookups via layered sums of fractions are due to [Papini and Haböck](https://eprint.iacr.org/2023/1284). We pad the messages of a sumcheck and give a small proof about the pads, as [Longfellow](https://datatracker.ietf.org/doc/html/draft-google-cfrg-libzk-01) and [VEIL](https://eprint.iacr.org/2026/683) do. The levels of step 7 are in the style of [Ligerito](https://eprint.iacr.org/2025/1187) and [WHIR](https://eprint.iacr.org/2024/1586). A value outside the domain that picks one member of a list comes from [DEEP-FRI](../references.md#deep-fri) and [STIR](../references.md#stir), the mask $`\mathsf{M}`$ from [Aurora](../references.md#aurora), and the list decoder from [Guruswami and Sudan](../references.md#gs99). Triples are tested with the dot-product check of [Kales and Zaverucha](../references.md#kz22) (sections 2.5 and 2.6). That check is a variant of the sacrifice step of [SPDZ](../references.md#spdz), which [Baum and Nof](../references.md#baum-nof20) adapted to proofs.
