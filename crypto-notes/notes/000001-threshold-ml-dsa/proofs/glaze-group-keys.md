# A key on small groups: a bound, the key and the theorem

Below are the key on seeds of small groups described in [Glaze on a key of small groups](../ideas/test-hidden/glaze-group-keys.md) and its proofs. Theorem 1 bounds the least factor $`F`$ of a sharing whose seeds are each held by a group of at most $`h`$ parties. For $`f = T - 1`$, $`m = N - T + 1`$ and $`h \le m`$, $`F`$ is at least $`m/h`$ and at most $`m/h + 2 + h/m`$. When all groups hold seeds, the bound exceeds the dealer's optimum by between 6 and 11% at the sizes of Table 1. For 17 of 25 the two values are 2.38 and 2.21. Section 2 builds a key no further than about 1% from the bound. Lemmas 2 to 4 and Theorem 5 bring [Glaze's proof](glaze.md) over to this key, and section 9 offers a tied form that takes the veto away from up to $`N - T`$ cheaters on listed sets of honest parties, if no run is cloned. The attacks that motivate each rule of key generation are played in section 6. Section 7 states these rules and the limits of the theorem. Other measures of what a key costs are compared in section 8.

The proofs [glaze-counted](glaze-counted.md), [glaze-finished-coins](glaze-finished-coins.md), [glaze-groups](glaze-groups.md), [glaze-lasting-pool-setup](glaze-lasting-pool-setup.md), [glaze-menu](glaze-menu.md), [glaze-set-counts](glaze-set-counts.md), [glaze-sized](glaze-sized.md) and [glaze-tossed-proof](glaze-tossed-proof.md) import from this file Theorem 1 and Table 1, the key of section 2 with (1), (2), key generation, the dealer and Tables 2, A and B, Lemmas 2 to 4 with Table 3, Theorem 5 with Table 4, and Proposition 7. The renewal proofs [rime-earned-renewal](rime-earned-renewal.md) and [glaze-renewal](glaze-renewal.md) import the tied form of section 9 with Lemma 8 and Proposition 9.

Lemmas, games and tables labelled "Glaze's" point to [Glaze's proof](glaze.md), and those labelled "the ramp's" point to [Rime on a ramp](rime-wider.md#5-unforgeability-on-a-ramp). "The base" means [the file on Pingo's keys](pingo-keys.md). Letters defined by a section are local to this file. In particular, $`h`$ is the size of a group, and $`t`$ is the number of honest signers, written $`h`$ in Glaze's proof.

*Words.* The *host* of a party is the machine with one store that runs it, with all parties and processes that use this store, as in [section 11 of Glaze's specification](../specs/glaze.md#11-what-the-caller-must-ensure).

## 1. The least factor on small groups

Put $`m = N - T + 1`$. In this section a *group* $`H`$ is the set of parties that can compute one secret string, and draws under different strings or labels are independent. After whitening, the draws of $`H`$ span a space $`V_H`$, and these spaces are orthogonal. The key is a vector $`a`$, and the rest $`v_i^S`$ of signer $`i`$ in the set $`S`$ lies in the sum of the $`V_H`$ with $`i \in H`$. A coalition $`J`$ of $`f`$ parties sees each $`V_H`$ that meets $`J`$, and each difference $`a - \sum_{i \in S}v_i^S`$, which [anyone can estimate from enough signatures](lower-bounds/local-nonce-sharing.md#4-the-pieces-define-a-short-sharing). The factor $`F`$ is that of [the linear Gaussian model](lower-bounds/local-nonce-sharing.md#5-short-sharings-held-or-virtual), with one change: a rest subtracts no public vector, so its length is read in the whole space. Write $`x`$ for the $`N - f`$ parties outside $`J`$. For real weights $`\lambda(t)`$ and a group $`H`$ of size $`g`$, let $`M_g`$ have a row for each $`x \supseteq H`$, a column for each $`S`$ that meets $`H`$, and the entries $`\lambda(\lvert x \cap S\rvert)\sqrt{\lvert H \cap S\rvert}`$.

**Theorem 1.** Let each group have at most $`h`$ members.
- (i) For all weights, $`F \ge \big(\sum_{x,S}\lambda\big)^2\big/\big(T\binom{N}{T}\binom{N}{f}\max_{g \le h}\lVert M_g\rVert^2\big)`$. Call the largest such value $`F_h(T, N)`$. Sharings whose rests all have one length attain it, or approach it.
- (ii) For $`f = T - 1`$ and $`h \le m`$,

```math
\frac{m}{h} \le F_h \le \Phi_h = \frac{1}{m}\Big(\sum_{z=1}^{m}\min(z, h)^{-1/2}\Big)^2 \le \Big(\sqrt{m/h} + \sqrt{h/m}\Big)^2 .
```

So $`F_1 = m`$, and $`\Phi_m \lt 4`$.
- (iii) For $`f = T - 1`$ and fixed $`m`$, $`F_h`$ does not fall as $`T`$ grows, and it tends to $`\Phi_h`$.<sup>proof</sup>

*Proof.* (i) Scale the least hidden deviation to 1, and let $`\psi_x`$ be the part of $`a`$ orthogonal to the view of $`J`$, over its squared norm. It has norm at most 1, its parts $`\phi_H(x)`$ vanish unless $`H \subseteq x`$, and its product with $`a`$ and with each sum of rests is 1. Let $`c_H^S`$ sum the parts in $`V_H`$ of the rests of $`S`$. Then $`\sum_H\langle c_H^S, \phi_H(x)\rangle = 1`$ for all $`x`$ and $`S`$, and $`\sum_H\lVert c_H^S\rVert^2/\lvert H \cap S\rvert \le TF`$ by the Cauchy-Schwarz inequality. Multiply the identity by $`\lambda`$ and sum. The term of $`H`$ is at most $`\lVert M_{\lvert H\rvert}\rVert`$ times the roots of $`\sum_S\lVert c_H^S\rVert^2/\lvert H \cap S\rvert`$ and $`\sum_x\lVert\phi_H(x)\rVert^2`$, and a second use of the inequality sums over $`H`$.

For the converse, $`M_gM_g^\top`$ commutes with the permutations that fix $`H`$, so on the eigenspace $`E_r`$ of the Johnson scheme on the sets $`x \setminus H`$ it is a number $`q_{g,r}(\lambda)`$, a quadratic form in $`\lambda`$. Take shares $`\eta_{g,r} \ge 0`$ of sum 1 whose form $`A = \sum\eta_{g,r}q_{g,r}`$ is definite, and let $`\lambda`$ solve $`A\lambda = \mathbf{n}`$, for the counts $`\mathbf{n}(t)`$ of sets $`S`$ with $`\lvert x \cap S\rvert = t`$. Give $`H`$ vectors $`\phi_H(x)`$ with the Gram matrix $`\sum_r\gamma_{g,r}E_r`$, where $`\gamma_{g,r} = \eta_{g,r}\binom{N}{f}/(\binom{N}{g}\dim E_r)`$, and let the rest of $`i`$ have the part $`\sum_x\lambda(\lvert x \cap S\rvert)\phi_H(x)`$ in each $`V_H`$ with $`i \in H`$. Then $`\lVert\psi_x\rVert = 1`$. The product of $`\psi_x`$ with a sum of rests reads only $`t`$, and against any weights $`\lambda'`$ it sums to $`\binom{N}{f}\lambda'^\top A\lambda = \sum_{x,S}\lambda'`$, so it is 1. Take one such sum as the key. All rests have the squared length $`\binom{N}{f}\mathbf{n}^\top\lambda/T\binom{N}{T}`$, and the minimax theorem makes its least value over $`\eta`$ equal to $`F_h`$.

(ii) Let $`\lambda`$ be 1 at $`t = 1`$ and 0 elsewhere. Then $`M_g`$ has $`g`$ ones in each row and at most one in each column, so its norm is $`\sqrt{g}`$, and $`T\binom{N}{T} = m\binom{N}{m}`$ gives $`m/h`$. The key of section 2 attains $`\Phi_h`$ on its plain weights, which need no pair seed at $`h = 1`$. The last bound uses $`\sum_{z \le h}z^{-1/2} \le 2\sqrt{h} - 1`$.

(iii) Take the best sharing for $`T + 1`$ of $`N + 1`$, fix a party, keep the sets and coalitions that hold it, and delete the spaces of its groups. No rest grows and no hidden deviation falls, which gives the order. For the limit choose $`L_1, \dots, L_m`$ with $`e_d = \sum_uL_{u+1}\binom{d}{u}/\binom{m}{u+1} = \min(h, m - d)^{-1/2}`$ for $`d \lt m`$, and put $`\lambda(t) = L_t/\binom{m}{t}\binom{T-1}{t-1}`$. Then $`\sum_{x,S}\lambda = \binom{N}{m}\sum_de_d`$, since $`\sum_{d \lt m}\binom{d}{u} = \binom{m}{u+1}`$. The columns with $`\lvert H \cap S\rvert = 1`$ form $`g`$ copies of the matrix $`\lambda(1 + \lvert x' \setminus y'\rvert)`$ on sets of size $`m - g`$. On $`E_r`$ the matrix of distance $`u`$ has the eigenvalue $`\sum_s(-1)^s\binom{r}{s}\binom{m-g-r}{u-s}\binom{T-1-r}{u-s}`$, an Eberlein polynomial, so the eigenvalue of a copy tends to $`e_{m-g-r}`$, whose square is at most $`1/g`$. The columns with $`\lvert H \cap S\rvert = j \ge 2`$ have bounded row sums and column sums of order $`T^{1-j}`$, so their norm tends to 0. Hence $`\lVert M_g\rVert^2`$ tends to at most 1. $`\square`$

| $`T`$ of $`N`$ | $`h = 1`$ | 2 | 3 | 4 | 5 | 6 | $`m`$ | all sharings |
|-|-|-|-|-|-|-|-|-|
| 7 of 10 | 4; 4 | 2.34; 2.44 | 1.96; 2.05 | 1.86; 1.94 | | | 1.86; 1.94 | 1.67 |
| 13 of 19 | 7; 7 | 3.82; 3.93 | 2.92; 3.01 | 2.53; 2.62 | 2.35; 2.43 | 2.26; 2.34 | 2.22; 2.31 | 2.05 |
| 17 of 25 | 9; 9 | 4.81; 4.92 | 3.58; 3.67 | 3.01; 3.10 | 2.71; 2.80 | 2.54; 2.63 | 2.38; 2.46 | 2.21 |
| 23 of 34 | 12; 12 | 6.31; 6.42 | 4.57; 4.66 | 3.73; 3.84 | 3.27; 3.37 | 3.00; 3.09 | 2.54; 2.62 | 2.39 |
| seeds at a party, 17 of 25 | 1 | 24 | 276 | 2,024 | 10,626 | 42,504 | 735,471 | |

**Table 1.** $`F_h`$; $`\Phi_h`$ at $`f = T - 1`$.<sup>[computed](../code/calc/variants/group_keys_bound.py)</sup> Lower and upper values agree within $`10^{-4}`$. The last column is [the shortest linear sharing](rime-variants.md#91-the-shortest-linear-sharing), as printed there. At $`m = 9`$ and $`h = 3`$, $`F_h`$ is 3.00, 3.03, 3.58, 3.66 and 3.67 at $`T = 2, 5, 17, 60`$ and 300. On whole matrices, from 3 of 5 to 5 of 8, a key without its top copies keeps no hidden variance.

Column $`m`$ of Table 1 is the key on seeds of all groups, and the last column is the dealer's optimum. Theorem 1 and the other bounds of sections 1 and 8 are proved on paper.

## 2. The key

Fix $`h`$ with $`2 \le h \le m`$, and put $`g_0 = \min(h, 3)`$. A *class* is a format with its widths $`\rho`$, $`T`$, $`N`$, $`h`$ and the modulus of the shares, which is $`q`$ unless we name another. The steps, labels and tests that we do not name are those of [the five rounds](../specs/glaze-keygen.md), with holder sets of $`h`$ parties in place of $`m`$.

- *Seeds and roots.* Each set of $`h`$ parties has a seed of 32 bytes, and each party has one of its own. A *group* is a set of 1 to $`h`$ parties. The root of a group of two or more hashes the name of the run, the group and the seeds of all sets of $`h`$ that hold it, in order. The root of a single party hashes its own seed in their place.
- *Windows.* Let $`Z`$ be a set of $`z \le m`$ parties. If $`z \le h`$, its one window is $`Z`$. Else list $`Z`$ by party number on a circle. Its windows are the runs of $`h`$ neighbours that start at the places $`0, d, 2d, \dots`$ for $`d = \gcd(z, h)`$. There are $`\omega_z = z/d`$ windows, and each member lies in $`\kappa_z = h/d`$ of them. For $`z \le h`$ put $`\omega_z = \kappa_z = 1`$.
- *Copies.* For each $`Z`$ and window $`H`$ the *copy* $`\mathbf{n}_{Z,H}`$ is a discrete Gaussian on the grid $`2^{-5}\mathbb{Z}`$ of variance $`\alpha_z\rho^2`$, rounded up to whole squared steps. It is drawn from a hash of the salt, $`Z`$, $`H`$ and the root of $`H`$, under the label copy. We write $`\mathbf{n}_G`$ for the copy of a group $`G`$. Nobody sends a copy.
- *The key.* Party $`i`$ draws $`\pmb{\psi}_i`$ on the same grid, with variance $`8m^2`$, from a secret of its own run. Its *part* is $`\mathbf{a}_i = \lfloor(\mathbf{n}_{\lbrace i\rbrace} + \pmb{\psi}_i)/m + 1/2\rfloor`$, and the key is $`\mathbf{s} = \sum_i\mathbf{a}_i`$. There is no recentring and no $`\mathbf{u}_0`$.
- *Shares.* The first part of the key lies on a polynomial $`f`$ of degree at most $`T - 1`$ over $`\mathbb{Z}_q`$ in each coefficient, with $`f(0) = \mathbf{s}_1`$. Party $`i`$ holds $`f(x_i)`$ for $`x_i = i + 1`$. In a set $`S`$ it answers with $`\lambda_i^Sf(x_i)`$, for the Lagrange weight at 0 on all points of $`S`$.
- *Rests.* For a set $`S \ni i`$ of $`T' \ge T`$ parties, sum over the sets $`Z \ni i`$ and their windows $`H \ni i`$ the copy $`\mathbf{n}_{Z,H}`$ times a weight $`\gamma_{z,j}`$, for $`j = \lvert Z \cap S\rvert`$. The weight is zero if $`j \ge 2`$ and $`z \gt g_0`$. So a set of over $`g_0`$ parties counts only if all its members but $`i`$ are absent. The rest $`\mathbf{x}^{(i)}`$ is this sum, rounded to a multiple of $`1/D`$ for $`D = \mathrm{lcm}(1, \dots, m)`$, ties upward.
- *Signing* is Glaze's, on this rest and share. The coordinator subtracts nothing.

**The weights** are rational constants for each class and size $`T'`$. They meet, for each $`t`$ from $`T' - T + 1`$ to $`m`$,

```math
\sum_{z, j}\kappa_z\,\gamma_{z,j}\binom{t-1}{j-1}\binom{m-t}{z-j} = \frac{1}{t} . \qquad (1)
```

The *plain* weights are $`\gamma_{z,1} = 1/(\kappa_zz\binom{m}{z})`$ and zero for $`j \ge 2`$. They meet (1) for each $`t \ge 1`$. Put $`m`$ parties in a random order, with one marked party $`i`$ among $`t`$ signers. It comes before the other signers with chance $`1/t`$. The parties before it form a given set of $`z - 1`$ with chance $`1/(m\binom{m-1}{z-1}) = 1/(z\binom{m}{z})`$, and $`\binom{m-t}{z-1}`$ such sets hold no signer.

For $`j \ge 2`$ any multiples of $`2^{-24}`$ may stand. Their terms in (1) are integer combinations of $`\binom{m-t}{d}`$ with $`d \lt g_0`$, so (1) then fixes $`\gamma_{z,1}`$ for $`z \le g_0`$ and leaves the plain value above. Only those with $`z \le N - T' + 1`$ are ever read. All weights are multiples of $`1/(2^{24}D\bar\kappa)`$ for $`\bar\kappa = \mathrm{lcm}_z\kappa_z`$, and a rest is formed in integers.

**The budget** is the sum of the precisions of all copies whose set lies among $`m`$ given parties,

```math
\sum_{z=1}^{m}\binom{m}{z}\frac{\omega_z}{\alpha_z} \le 1 . \qquad (2)
```

With plain weights a rest of $`T`$ signers has the variance $`\sum_z\binom{m-1}{z-1}\kappa_z\gamma_{z,1}^2\alpha_z`$. Under (2) the Cauchy-Schwarz inequality gives its least value, since $`\omega_z/\kappa_z = z/\min(z, h)`$:

```math
\Phi_h = \frac{1}{m}\Big(\sum_{z=1}^{m}\frac{1}{\sqrt{\min(z, h)}}\Big)^2 . \qquad (3)
```

It reads $`T`$ and $`N`$ only through $`m`$. It is $`m`$ at $`h = 1`$, near $`m/h`$ for $`h`$ far under $`m`$, and under 4 at $`h = m`$.<sup>proof</sup>

| $`T`$ of $`N`$; $`h`$ | $`\alpha_1, \dots, \alpha_m`$ | $`2^{24}\gamma_{2,2}, \gamma_{3,2}, \gamma_{3,3}`$ for $`T`$ signers | $`2^{24}\gamma_{2,2}, \gamma_{3,3}`$ for all $`N`$ |
|-|-|-|-|
| 13 of 19; 2 | 54.66, 109.4, 772.9, 515.3, 772.9, 154.6, 51.53 | 133,055 | 199,656 |
| 13 of 19; 3 | 56.69, 93.06, 247.7, 1,101, 825.2, 110.1, 55.01 | 136,320; 13,826; 15,738 | 190,488; 21,049 |
| 13 of 19; 4 | 52.83, 86.72, 230.8, 296, 887.8, 177.6, 59.19 | 136,326; 13,831; 15,739 | 190,488; 21,051 |
| 17 of 25; 2 | 89.37, 238.4, 2,360, 2,360, 5,898, 2,360, 2,360, 337.1, 84.26 | 77,646 | 116,489 |
| 17 of 25; 3 | 91.68, 201.2, 738.8, 4,969, 6,211, 1,657, 2,485, 709.8, 29.58 | 79,107; 6,154; 6,771 | 110,274; 9,140 |
| 17 of 25; 4 | 84.2, 184.8, 678.5, 1,318, 6,587, 2,635, 2,635, 188.2, 94.09 | 79,102; 6,155; 6,771 | 110,269; 9,141 |
| 17 of 25; 5 | 79.95, 175.5, 644.2, 1,251, 1,399, 5,594, 2,797, 799.1, 99.89 | 79,095; 6,158; 6,771 | 110,259; 9,142 |

**Table 2.** The keys. [The module](../code/calc/variants/_group_keys.py) also holds those for 7 of 10 and 23 of 34, and the search that found the values. The proof reads of them only (1) and the figures of Table 3.

**Key generation** runs the five rounds with these changes. In place of the variances and weights there, the digest cd of the class holds $`h`$, the modulus of $`f`$, the numbers $`\alpha_z`$ as integer variances and the weights. A weight takes 8 signed bytes, in units of $`1/(2^{24}D\bar\kappa)`$. For each listed size the weights that a rest reads stand by rising $`z`$ and then rising $`j`$.

```text
Round 1   the own seed = Draw(6, 0; 32), which is never sent;   Root({i}) = Hk(root; sid, {i}, the own seed)
Round 3, after step 6
    psi = Sample on Hk(centre; salt, {i}, Draw(5, 0; 64)), at the variance 8 m^2 on the grid;   a_i = the part
          (G5) no draw fails, and KeyCheck passes on the rest of i in each listed set, at each listed row of its size;
               a second draw of the copy of {i} is equal
 7  f_i(0) = the first part of a_i;   for the T - 1 parties j = i + 1 .. i + T - 1 modulo N:
        f_i(x_j) = values below q from Hk(point; salt, i, j, Root({i, j}));   these T values fix f_i, of degree T - 1 or less
    for each other j but i:   e_ij = f_i(x_j) + values below q from Hk(cover; salt, i, j, Root({i, j})), modulo q
 8  v_i = the image of a_i, plus masks from Hk(mask; salt, {i, j}, Root({i, j})) that cancel in the sum
 9  op_i = pack(v_i) || Draw(3, 0; 32);   send com_i, and to j:  pack(e_ij), if any, and Hk(agree; salt, i, j, Root({i, j}), Sum(i, j), pack(e_ij); 32)
Round 4   (G6) the own com stands at index i, each value agree holds, and each e_ji has values below q
10  share = the sum over all l of f_l(x_i);   send op_i
Round 5   (G7) each op_l opens com_l and has values below q
11  t = the sum of all v_l;   the record has no u_0;   the body holds the share once, and all seeds or the listed rests
```

Values below $`q`$ come by rejection, as the masks do, and the places of rejected values may show. For each $`z`$ from 2 to $`m`$ take the first set of $`z`$ parties in order that has a window with $`i`$ and $`j`$, if there is one, and its first such window. Where $`h`$ divides $`z`$ and $`z \gt h`$, some pairs of a low and a high party have none. Sum($`i`$, $`j`$) is the sum modulo $`2^{32}`$ of these copies, in steps of the grid, and Sum($`i`$, $`i`$) is the copy of $`\lbrace i\rbrace`$. This is at most 192 more draws at 17 of 25, and (G5) asks that none of them fails. The value under drawn and (G11) read these sums. The digest under guard also covers the points that the run knows in round 3, and a second digest covers the share from step 10 to step 13.

A *dealer* is trusted and is none of the $`N`$ parties. It sends no round and signs no certificate. It runs a build that passes the same tests as the parties'. It hashes 64 fresh bytes with did into one key, so that repeated bytes under another description give an unrelated key. Under this key it draws sid, the salt, $`\rho`$, each seed and the secret of each noise, each at an input of its own, and it forms parts, shares and pair keys by the steps above. The labels deal and dealt are new. The key is then a dealt key in the sense of sections G5, G11 and C3, with the inputs of Table B. Of (G8) only the tests on length, name, did and ranges run, and (G10) reads the kid of the record under the keyed tag. **Load takes this short form only on a record whose lst is zero and whose keyed tag names the deal, under a label that no string of a run takes. A record with another lst takes the whole of (G8), and no caller or request chooses the form.**

**Inputs.** Tables A and B follow [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). Tests (G) and steps 1 to 14 are those of the five rounds as this section changes them, tests (L) and (B) those of [the centred row](../specs/glaze-centred.md), and tests (V) those of [Glaze's session](../specs/glaze.md#9-the-session). No class of this file counts as recentred, in these files or in Combine. A refusal in a round ends the run. Reserve, confirm, import, Load, Keys and a verifier answer as often as they are asked, and a refusal there changes nothing, but after a failure of (G9), (G11) or the check in Keys the rule of the five rounds holds, and at a failure of the check the party writes a lasting mark of the stop in its signer's records before its refusal leaves. In signing, section G9 says which refusals spend a block. The form has no judge. No refusal of key generation, a deal, Load or Keys names a party, and a name that a test (V) prints counts only under limit (2) of G11.

**Table A.** The description and the rounds.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| enrol | lasting seed | trusted | the application, under the duties of the five rounds; the theorem takes one description, and [several descriptions](glaze-menu-descriptions.md#3-the-theorem-on-several-descriptions) by limit 7 |
| | key of the keyed tag | trusted | the host: secret, its own, and kept on the own disk |
| take a description, in each role | level, list, sets, keys | trusted | the channel of the description; (G0), where (L1) takes rows 1 to 14 of Table 4, at least one among 1 to 11, and (L2) compares format, widths, $`T`$, $`N`$, $`h`$ and the modulus |
| | use | trusted | the application approves it for runs, or for a deal by a dealer that it names, and never for both |
| | version | picked | one byte for this section and one for [the tied form](#9-an-option-against-the-veto), unlike each other and unlike every other version of a description, those of [the specification](../specs/glaze-keygen.md) among them; it names the rounds, and no request does |
| | cd, $`h`$, modulus, $`\alpha_z`$, weights, $`D`$, grid, windows, variance of $`\pmb{\psi}`$, bars | formed | the code, by the class of the listed rows, with one bar for each row, of any value; the own cd must stand in the description |
| round 1 | did, the start | picked; trusted | a description that is approved for runs; the application approves each start, and each start makes a new run |
| | count | formed | the count on the own disk plus one, written durably before step 1; (G1) |
| | 64 bytes | trusted | the host: secret, new for each run and never from a message; (G1) |
| | own number | formed | the place of both own keys in the description; (G1) |
| | none | formed | the own seed; the member of rank $`x \bmod h`$ deals the seed of the set at index $`x`$ among all sets of $`h`$ |
| round 2 | the run, here and in each later round; all cm, with ct, box and tag from each $`j`$ | picked; as the base | a run in memory that waits for this round; (G2); a box has 32 bytes for each set of $`h`$ that $`j`$ deals and $`i`$ holds, and these seeds are free |
| round 3 | coins; values same | as the base | (G3); (G4), where Root($`\lbrace i, j\rbrace`$) hashes all seeds that both hold |
| | none | formed | toss, copies, $`\pmb{\psi}`$, part and (G5); then points and covers of $`256\ell`$ values, and masks of $`256k`$ values with the signs of step 8 of the five rounds; $`j`$ *derives* from $`i`$ if $`(j - i) \bmod N \lt T`$ |
| round 4 | all com | tested; free | the own com stands at index $`i`$; the others are free until (G7) |
| | $`\mathbf{e}_{ji}`$ | tested | empty if $`i`$ derives from $`j`$, else $`256\ell`$ values below $`q`$; agree covers it; from a corrupt $`j`$ the values are free |
| | agree from each $`j`$ | tested | formed on the salt, $`j`$, $`i`$, the root, the own Sum and the bytes of $`\mathbf{e}_{ji}`$; the salt names the run and the label the step; all $`N - 1`$ hold before op leaves |
| | none | formed | the share: $`f_i(x_i)`$, and for each $`j`$ the stream under point for $`(j, i)`$, or $`\mathbf{e}_{ji}`$ less the stream under cover for $`(j, i)`$ |
| round 5 | all op | tested | (G7), the own place too, at $`736k + 32`$ bytes each; behind the com of a corrupt party the values are free, and no degree or size is tested |
| steps 11 to 13 | none | formed | record, kid and pair keys; the body holds the pair keys, the share, and then the own seed, the held seeds and drawn, or one rest for each listed set that holds $`i`$, in the order of the string sets; guard and the rule on $`g`$; the string under the keyed tag of the host with the label for runs, then the signature; the run is erased with its noise, part, polynomial, streams and roots |
| coordinator | all messages | free | it holds no secret, and forms the record from what it relays |

**Table B.** A deal, the store, keys, signing and verifiers.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | description | picked | one that is approved for this dealer, with the version of this section; the application approves each start, and the set-up fixes their number |
| | 64 bytes | trusted | secret, new and from a sound source, with no hedge; a deal lives in one process and is never resumed |
| | links, keys and coins of seals and tags, two times; later a holder's receipt | trusted; tested | the set-up and G11, whose step 3 tests the receipt; coins are secret and new; no key of a lasting seed that serves a description for runs signs or opens here |
| | none | formed | key = Hk(deal; did, bytes); each draw is Hk(dealt; key, kind, set) at its length in a run, where the five kinds are sid, salt, $`\rho`$, seed and the secret under centre, and the set is that of its holders (empty for the first three); zeros for lst; steps 7 and 10 with no message; $`\mathbf{t}`$ is the image of the sum of all parts; the $`N`$ shares and $`\mathbf{s}_1`$ lie on one polynomial of degree $`T - 1`$ or less, and (G5) passes for all parties, else it erases all and takes new bytes |
| reserve | digest, second time | as the base | G11, step 1 |
| confirm | a word from each host | tested | a tag or signature of the party at this place on the dealer's name and the digest of this deal, under a key that the adversary lacks; G11, step 2; nothing else leaves before |
| hand out | none | formed | the string of step 13 for place $`i`$ goes in secret to the party at this place (again only as the same ciphertext, by G11, step 3), with the description, under one tag over both whose key the adversary lacks; the dealer erases what G5 lists, with its bytes, key, roots, copies, parts, polynomials and the coins of seals, in the order of that step with a string for an entry, and after the hand-out the keys and coins of the secret channels |
| announce | none | formed | with the hand-out, the record in one authenticated string for verifiers and coordinators |
| import | description, string | trusted | the named dealer; the tag holds; the description is approved for this dealer and has both own keys at the place $`i`$ that heads the string; lst is zero; did, ranges and (G9); the digest of G11; no other key under $`g`$ and no string under kid and $`i`$; then one act writes $`g`$ and the string, under the keyed tag of the host with the label for deals and the name of the deal |
| restart | seed, descriptions with their use, counts, names $`g`$, digests with dealer, order and second time, strings, tags and their key, certificates, the named kid, passes of Rate, keys of links, the mark of a stop, the mark that ends a key | trusted | the own disk, which nobody else writes; runs, deals, the pass of Load, approvals, tested values, tables, coins and pools are lost |
| Load | kid, $`i`$ | picked | a string that is filed under them |
| | string | tested | the keyed tag of the host; (G0); (G9), on lengths that the class, the sets and $`i`$ give |
| | form | formed | short if lst is zero and the tag has the label for deals, else the whole of (G8) |
| | certificate | as the base | from anyone; (G8); the short form drops it |
| | name $`g`$ | formed | after the whole of (G8), the rule in section 5 of the five rounds; the short form drops no key |
| name a kid | kid | trusted | the channel of the description; other strings and the lasting seed are erased only after the own Load of this kid |
| Keys | row, $`S`$ | picked | approved; (G10), before any secret is read |
| | string | as the base | (G9) again, under the kid that passed Load |
| | rest | formed | on seeds the program of (G5) with the weights for $`\lvert S\rvert`$, under (G11); else the entry at the place of $`S`$ among the listed sets that hold $`i`$; KeyCheck at the row; this step takes the place of the sentences of G5, G11 (3), C3 and C8 that bar a party from forming a rest or from checking it at a request |
| | scaled share | formed | $`D\lambda_i^Sf(x_i)`$ modulo $`q`$, on all points of $`S`$; it has no second part, so the test of C3 on the image of summed shares falls |
| | pair keys, own key | as the base | |
| Install | file, row | as the base | (B1) to (B4), with $`\rho`$ and $`\mathbf{t}_0`$ from the record that passed Load |
| each step of signing | fresh bytes, count of starts, approvals of sets, requests and messages; a word to retire a block or drop a key | trusted | the host, under G11 |
| | coins | formed | the own session of the engine, in memory; never from a message |
| engine | request, messages | as the base | G7 and C7, on the pair keys of Keys |
| request to Prove | all fields | as the base | (B0), (B5), (B6) and (V1) to (V12), on the tested values of Keys; no step takes a $`\mathbf{u}_0`$ or a $`\mu`$ |
| Answer | replies | as the base | (V13) to (V16), with the proofs of all other members |
| | none | formed | a mask of $`256\ell`$ values modulo $`q`$ for each other member of $`S`$ |
| coordinator | all replies | free | it holds no secret and subtracts nothing |
| verifier, outsider | description with its use; the kid in use | trusted | the channel of the description; (G0) |
| | record, certificate | tested | on a description for runs: from anyone, under the whole of (G8), whatever lst is |
| | record of a deal | trusted | one authenticated string of the named dealer; length, the name kid, did and ranges |

## 3. What stays hidden

As in Glaze's model the corrupt set $`U^\ast`$ has $`T - 1`$ parties, and $`H^\ast`$ holds the other $`m`$. A copy is *inner* if its set $`Z`$ lies in $`H^\ast`$, and $`V_k`$ is the variance of inner copy $`k`$ in one coefficient. Put $`\mathbf{s}^\ast = \sum_{i \in H^\ast}\mathbf{a}_i`$ and $`\mathbf{t}^\ast = \bar{\mathbf{A}}\mathbf{s}^\ast`$ for $`\bar{\mathbf{A}} = [\mathbf{A}\vert\mathbf{I}]`$. Let $`\mathbf{y}`$ list the *offsets* $`\mathbf{o}_k = \mathbf{n}_k - \mathbf{s}^\ast`$ of all inner copies and the *residues* $`\mathbf{r}_i = \mathbf{n}_{\lbrace i\rbrace} + \pmb{\psi}_i - m\mathbf{a}_i`$ for $`i \in H^\ast`$, which lie in $`[-m/2, m/2)`$. Put $`\vartheta = 2\sum_{x \ge 1}e^{-8\pi^2x^2} \lt 2^{-112.9}`$ and $`\iota = \ln\frac{1 + \vartheta}{1 - \vartheta}`$.

**Lemma 2 (in place of Lemma K).** Let the inner copies and the $`\pmb{\psi}_i`$ of $`H^\ast`$ be exact draws, independent of each other, of $`\mathbf{A}`$ and of all other copies, parts and noises, which may have any distribution. Let the values of $`f`$ at the places of $`U^\ast`$ be independent of them. Call a value *known* if $`\mathbf{A}`$, $`\mathbf{y}`$, these other values and those of $`f`$ fix it.
- (a) Given the known values, the coefficients of $`\mathbf{s}^\ast`$ are independent. The masses of each lie within a factor $`e^{\pm(m-1)\iota}`$ of those of the discrete Gaussian on $`\mathbb{Z}`$ with variance $`\sigma_\ast^2 = 1/\sum_kV_k^{-1} \ge \rho^2`$ and centre $`-\sigma_\ast^2\sum_ko_k/V_k`$.
- (b) Let $`S`$ have $`t`$ members in $`H^\ast`$. The rest of each of them is $`\mathbf{s}^\ast/t`$ plus a known vector. So their rests sum to $`\mathbf{s}^\ast`$ plus a known vector, and their weighted shares sum to $`\mathbf{s}^\ast_1`$ plus a known vector modulo $`q`$.
- (c) For a dealt key $`\mathbf{t}`$ is $`\mathbf{t}^\ast`$ plus a known vector.<sup>proof; figures [computed](../code/calc/variants/group_keys_key.py)</sup>

*Proof.* (a) Fix a coefficient. Given the copies, the pair $`(a_i, r_i)`$ has a mass proportional to $`\varphi_{8m^2}(ma_i + r_i - n_i)`$, and so to $`\varphi_8(a_i - (n_i - r_i)/m)`$. Sum over the integers $`a_i`$ with total $`s`$. As in Glaze's Lemma G (f), each of $`m - 1`$ steps sums a normal density of variance 4 or more over the integers, at some real centre. So the total lies within $`(1 \pm \vartheta)^{m-1}`$ of $`\varphi_{8m}(s - \sum_i(n_i - r_i)/m)`$. The map from $`(\mathbf{n}, s)`$ to $`(\mathbf{o}, s)`$ is one to one on the grid, which holds the integers. Put $`n_k = o_k + s`$. The last argument becomes $`-\sum_i(o_i - r_i)/m`$, which is free of $`s`$, and so is the range of $`r_i`$. What is left is $`\prod_k\varphi_{V_k}(o_k + s)`$. Complete the square, normalise, and use (2).

(b) A set of $`T'`$ meets $`H^\ast`$ in $`t \ge T' - T + 1`$ parties. Take one of them, $`i`$. The sets $`Z \subseteq H^\ast`$ with $`i \in Z`$, $`\lvert Z\rvert = z`$ and $`\lvert Z \cap S\rvert = j`$ number $`\binom{t-1}{j-1}\binom{m-t}{z-j}`$, and each has $`\kappa_z`$ windows that hold $`i`$. By (1) the weights on inner copies sum to $`1/t`$. An inner copy is $`\mathbf{s}^\ast`$ plus its offset, and all others are known. As $`t`$ divides $`D`$, the rounding commutes with the shift by $`\mathbf{s}^\ast/t`$. For shares let $`L`$ have degree $`T - 1`$, $`L(0) = 1`$ and zeros on $`U^\ast`$. Then $`f - L\mathbf{s}^\ast_1`$ has known values at 0 and on $`U^\ast`$, so it is known. Interpolation on $`S`$ returns $`L(0)`$, and the terms of $`U^\ast`$ vanish. (c) The other parts are known. $`\square`$

Copies whose window is in $`H^\ast`$ but whose set is not are also hidden from the coalition. The proof hands them out all the same, and the brute force reported with Table 3 finds no loss from this at small sizes.

For a dealer with exact draws, Lean checks [what stays hidden](../lean/Ml87/Glaze/Groups/Statement/Hidden.lean) on the classes and the modulus of the joined form; section 7 lists what else it checks.

**Lemma 3 (embedding).** Let a game take a uniform $`\mathbf{A}`$, make the draws of Lemma 2, and read them only through $`\mathbf{y}`$ and $`\mathbf{t}^\ast`$. Let $`n_{\rm in}`$ count the inner copies, let $`\Lambda_{\rm emb}`$ below be at most $`2^{-15}`$, and let each $`V_k`$ pass four squared steps and (2) hold with each variance less these four. For each event $`E`$ that the game can test,

```math
\Pr[E] \le (1 + 2^{-14})\,e^{\Lambda_{\rm emb}}\big(\mathsf{Adv}_{\rm cont} + \Pr'[E]\big), \qquad \Lambda_{\rm emb} = 256(\ell + k)(n_{\rm in} + 2m)\,\iota ,
```

where $`\mathsf{Adv}_{\rm cont}`$ is the advantage against [MLWE with continuous errors](rime-wider.md#54-embedding-mlwe) in the shape of the format, at the variances $`\rho_1^2`$ and $`\rho_2^2`$, and $`\Pr'`$ is the same game with a uniform vector, independent of all else, in place of $`\mathbf{t}^\ast`$.<sup>proof</sup>

*Proof.* As in the ramp's Lemma 10, give up if $`\mathbf{A}_0`$ is singular, and plant $`\mathbf{A} = -\mathbf{A}_1\mathbf{A}_0^{-1}`$. Put $`V'_k = V_k - 4 \cdot 2^{-10}`$ and $`\sigma'^2 = 1/\sum_kV_k'^{-1} \ge \rho^2`$. In each coefficient add a real normal of variance $`\sigma'^2 - \rho^2`$ to the sample $`b`$, so that its error $`\xi`$ has variance $`\sigma'^2`$, and let $`\phi`$ be the fraction of $`b`$, which is that of $`\xi`$. Draw real normals $`\tilde{n}_k`$ of variance $`V'_k`$, and let $`u_k`$ be $`\tilde{n}_k`$ less their mean under the weights $`\sigma'^2/V'_k`$. Round $`\phi + u_k`$ to the grid by a discrete Gaussian of four squared steps, which gives $`\hat{n}_k`$. Draw each $`r_i`$ uniformly on the grid in $`[-m/2, m/2)`$, and an integer $`\hat{s}`$ from the discrete Gaussian of variance $`8m`$ around $`\sum_i(\hat{n}_i - r_i)/m`$. Hand out $`o_k = \hat{n}_k - \hat{s}`$, the $`r_i`$, and $`\lfloor\mathbf{b}_1\rfloor + \mathbf{A}\lfloor\mathbf{b}_0\rfloor + \bar{\mathbf{A}}\hat{\mathbf{s}}`$ as $`\mathbf{t}^\ast`$.

The weighted mean of independent normals is independent of their distances from it, and has variance $`\sigma'^2`$. So the values $`\xi + u_k`$ are independent normals of variance $`V'_k`$. Put $`n_k = \lfloor\xi\rfloor + \hat{n}_k`$ and $`s = \lfloor\xi\rfloor + \hat{s}`$. The rounding commutes with integer shifts, so $`n_k`$ is $`\xi + u_k`$ rounded, and its masses lie within $`e^{\pm\iota}`$ of those of a true copy. The centre of $`s`$ is $`\sum_i(n_i - r_i)/m`$. By the proof of Lemma 2 (a) the masses of $`(\mathbf{r}, s)`$ given the copies lie within $`e^{\pm 2m\iota}`$ of the true ones, with the normalisers of $`\psi_i`$ and $`\hat{s}`$. On real samples the secret cancels and the last output is $`\bar{\mathbf{A}}\mathbf{s}`$. On the other side it is uniform and independent of $`\mathbf{y}`$, which is drawn as before. Collect the factors as in Lemma 10. $`\square`$

For a dealer with exact draws, on keys with $`2 \le h \le 5`$ and $`m \le 9`$, Lean verifies Lemma 3 for [ML-DSA-65](../lean/Glaze/SetCounts/Statement/Embed.lean) and [ML-DSA-87](../lean/Ml87/Glaze/SetCounts/Statement/Embed.lean) if the lemma's budget is smaller than 1.

The reduction has $`\mathbf{y}`$ from the beginning and can give it out before $`\mathbf{t}^\ast`$ is shown. The protocol opens no fraction. A solver that receives $`\mathbf{A}`$ and $`\mathbf{t}`$ makes only the draws for $`\mathbf{y}`$, and makes them itself.

**Lemma 4 (the key of a run).** [Lemma G′](glaze-keygen.md#2-the-model-and-the-lemma) holds for these rounds at the same cost $`\varepsilon'_{\rm gen}`$, with parts (a), (b), (e), (g) and (h) as written, with no parts (f) and (i), and with these two.
- (c) The inner copies and the $`\pmb{\psi}_l`$ of $`H^\ast`$ come from strings that are uniform and independent of each other, of $`\mathbf{A}`$ and of all that any other step reads. Pair keys inside $`H^\ast`$ are as there. The game knows all other copies and pair keys that a party of $`H^\ast`$ holds.
- (d) Hand out $`\mathbf{y}`$ at the numbering. Until $`\tau_0`$ all that the adversary sees is independent of $`\mathbf{s}^\ast`$ given $`\mathbf{y}`$. At $`\tau_0`$ the game knows $`\mathbf{t}'`$, and a certified record has $`\mathbf{t} = \mathbf{t}^\ast + \mathbf{t}'`$. The game may draw the first $`m - 1`$ honest openings uniformly and set the last from $`\mathbf{t}^\ast`$ and the log. It may draw each $`\mathbf{e}_{lj}`$ of an honest $`l`$ uniformly. With the log up to $`\tau_0`$ and these draws among the known values, Lemma 2 (a) and the claims of (b) on rests stand. The share of an honest $`j`$ also holds the points that corrupt parties sent or derived. The game reads them from the reply that the run of $`j`$ accepts in round 4, which may come after $`\tau_0`$ and comes before the last honest opening. With them the claim on shares stands, and (g) reads the share of step 10.<sup>proof, as a change of that of Lemma G′</sup>

*Proof.* We follow its steps. *Step 1.* The hidden seeds are those of the $`\binom{m}{h}`$ holder sets inside $`H^\ast`$, each dealt by an honest member, as on the base's ramp. A group of two or more inside $`H^\ast`$ lies in one of them, since $`h \le m`$, so its root is hidden. Count the own seed of an honest run as a hidden seed with one holder. In (B6) (d) read copy for piece and noise, and add point and cover. Each such query names the salt and a window or both ends of a pair, so it meets one honest input, or the two roots of a pair. Add to (b) a test under agree that passes on an input which the other end has not sent. It compares a fresh output in an honest call, which (d) does not count. So a query still costs at most $`2 \cdot 2^{-256}`$. *Steps 2, 3 and 5* stand, as the root of a pair hashes all seeds that both ends hold.

*Step 4.* A window of an inner copy lies in $`H^\ast`$, and a label names its set and window, so distinct copies read distinct inputs. The game draws the strings of the other copies with a hidden root too, and knows them. Streams under point and cover name a direction, and each serves once. Both ends of an honest pair form one Sum, and toward a party of $`U^\ast`$ it reads copies whose window meets $`U^\ast`$, which are known.

*Step 6.* Images are masked sums. At $`\tau_0`$ read the corrupt openings from the log. The honest images sum to $`\mathbf{t}^\ast`$, the masks of honest pairs make them uniform given their sum, and a corrupt opening may be any vector. For shares fix an honest $`l`$. To an honest $`j`$ it sends $`f_l(x_j)`$ under a uniform cover, and $`j`$ accepts only this value. Let $`B`$ be the $`T - 1`$ places with derived values. Both $`B`$ and $`U^\ast`$ miss $`l`$ and have $`T - 1`$ members, so $`B \setminus U^\ast`$ and $`U^\ast \setminus B`$ have one size. Given $`f_l(0)`$ and the values on $`B \cap U^\ast`$, the values on $`U^\ast \setminus B`$ are a one-to-one affine function of those on $`B \setminus U^\ast`$. These are uniform, and no other message reads them. So the values of $`f_l`$ on $`U^\ast`$ are uniform and independent of $`\mathbf{a}_l`$. Put $`f = \sum_{l \in H^\ast}f_l`$. An honest share is $`f(x_j)`$ plus values that corrupt parties sent or derived, which the game reads. They need lie on no polynomial. The proof of Lemma 2 (b) applies to $`f`$.

For (h), each copy reads the salt and a label of its own, whoever dealt its seeds, and $`\pmb{\psi}`$, openings and shares enter no rest. All rests of one size sum the same counts of independent copies at each weight and variance, so they have one distribution. $`\square`$

Lemma 4 is proved on paper.

| $`T`$ of $`N`$; $`h`$ | budget, with each variance less four squared steps | variance of a rest over $`\rho^2`$: $`T`$ sign; all sign | $`F_h`$ | inner copies | $`\Lambda_{\rm emb}`$ | price of exact draws | a weighted sum stays under |
|-|-|-|-|-|-|-|-|
| 13 of 19; 2 | 0.99931 | 3.869; 0.558 | 3.818 | 336 | $`2^{-91.6}`$ | $`2^{-75.0}`$ | $`2^{48}`$ |
| 13 of 19; 3 | 0.99931 | 2.940; 0.453 | 2.924 | 329 | $`2^{-91.6}`$ | $`2^{-75.2}`$ | $`2^{48}`$ |
| 13 of 19; 4 | 0.99940 | 2.552; 0.422 | 2.531 | 231 | $`2^{-92.1}`$ | $`2^{-76.5}`$ | $`2^{48}`$ |
| 17 of 25; 2 | 0.99928 | 4.868; 0.552 | 4.812 | 1,728 | $`2^{-89.2}`$ | $`2^{-72.0}`$ | $`2^{51}`$ |
| 17 of 25; 3 | 0.99935 | 3.598; 0.441 | 3.578 | 1,758 | $`2^{-89.2}`$ | $`2^{-72.0}`$ | $`2^{52}`$ |
| 17 of 25; 4 | 0.99934 | 3.035; 0.405 | 3.006 | 1,416 | $`2^{-89.5}`$ | $`2^{-73.2}`$ | $`2^{52}`$ |
| 17 of 25; 5 | 0.99930 | 2.736; 0.384 | 2.710 | 1,218 | $`2^{-89.7}`$ | $`2^{-72.5}`$ | $`2^{52}`$ |
| 23 of 34; 4 | 0.99942 | 3.770; 0.390 | 3.732 | 16,504 | $`2^{-86.0}`$ | $`2^{-68.5}`$ | $`2^{57}`$ |
| 23 of 34; 5 | 0.99939 | 3.311; 0.366 | 3.273 | 18,889 | $`2^{-85.8}`$ | $`2^{-67.8}`$ | $`2^{57}`$ |

**Table 3.** What the proof reads of the keys, on ML-DSA-87 at $`\rho = (1.0, 0.663)`$ and in the worse part, to the nearest digit.<sup>[computed](../code/calc/variants/group_keys_key.py)</sup> The price is that of Rime's sampler on the inner copies and the $`m`$ noises, as a divergence of order $`2^{14}`$. The last column is in units of $`2^{-29}/D\bar\kappa`$, for all values that the sampler can return. On ML-DSA-65 at $`(7.2, 1.475)`$, 13 of 19 with $`h = 4`$ has the budget 0.99934, the price $`2^{-76.2}`$ and sums under $`2^{51}`$. A brute force on whole matrices, at seven sizes from 3 of 5 to 7 of 10, gives each coalition all that it holds and the key less the rests of each set of $`T`$ or more. The key keeps exactly one over the budget, so handing out $`\mathbf{y}`$ loses nothing there. With halved variances it keeps one half. At a rounding of variance 0.05 the bound of Lemma 2 (a) is void, and in an exact sum on one coefficient the masses move by a factor $`e^{5.6}`$. On the integers in place of the grid the budget of Lemma 3 would read 1.05 on triples at 17 of 25. On ML-DSA-87 the key has a deviation of 13 to 18, and it widens a summed response by under 0.01% in both formats.

## 4. The theorem

The model is [that of the five rounds](glaze-keygen.md#2-the-model-and-the-lemma), with the duties of its specification read for this key. Rows 1 to 14 of Table 4 join the tables that CheckList reads under numbers of their own, which no other table uses, and the class of a row holds $`h`$ and the modulus. A list holds a centred row, as (L1) asks, and this row may take any bar (the least count of the test on a file), since [any file is safe](glaze-centred.md#3-theorem). Weights and rows stand for $`T`$ signers, and for all 25 at 17 of 25 on groups of up to four. Other sizes need their own. A signer forms $`\mu`$ itself, as in [Glaze's specification](../specs/glaze.md#9-the-session).

**Theorem 5.** Take a class of Table 2 with shares modulo $`q`$, and a list of its rows among 1 to 14.
- (a) *Key generation.* [The theorem for five rounds](glaze-keygen.md#3-the-theorem) holds for the rounds of section 2, with $`(1 + 2^{-14})e^{\Lambda_{\rm emb}}`$ in place of $`e^{\Lambda_{\rm grid} + \Lambda_0}`$, $`\mathsf{Adv}_{\rm cont}`$ in place of $`\mathsf{Adv}_{\rm grid}`$, and $`2^{-71.5}`$ in place of $`2^{-73.9}`$ for the draws of the key.
- (b) *A dealer.* In the game of Theorem N, with Keys added as in Lemma G′ (g) and [the rule on <i>g</i> for dealt keys](second-committees.md#glaze), the same holds with no $`\varepsilon'_{\rm gen}`$, with $`1/R`$ the chance that one deal passes, and with $`\varepsilon_{\rm run} = Q_h2^{-246}`$.

The reduction loses under 0.45 bit beside $`\log_2R`$, at an advantage of $`2^{-192}`$.<sup>proof, as a change of the proofs of Glaze's theorem, of Theorem N and of the theorem for five rounds; the premise on programs is that of Theorem N; constants [computed](../code/calc/variants/group_keys_rows.py)</sup>

Theorem 5 is proved on paper. [Section 7](#7-rules-limits-and-open-steps) lists its limits, worst first. It also gives the rules that the steps of section 2 must obey and what leaks when each is left out. The worst limit is the veto held by one party, which [the tied form](#9-an-option-against-the-veto) removes on ML-DSA-87 for listed sets of honest parties, beside at most $`N - T`$ cheaters and with no cloned run. Proposition 9 bounds the key, and that such a key signs is computed on a model.

*Proof.* The list below names each place where those proofs read the key. Rows 1 to 14 meet (R1) to (R7). Rests lie on the scale $`D \le 2{,}520`$, as Glaze's do, and $`\omega^2 \le 0.081`$ and a passing entry under $`2^{20.2}`$ meet Lemma N6, so KeyCheck and the signer's programs serve as written. Three places need a word.

*Responses.* An answer is uniform under the masks of honest pairs until all honest signers have answered under one label. The label holds the content, and the content fixes the set, by Glaze's Lemma 7 (c). So the last answer shows the sum of the honest nonces plus $`c`$ times the sum of their weighted shares, which is $`\mathbf{s}^\ast_1`$ plus a known vector. With one honest signer nothing is masked, and its weighted share is itself this sum. No lemma asks a share to be short.

The masks on each response keep the last answer from showing more than this sum. [The rule on masks in section 7](#7-rules-limits-and-open-steps) says what a response gives away without its mask, or under the weight of another set.

*The write of Lemma F* asks for independent coefficients and a bound on the masses in the first part. Given the past and the known values, Lemma 2 (a) gives both, with masses under 0.4 at $`\sigma_\ast \ge 1`$ and under $`1/9`$ on ML-DSA-65.

*The end.* After Game 8 the aborts on failed draws and on KeyCheck are dropped, and the hidden draws are read only through $`\mathbf{y}`$ and $`\mathbf{t}^\ast`$. Lemma 3 applies. Its reduction hands out $`\mathbf{y}`$ at the numbering, fixes $`\mathbf{t}^\ast`$ at $`\tau_0`$ and sets the last honest opening from it. For (b) one message shows, the digest of the public key by which the dealer reserves it. The write of Lemma F stands at this moment, and the game computes the digest from $`\mathbf{t}`$. Part (b) speaks for one started deal, and deals that are dropped add up. The hidden strings are the seeds and roots inside $`H^\ast`$, two secrets of each honest party and the dealer's bytes and key, under $`2^{10}`$ in all, and the values of $`f`$ on $`U^\ast`$ are uniform by the argument in Lemma 4. Each draw of the dealer has an input of its own that holds its key, so these values are uniform and independent unless a query holds the key or the bytes.

*Free fields.* A seed that a corrupt party deals belongs to a set that meets $`U^\ast`$, and (G4) makes it equal at its honest holders. A commitment at a corrupt place has one opening, which the game reads at $`\tau_0`$, and any vector may stand behind it. Points from corrupt parties are known values in Lemma 4 (d), and they move only the sum of a response (limit 1). A request picks kid, row and set, and the signer forms rest, weight, masks and $`\mu`$ from them, so Lemma 2 (b) reads the values of this set. Version and use come with the description. So no run lies under a description of (b), and a string of (a) never loads in the short form, since step 13 gives it the label for runs. Refused tries at reserve, confirm, import, Load, (G10) and a verifier read public values, tags and an unchanged store, so the games answer them with no hidden value. Tags and channels of a deal serve the duty that entries arrive in secret and unchanged, and the bound holds no term for them. $`\square`$

| In those proofs | Here |
|-|-|
| Game 2: estimates handed out | $`\mathbf{y}`$, all other copies, and the values of $`f`$ on $`U^\ast`$ |
| Lemma K | Lemma 2, with Lemma 4 (d) under key generation |
| Lemma G′ and its Table 1 | Lemma 4; nothing stands where $`\mathbf{u}_0`$ and $`\mathbf{e}^\ast`$ stood |
| Lemma D, one rest | a rest is one weighted sum, under $`2^{63}`$ by Table 3, and one rounded division; any program that returns these integers serves, and (d) holds as written |
| pair keys; one public key | Lemma 4 (c) and (a) |
| Lemma 9 (c), the pick loop | the sum of the rests by Lemma 2 (b) |
| Lemma 11 (a), the key's draws | Table 3; masks, points and covers are exactly uniform |
| Game 9, Lemmas E2 and E3 | Lemma 3, with no Rényi step on the narrow key |
| Lemma X; more signers | Lemma 4 (h); weights for each listed size that meet (1) |

*The list of changes.* All other lemmas read neither pieces nor estimates.

## 5. Prices

Table 4 shows rows 1 to 14, the rows that Theorem 5 uses, with the loss of the reduction in bits and the chance that a key fails.

| row | format; $`T`$ of $`N`$; $`h`$; signers | deviations: first; second; centred row | $`B`$ | $`\Lambda`$ | $`n`$ | block | $`Q_a(Z - 1)`$ | total past ±11 | $`\eta_2`$ | loss, bits | a key fails |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 1 | 87; 13 of 19; 2; 13 | 110,000; 24,000; 60,000 | 0.0889 | 3.054 | 15 | 22 | 0.230 | −558 | −45.5 | 0.434 | 0.004 |
| 2 | 87; 13 of 19; 3; 13 | 110,000; 23,500; 60,000 | 0.0791 | 2.724 | 14 | 16 | 0.229 | −688 | −45.5 | 0.432 | 0.006 |
| 3 | 87; 13 of 19; 4; 13 | 102,500; 23,500; 45,000 | 0.0746 | 2.572 | 13 | 13 | 0.230 | −770 | −45.6 | 0.433 | 0.006 |
| 4 | 65; 13 of 19; 4; 13 | 130,000; 28,000; 55,000 | 0.1411 | 4.798 | 19 | 125 | 0.237 | −265 | −45.2 | 0.444 | 0.004 |
| 5 | 87; 17 of 25; 2; 17 | 112,500; 25,500; 55,000 | 0.1094 | 4.275 | 18 | 74 | 0.229 | −340 | −45.1 | 0.439 | 0.006 |
| 6 | 87; 17 of 25; 3; 17 | 112,500; 25,000; 50,000 | 0.0962 | 3.772 | 17 | 45 | 0.228 | −416 | −45.1 | 0.437 | 0.005 |
| 7 | 87; 17 of 25; 4; 17 | 110,000; 24,500; 50,000 | 0.0902 | 3.542 | 16 | 36 | 0.231 | −460 | −45.2 | 0.442 | 0.006 |
| 8 | 87; 17 of 25; 5; 17 | 110,000; 24,500; 55,000 | 0.0855 | 3.362 | 15 | 30 | 0.232 | −501 | −45.3 | 0.444 | 0.006 |
| 9 | 87; 17 of 25; 2; 25 | 102,500; 22,500; 50,000 | 0.0506 | 2.430 | 13 | 12 | 0.231 | −991 | −46.1 | 0.442 | 0.004 |
| 10 | 87; 17 of 25; 3; 25 | 105,000; 22,000; 60,000 | 0.0465 | 2.239 | 12 | 10 | 0.230 | −1,160 | −46.2 | 0.441 | 0.005 |
| 11 | 87; 17 of 25; 4; 25 | 102,500; 22,500; 55,000 | 0.0440 | 2.123 | 12 | 9 | 0.225 | −1,290 | −46.2 | 0.435 | 0.007 |
| 12 | 87; 17 of 25; 2; 17 | 115,000; 23,500 | 0.1239 | 4.825 | 20 | 128 | 0.230 | −277 | −45.0 | 0.441 | 0.003 |
| 13 | 87; 17 of 25; 3; 17 | 112,500; 22,250 | 0.1128 | 4.404 | 18 | 84 | 0.231 | −323 | −45.1 | 0.443 | 0.005 |
| 14 | 87; 17 of 25; 4; 17 | 107,500; 22,000 | 0.1050 | 4.107 | 18 | 63 | 0.231 | −363 | −45.2 | 0.443 | 0.006 |

**Table 4.** Rows with cells of 11 bits and $`W = 3.5`$, on the widths $`(1.0, 0.663)`$ or $`(7.2, 1.475)`$. Exponents are base 2. The loss includes the samplers and takes the ripple at $`D_0`$, and the theorem's $`2^{-40.5}`$ adds under 0.002.<sup>[computed](../code/calc/variants/group_keys_rows.py)</sup> The last column, whose entries add over the rows of a list, is the union bound over all sets of the size, by splitting on normal coefficients.<sup>estimated</sup>

*Premises and margin.* The core relies on MLWE with continuous errors (rung 3) and on SelfTargetMSIS of the format. The machinery is the same as Glaze's (rung 4a), and key generation uses ML-KEM-1024 and ML-DSA-87. On ML-DSA-87 the instance is shared with [the key on two blocks](glaze-block-keys.md#4-the-theorem), at [an estimated](../code/calc/margins/narrow_keys.py) 242.8 bits in gates. The bound is set by the proofs at 192 bits, [about 5 bits above ML-DSA-65's level](glaze-variants.md#ml-dsa-87). On ML-DSA-87's verifier this is the narrower key. It has the parameters of category 5, but this estimate places its level at about that of ML-DSA-65. Row 4 has [Pingo's instance](pingo-keys.md#3-the-model-and-the-lemma).<sup>estimated</sup>

*23 of 34.* Lemmas 2 and 3 apply to the keys at 23 of 34 in Table 3, but Theorem 5 does not. Their scale is $`D = 27{,}720`$. On the two rows that the script fits there, the centre is off by about $`2^{-43}`$, while the target in (R5) is $`2^{-44}`$. An entry that passes can be as large as $`2^{23.2}`$, higher than the $`2^{21}`$ below which Lemma N6 (c) bounds the values of KeyCheck. Lemma 4 (g) needs KeyCheck to refuse a rest with an entry of size $`2^{21}`$ or more, so at this size the refusal must be a step of the check. The string of listed sets, at 4 bytes a set, names only 32 parties. Apart from (R1) to (R7), the constants of Glaze's Table 3c that read $`T`$ and $`h_{\max} = 12`$ are open at this size. The cost of exact draws is also larger than the $`2^{-71.5}`$ in Theorem 5 (a).<sup>[computed](../code/calc/variants/group_keys_rows.py)</sup>

*Groups of $`m`$.* With $`h = m`$ at 17 of 25, the factor is 2.40, matching the factor on Glaze's key. A party stores 735,471 seeds (23.5 MB), a rest reads 520 copies, and there is no need to recentre.<sup>[computed](../code/calc/variants/group_keys_key.py)</sup> Independently of $`h`$, public strings increase a store at 17 of 25 by 0.23 MB. Most of this is the 25 key pairs in the description (104 kB) and the 25 signatures in the certificate (116 kB).

## 6. Measured attempts and what dropped rules give away

[A toy](../code/calc/variants/group_keys_toy.py) implements a key at 17 of 25 for each of $`h = 2, 3`$ and 4. It uses exact rests, masked responses, an ideal rejection test and dealt coins, and it leaves out the proofs. On rows 12 to 14, 44 signatures by random sets needed an average of 187, 120 and 67 attempts. The model predicts $`177 \pm 62`$, $`100 \pm 25`$ and $`72 \pm 16`$. The variances of 170 rests matched the model within 0.5% on average. The toy also shifted all inner copies with the weights rounded to $`2^{-24}`$, and separately with a scale not divisible by 7. In both cases the shift failed to move every honest rest by exactly the shift over $`t`$ in all places.<sup>[measured](../code/calc/variants/group_keys_toy.py)</sup>

**Dropped rules.** [A second toy](../code/calc/variants/group_keys_inputs.py) mounts the attacks of the table below on the steps of Tables A to C. It runs at 4 of 6 and 5 of 8, sizes that only the toy admits. It treats values as linear forms over a small field, and what the adversary learns follows from the rank of its view. Added to the view is the mean of many releases by each set whose responses sum with no hidden mask left. The toy idealizes hashes, the KEM, signatures, the key check and the signing steps that precede Answer. When all rules are in place, a false point still bars its receiver while revealing nothing (limit 1). The honest runs on pairs and on triples included this play.<sup>[measured](../code/calc/variants/group_keys_inputs.py)</sup>

| Test or rule dropped | What showed or passed | in the crates |
|-|-|-|
| one class for a list; both this and the scale $`D`$ in (V1) | an honest party answers in a set smaller than $`T`$, and the key\* comes out | keys-list-size; keys-key-scale |
| one class, on lists that mix only $`h`$ | the key\* | joined-list-h |
| the use, at a run | a key with a veto of one cheater loads on a dealer's description | duties |
| numbers from the code | the key; a long key, when the noise is wide; in the tied form $`\mathbf{P}\mathbf{s}^\ast`$, or a veto | three-head |
| count and bytes from the host; the count only; an approval for each start | a planted key; a key beyond the cap on runs; all counts spent | duties |
| a member deals each seed (against party $`x \bmod N`$) | the key | the vectors |
| points from 1; $`T - 1`$ derived points | honest parts, sometimes; the key | the vectors; three-derives |
| the set in the label of a copy | the key | copies-set |
| (G5); a listed row; members below $`N`$; a rising set; the size of a set, in (G10) | a first check under a live key | three-check; store-serves; store-below; store-rising; store-serves |
| a direction in points; covers; masks on images | sums on honest parts; the key, sometimes; one image | three-paired-ends; three-cover; three-mask |
| (G4), with root and Sum in agree | different seeds under a certificate | three-same-root |
| agree; the point in it; root and Sum in it | a veto that the coordinator holds by itself | three-agree; three-agree-point; three-paired-root |
| Sum in agree, with another build present | the key\*; copies beyond the budget | three-agree-sums |
| a party's own com; (G7) at a party's own place; at other places | a planted key | three-own-entry; a test on each place; three-commit |
| the set in a dealer's draw; set and kind; did in its key | the key | the vectors; deal-did |
| the dealer's test of degree | after a fault, a set signs nothing | deal-points |
| erasure of the dealer's key; of the channel keys | the key, on a later read | duties |
| the tag on an entry; the keyed tag, against one write | a false body loads | duties |
| (G9) in Keys; (G11) | the key\*, on a fault or another build | store-sound; store-drawn |
| (G9) with (G11) | unchecked rests | the same |
| the named dealer; the digest of G11; the test of a confirmation | a planted key loads; the true deal is barred | duties |
| the mark of a stop on disk | new verdicts after a restart | duties |
| the size of a set, in all of (G10), (B5), (V1) and section G7, with the weights for $`\lvert S\rvert`$; a rising set, in all of (G10), (B0), (V1) and section G7; both parts also with the key check at Keys, which refuses a rest on $`T - 1`$ members at full size | the key\* | store-serves with class-size; store-rising |
| entry, weights and Lagrange weight of the set; the place of the entry | the key\* | class-size; a test on sessions |
| masks on a response; on each value; a party's own $`\mu`$ | one response, or part of one; a release on another message | the base |
| at a verifier: certificate, form, the dealer's word, did, kid | a planted, foreign or unused key | three-signature; three-did; three-kid |
| the form of Load; label and zeros together | a planted key at all honest parties but one, in the tied form | three-run-name |
| tied: covers on all polynomials | the second part of the key | |
| tied: $`\mathbf{P}\mathbf{u}`$, under two builds; each with $`\mathbf{P}\mathbf{u}`$: cm2 in cm, second coins at other places, the own second coin | sums on a certified key, by unlike matrices | |
| tied: the own com | a planted key | |
| tied: the version; cm2 in cm; second coins at other places, or at all; coin after points; each round once; both degrees; size; the own $`\mathbf{z}`$; $`\mathbf{z}`$ in lst | a veto of one cheater | |

**Table D.** On the toy, each attack succeeded when its rule was dropped.<sup>[measured](../code/calc/variants/group_keys_inputs.py)</sup> A star marks a key that appears in a view that also contains the offsets $`\mathbf{y}`$, which the proof hands out and a coalition does not hold. The last column names the corresponding tests in the crates: a change to the code that makes a test fail, or what stands in for one, in [key generation](../code/glaze/keygen/tests/mutants.tsv), [keys on groups](../code/glaze/groups/tests/mutants.tsv) or, for the first row, [the joined signer](../code/glaze/joined/tests/mutants.tsv). These crates run the rounds of section 2 and a dealer modulo the prime of [the joined form](glaze-groups.md), store seeds only, and leave duties to the host. They do not run the tied form, whose rows rest on the toy alone.

A list that mixes classes does not name any one class. Hence the plays on one class use the first row for the key, the copies and the windows, and the row of a rest for that rest's weights. In the first play the list has a row for 4 of 7 and the key is at 5 of 8, a size with the same $`D`$. On a row of another scale, (V1) refuses the set, which forces the play to drop both tests. This situation arises on rows 1 to 14 of Table 4, in which a different $`T`$ comes with a different $`D`$. Where a list mixes only $`h`$, the plays list two rows for $`T`$ signers, and the weights for one $`h`$ fail (1) on the copies of another. In the case of all $`N`$ signers they satisfy it, unless the copies are those for $`h = 2`$. Sets smaller than $`T`$ have no weights, so in the play on their size the request names the weights for $`T`$. If only the size test is dropped, the rest for a set of another listed size meets its first check at that row under a live key, and the verdict shows.

The play on the use starts from an approved start, which names no description on the toy. Its veto is the veto of limit 1. The rule prevents a run, with this veto, on a description that the application approved for a dealer.

The play on the keyed tag assumes one write to an honest party's store, a write that the model excludes. In the set that repeats the honest signer, three parties fill four places, something the ideal steps permit. This play concerns the ideal steps only, since the engine keys its channels by place. The plays on a verifier's first four tests hand it the kid of the offered record. For the veto on second coins at other places, the cheater keeps trying coins until a matrix of six rows passes its long part. At full size, the bound $`2^{-39}`$ of Proposition 9 would then hold for each try rather than for each run. If the test is dropped at all places, or cm2 is left out of cm, the play needs no tries.

In these plays a verifier refused the key of a run on a dealer's description, since it requires the dealer's word. The key did not appear beside a false entry, because a hidden mask remains in each sum with its holder and a second honest signer. A party's own seed and the commitments in lst protect against copied runs, which the toy does not play. A rank over the field cannot detect the leak modulo $`m`$ of section 7, and the plays accordingly never try a noise that is too narrow.

## 7. Rules, limits and open steps

**Required rules,** on top of [those of the five rounds](glaze-keygen.md#6-rules-and-limits). Each protects a step of section 2 and is stated with what leaving it out would reveal. The variance figures use full matrices from 3 of 5 to 7 of 10. They are computed on the key minus the rests, skipping the step from releases to that vector. All other figures are for 17 of 25.<sup>computed: [variances](../code/calc/variants/group_keys_key.py), [shares](../code/calc/variants/group_keys_rules.py)</sup>

- *The set in the label of a copy.* If a label carries only the window and the size, a copy that must stay tied to the key is, as a string, identical to a copy for a set with a corrupt member, and the key is left with no variance.
- *One rule for windows, and one program.* If the members of a window diverge, through another order of $`Z`$ or another seed, they end up with one copy apiece. On all sets of more than $`h`$ parties this leaves between 0.59 and 0.76 of the variance. Another seed also splits apart the copies of smaller sets, and there less may be left. If one party's program reads a sign the opposite way, 0.12 to 0.22 remains, and yet the key check passes. (G4) checks the seeds against one another. Sum detects the flipped sign and compares the rule for windows on one set of each size that has a window for the pair. It does not stop a transient fault in another copy, which the Sum of the five rounds on replicated pieces does.
- *Masks on each response, and the weight of its own set.* Let an honest $`j`$ sign in a set with a second honest signer $`l`$ and all corrupt parties but $`u`$. The weighted share of $`j`$ then equals the honest part multiplied by $`x_l(x_u - x_j)/((x_l - x_j)x_u)`$, a fraction like $`44/23`$. A response that lacks its mask reveals $`c\mathbf{s}^\ast_1`$ modulo the denominator. On a model, two responses, at 23 and 19, disclosed all 1,792 coefficients with no offset known, and so one leaked pair key gives the key after two releases. The same effect comes from the weight of another set and from a share that loads as zero. A set one party short gives the key only if the key check at Keys is dropped as well: its rest has 2.3 to 2.9 times the variance, and on each row it failed the check in all 4,000 draws.<sup>[computed](../code/calc/variants/short_set_rests.py)</sup> (G10) turns a short set away before any draw, leaving no such verdict to reveal.
- *A cover on each point that is sent.* If the cover is dropped, 84% of coalitions read all honest parts.
- *A direction in the streams of points.* If it is absent, two honest dealers share a hidden value, and the points seen by one coalition pin down eight linear forms in the nine honest parts.
- *Commitments before openings.* On this key they keep any one party from setting $`\mathbf{t}`$.
- *The sent point in agree.* Leave it out and the coordinator alone keeps a veto.
- *One modulus.* The class states the modulus of $`f`$, and the masks on responses use that modulus as well.
- *Exact weights and the scale $`D`$.* If the weights are rounded, or some $`t`$ fails to divide the scale, a rest stops being the key over $`t`$ plus a known vector, and its low digits depend on the key. We have found no attack, as these digits are dwarfed by the nonce.
- *The noise $`\pmb{\psi}`$.* Without it, Lemma 2 (a) no longer holds, as the roundings of $`m`$ parts disclose the key modulo $`m`$. Copies on $`m\mathbb{Z}`$ need no rounding, yet they disclose the key modulo $`m`$ in each of their offsets.
- *A seed reserved for the single copy.* Let a run be cloned and fed other seeds for the sets whose other holders are all corrupt. If these seeds went into the hash of a party's root, each replay would send the points of a new part and thereby reveal the first copy under one more noise; between 87 and 98 replays would halve the variance. With a reserved seed, a replay sends the same part.
- *Numbers from the code.* Any description that could name $`h`$, the variances or the weights would violate (1) or (2).

**Limits,** the worst first.
1. *A veto kept by one party.* No step ties the party's points to its image or bounds its part. It can deal points from a different vector, and sessions then sign only if it or a coordinator corrects the sum. A play on triples at 17 of 25, with no rule relaxed, bears this out.<sup>[measured](../code/calc/security/attacks-glaze-group-keys-runs.py)</sup> The five rounds on replicated pieces stop up to $`N - T`$ cheaters from moving the image. At these sizes, however, one party can widen that key and keep a milder veto. The $`N - T`$ free offsets of a lone author mean that test signatures unmask it only on suitable sets. At 7 of 10, 13 of 19 and 17 of 25, modulo $`q`$ and modulo the prime $`p' = 2^{20} - 3`$ of [the groups form](glaze-groups.md), no offset passes the $`N`$ cyclic runs of $`T`$ parties. The reason is that the $`k`$-th run without the author is where its $`k`$-th receiver first appears, with a nonzero weight, so these runs are enough at all sizes. Other lists that leave each party out in turn can fail to catch the author. With four sets that leave out each party, between 1 and 7 dimensions of offsets pass for every author, and 200 lists of $`N`$ random sets, with one set lacking each party, miss between 40 and 42% of the authors.<sup>[computed](../code/calc/variants/group_keys_trial.py)</sup> The same pattern can be produced for an honest party by the coordinator or by one cheater, which is why no party is named. If at most $`N - T`$ parties cheat and no run is cloned, [the tied form](#9-an-option-against-the-veto) on ML-DSA-87 gives no party a veto on a listed set of honest parties. Proposition 9 proves the bound on the key, up to $`2^{-39}`$ in each run, and computation on a model confirms that such a key signs.
2. *Cloned runs* are not covered by the proof, as with limit 2 of the five rounds, and they cost more here. A run that is replayed on a machine restored with its disk counts as cloned, here and throughout this file. Each replay of one party discloses a new verdict of (G5), on hidden copies that do not change and on others chosen by the coalition. Many replays then uncover part of the hidden vector.<sup>sketch</sup>
3. *A lasting seed opens recorded runs.* A recording, $`T - 1`$ stores and the lasting seed of one honest party open its root with another honest party if it dealt none of their hidden seeds. At $`h = 2`$ this happens for some other honest party in 99.9% of cases, and at $`h = 3`$, 4 and 5 in 37, 3 and 13%.<sup>[computed](../code/calc/security/attacks-earned-nearer-lasting.py)</sup> The root leads to their pair key, and from two responses the key then follows. It also determines the $`T`$-th point of both their polynomials, and with it both parts. If the party dealt no hidden seed at all, the first part of the key can be derived from the recording without needing a response. Played at 17 of 25, these steps deliver the pair key and the shared parts at $`h = 2`$ and 3, and a forgery at $`h = 2`$. On the same steps in Rime with earned responses, forgeries came from the recording alone at 17 of 25 and at 7 of 10.<sup>measured: [these keys](../code/calc/security/attacks-glaze-group-keys-runs.py), [earned responses](../code/experiments/attacks-earned/tests/earned_keys_seed.rs)</sup>
4. *The check on all sets is lengthy.* Counting puts it at about 33 minutes of one core on triples for all sets of 17 of 25, or 51 for all sizes from 17 to 25, and gigabytes.<sup>[computed](../code/calc/variants/group_keys_key.py)</sup> The count prices one table that holds each copy once. The crate for [the joined form](glaze-groups.md#7-rules-limits-and-open-steps) draws copies again and takes 1.3 to 2.2 core-hours on groups of three to five.<sup>[measured](../code/calc/variants/glaze_groups_check_work.py)</sup> If instead a set is checked on first appearance, its verdict is revealed under a live key.
5. *A lost store.* The shared seeds could be resent by other parties and the share rebuilt, but the party's own seed is gone. A replacement adds a copy, 1 to 2% of the budget, and calls for a new check. The steps of section 2 hold no repair. [A renewal](glaze-renewal.md) moves a key to new seeds within a budget fixed when the key is made, but only a key of its own version that was dealt or made in its tied form.
6. *The pool remains.* This key alters the rests but leaves the pool untouched: a new set of signers still prepares a pool of attempts, as in Glaze.
7. *Several descriptions.* [Corollary 3 on several descriptions](glaze-menu-descriptions.md#3-the-theorem-on-several-descriptions) lifts Theorem 5 (a) to any number of them. It comes with larger terms for key generation, a term for each version and format, in which $`R`$ counts the numbered names on all descriptions of this kind, so that each doubling costs a bit, and the rule on $`g`$ at hosts that take dealt keys.<sup>proof, at the marks of Theorem 5</sup> A lasting seed that several descriptions share may serve only enrolment and the runs of section 2 and of versions 1 to 3 of [the specification](../specs/glaze-keygen.md#4-the-rounds) (premise (L) of the corollary's file). It must serve no deal, renewal or other version. The tied form of section 9 is not covered.
8. *The limits of Glaze still apply:* doubling the restarts of key generation costs a bit each time; any $`T`$ stores give the key, including on a key for listed sets; the key on ML-DSA-87 appears to be category 5 but is not; cheaters are not identified; a cloned process that answers twice gives its share away; one honest approval counts; and for this key strong unforgeability is open, as are adaptive corruption and quantum queries under Theorem 5. Adaptive corruption under the joined form on a lasting engine key has [a proof by a guess](glaze-lasting-adaptive.md) of the corrupt set, for classical queries and at a factor of 21.0 bits at 17 of 25, for a dealt key and for a key from the five rounds modulo $`p'`$. There is [a static proof against quantum queries](glaze-menu-quantum-keys.md#2-the-lemma) for the five rounds modulo $`p'`$ (version 3), and [a further file](glaze-lasting-quantum-keys.md#3-the-theorem) ties it to signing on a lasting engine key, under further rules and wider constants.

For a dealer with exact draws, Lean proves [what stays hidden](../lean/Ml87/Glaze/Groups/Statement/Hidden.lean) on the classes and the modulus of the joined form. For the same dealer, Lean also proves [the counts of windows and Lemma 2](../lean/Glaze/SetCounts/Statement/Key.lean), excluding the bound $`\sigma_\ast^2 \ge \rho^2`$. This holds on every key with $`2 \le h \le 5`$, $`m \le 9`$ and copies of more than four squared steps, under every prime modulus greater than $`N`$. In that setting Lemma 3 is proved as well, on [ML-DSA-65](../lean/Glaze/SetCounts/Statement/Embed.lean) and [ML-DSA-87](../lean/Ml87/Glaze/SetCounts/Statement/Embed.lean), provided its budget is below 1. That proof ends at MLWE with continuous errors, for a reduction on exact reals. Lean checks no other lemma, theorem or proposition of this file. Lemma 4, Theorem 5 and the bounds of sections 1 and 8 have pen-and-paper proofs only.

## 8. Other measures: seeds, draws, opened sums and dealt vectors

**By the number of seeds.** A string that hashes several seeds is hidden from $`J`$ only if all holders of one of these seeds lie in $`x`$. Let $`g(x)`$ be the size of the largest set of holders inside $`x`$.

**Proposition 6.** Let $`f = T - 1`$, let all pairs have keys, let a party hold $`n`$ further seeds in the mean, and fix $`\lambda`$. Put $`\beta_s = \max_{g \le s}\lVert M_g\rVert^2`$. Then Theorem 1 (i) holds with the mean of $`\beta_{g(x)}`$ over $`x`$ in place of the largest norm. This mean is at most $`\beta_2 + \sum_{s \ge 3}\theta_s(\beta_s - \beta_{s-1})`$, where $`\theta_s \le \min(1, \sum_{s' \ge s}u_{s'})`$ for some $`u \ge 0`$ with $`\sum_su_s\binom{N-1}{s-1}/\binom{m}{s} \le n`$.<sup>proof</sup>

*Proof.* In the proof of Theorem 1 (i), weight $`\lVert\phi_H(x)\rVert^2`$ by $`\beta_{g(x)}`$. Whenever a part $`\phi_H(x)`$ is not zero it has $`\lvert H\rvert \le g(x)`$, so each row of $`M_{\lvert H\rvert}`$ that matters is divided by no less than its norm. Write $`u_s`$ for the mean number of sets of holders of size $`s`$ inside $`x`$. This number bounds the fraction of the $`x`$ with at least one such set, and with $`N_s`$ such sets, $`u_s = N_s\binom{m}{s}/\binom{N}{s}`$ at a cost of $`sN_s/N`$ seeds per party. $`\square`$

**The simple class.** Call a sharing *simple* if each draw names a set $`Z`$, its group lies in $`Z`$, a rest of $`i`$ reads it only when $`Z \setminus \lbrace i\rbrace`$ is absent, and the proof ties it to the key, with a fixed precision, exactly when $`Z \subseteq x`$. Here $`F`$ is the factor that this tie certifies: the largest variance of a rest times the largest sum of precisions over the $`Z`$ inside one $`x`$.

**Proposition 7.** Let $`f = T - 1`$ and $`T \gt m`$. In a simple sharing the total weight of $`i`$ on the draws of $`Z`$ is $`1/z\binom{m}{z}`$ for each $`i \in Z`$ and $`z = \lvert Z\rvert \le m`$. So a rest reads at least $`2^{m-1}`$ draws, and $`\sqrt{mF} \ge \sum_z\mathbb{E}_Z\sqrt{\sigma(Z)}/z`$. Here $`Z`$ is uniform of size $`z`$, and $`\sigma(Z)`$ is the least $`\sum_{i \in Z}1/B_i`$ over precisions $`b_H`$ of sum 1 on the groups inside $`Z`$, with $`B_i = \sum_{H \ni i}b_H`$. If these groups have at most $`g`$ members, $`\sigma(Z) \ge z^2/g`$.<sup>proof</sup>

*Proof.* Fix $`S`$ and the set $`W`$ of absent parties in $`x`$. The product of the rest of $`i`$ with $`\psi_x`$ is a number $`Q_i(W)`$, and these sum to 1 over each set of $`t = m - \lvert W\rvert \lt T`$ signers. So all equal $`1/t`$, and Möbius inversion over $`W`$ gives the weights. Average the variance of a rest over $`x`$ and $`i \in x`$ with $`x \setminus \lbrace i\rbrace`$ absent, average the sum of precisions over $`x`$, and use the Cauchy-Schwarz inequality. $`\square`$

| seeds other than pair keys, 17 of 25 | 0 | 24 | 276 | 2,024 | 10,626 | 42,504 |
|-|-|-|-|-|-|-|
| all linear rests, at least | 4.81 | 2.86 | 2.53 | 2.44 | 2.40 | 2.38 |
| simple sharings, at least | 4.92 | 3.79 | 3.14 | 2.79 | 2.63 | 2.55 |
| all groups up to $`h`$, simple | 4.92 | | 3.67 | 3.10 | 2.80 | 2.63 |

**Table 5.** Lower values of the factor, to the nearest digit.<sup>[computed](../code/calc/variants/group_keys_seeds.py)</sup> The second row comes from a linear program. A key held by $`g`$ members of $`Z`$ serves $`Z`$ only if each $`x`$ around $`Z`$ holds a seed with $`g`$ or more of its holders in $`Z`$, so the chance of such a key is at most the mean number of these seeds. With no further seeds, and with all of them, both rows return Table 1. Neither bound is tight, since one large group inside a set can act as if it covered the set.

**Opened sums.** Key generation may open vectors that rests then subtract. This lies outside Theorem 1. Let an opened vector combine sums of draws over all groups and labels that hold at most $`e`$ given parties, and let it reveal nothing of $`\psi_x`$.

| 17 of 25 | none | $`e = 0`$ | 1 | 2 | 3 | the next $`h`$, with none |
|-|-|-|-|-|-|-|
| $`h = 1`$ | 9 | 9 | 8.23 | 7.36 | 6.30 | 4.81 |
| $`h = 2`$ | 4.81 | 4.81 | 4.70 | 4.52 | 4.14 | 3.58 |
| $`h = 3`$ | 3.58 | 3.56 | 3.53 | 3.48 | 3.34 | 3.01 |
| $`h = 4`$ | 3.01 | 2.99 | 2.98 | 2.95 | 2.90 | 2.71 |
| $`h = 9`$ | 2.38 | 2.37 | 2.35 | 2.33 | 2.32 | |

**Table 6.** The least factor, on labels inside the honest set.<sup>[computed](../code/calc/variants/group_keys_opened.py)</sup> Each new degree takes at least 1, 24, 275 and 2,000 more vectors, each sent by every party under masks (11 kB on ML-DSA-87). Under signed labels a dealer's noise lowers the entries of the last line at $`e = 1`$ to 3 by about 3%;<sup>[computed](../code/calc/variants/glaze_menu_sharing.py)</sup> under labels that lie inside or outside the honest set it changes no entry. Sums of all degrees come to 2.28 for $`h = 1`$, 2 and 9 alike, at millions of vectors. At low degrees opened sums therefore do not pay: seeds for groups with one more member gain more, at 32 bytes each. On groups of nine no larger group is left, and there [sums that their holders open as bytes](glaze-menu.md#3-opened-sums), with no masks, lower the factor from 2.40 to 2.33.

**Dealt vectors.** Measured in vectors instead of seeds, this key is large. At 17 of 25 a party can form more than a million distinct draws. By that measure, sharings on more blocks fill the curve between two blocks and the recursion. Suppose a part reads the signers of its block together with some counts of signers in other blocks. Then the program for [three blocks](glaze-block-keys.md#1-the-class-and-its-least-factor) extends to four.

| blocks; counts that a part reads | parts at a party, at most | largest part |
|-|-|-|
| 12, 13 | 3,797 | 4.45 |
| 8, 8, 9; all | 1,280 | 5.42 |
| 6, 6, 6, 7; all | 1,365 | 5.86 |
| 6, 6 and 6, 7; its own half | 376 | 6.79 |
| recursion to the end | 139 | 8.22 in the mean |

**Table 7.** 17 of 25.<sup>[computed](../code/calc/variants/group_keys_blocks.py); the last row as printed</sup> A sharing attains each value. Blocks of 5, 7 and 5, 8 give 6.74 on 666 parts. Every point but the first lies above the key on pair keys alone (4.87). [A further file](lower-bounds/few-vectors.md) improves three of these points and the second row of Table 5, and bounds the factor from below up to some 64 vectors.

## 9. An option against the veto

As limit 1 of section 7 states, a single party can deal points of a vector other than the one behind its image. In that case sessions sign only if that party or a coordinator corrects the sum. The *tied form* shares both parts of the key on the polynomial. Each party opens the image of its share, and a random projection of the key is opened under a short mask. This form is specified for the classes of Table 2 on ML-DSA-87 and for $`f`$ modulo $`q`$. It runs in six rounds, one beyond the five rounds, and signing does not change. It sends roughly 41 kB extra at 13 of 19 and 54 kB extra at 17 of 25. The class digest additionally records a deviation $`\sigma_\chi`$ and a bar $`b_{\rm z}`$. These equal 1,050 and 5,800 at 13 of 19, and 900 and 5,700 at 17 of 25.

```text
Round 1   coin2 = Draw(0, 1; 64);   cm2_i = Hk(later; did, i, coin2);   cm_i = Hk(coin; did, i, coin, cm2_i)
Round 2   send cm2_i beside the coin, and (G3) tests both against cm_l
Round 3   chi_i = the first polynomial of Sample at the variance sigma_chi^2 in both parts, on Hk(screen; salt, {i}, Draw(7, 0; 64));   (G5) this draw does not fail
          step 7 deals f_i with f_i(0) = (a_i, chi_i), in l + k + 1 polynomials;   step 8 falls;   step 9 sends pack(e_ij) and agree only
Round 4   (G6) on agree and e_ji;   (F_i, X_i) = the sum over all l of f_l(x_i);   op_i = pack(the image of F_i) || Draw(3, 0; 32);   send com_i and coin2
Round 5   (G6') the own com stands at index i, and each coin2_l opens cm2_l, the own place too
          P = 256 rows of 256 (l + k) entries from Hk(project; sid, coin2_0 .. coin2_(N-1)), row by row, each the first of two bits
          less the second, low bits first;   send op_i and z_i = P F_i + X_i modulo q
Round 6   (G7) each op_l opens com_l, all values lie below q, the own z stands at index i as it was sent, the N points (x_l; image, z_l) lie on polynomials of degree
          T - 1 or less, and the value of z at 0, centred, has a squared norm of at most 256 b_z^2
          t = the image at 0;   lst also hashes z_0 .. z_(N-1) and P u, for values u below q from Hk(probe; salt);   the share is the first part of F_i;   steps 12 and 13
```

The labels later, project, probe and screen are new. **A string of this run loads only under the whole of (G8), with its certificate, and never in the dealer's short form.** The second digest under guard covers $`(\mathbf{F}_i, \mathbf{X}_i)`$. The run keeps the $`\mathbf{z}_i`$ that it sent. Round 6 expands $`\mathbf{P}`$ and forms $`\mathbf{z}_i`$ again, and (G7) asks that the sent value, the new value and the value at index $`i`$ are equal. The program that forms $`\mathbf{z}_i`$ also forms the public value $`\mathbf{P}\mathbf{u}`$. We call $`\pmb{\chi}_i`$ a *screen*, and it lies on the integers. Put $`\mathbf{z}^\ast = \mathbf{P}\mathbf{s}^\ast + \sum_{l \in H^\ast}\pmb{\chi}_l`$, $`V' = m\sigma_\chi^2 - 4`$ and $`\pmb{\Delta} = \mathrm{diag}(\rho^2)`$.

**Table C.** The inputs that change in the tied form. All others are those of Tables A and B, and a refusal ends the run.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description | version; use | picked; trusted | the byte of the tied form, on a class for ML-DSA-87; it is approved for runs only |
| | $`\sigma_\chi`$, $`b_{\rm z}`$ | formed | the code; cd holds them in this version only |
| rounds 1, 2 | none | formed | the second coin, cm2, and cm on coin and cm2; round 2 sends cm2 |
| round 3 | coins, all cm2 | tested | for each $`l`$, the own place too, coin and cm2 open cm; the run keeps these cm2 |
| | none | formed | the screen; points and covers of $`256(\ell + k + 1)`$ values; no mask and no com |
| round 4 | $`\mathbf{e}_{ji}`$, agree | tested | as in Table A, on all $`256(\ell + k + 1)`$ values; all tests pass before com and the second coin leave |
| round 5 | all com | tested; free | the own com stands at index $`i`$; the others are free until (G7) |
| | all second coins | tested | each opens the cm2 that round 3 kept, the own place too |
| | none | formed | $`\mathbf{P}`$, $`\mathbf{z}_i`$ |
| round 6 | all op | tested | each opens its com, the own place too; values below $`q`$; the degree of the images |
| | all $`\mathbf{z}_l`$ | tested | 256 values below $`q`$ each; the own $`\mathbf{z}`$, as sent and as formed again; the degree on all $`N`$ points; the size at 0; they have no commitment, and at corrupt places all lists that pass are borne |
| | none | formed | $`\mathbf{t}`$, $`\mathbf{P}\mathbf{u}`$, lst, record; the body holds the first part of $`\mathbf{F}_i`$, and the rest of it, $`\mathbf{X}_i`$ and the screen are erased with the run |
| coordinator | all messages | free | it also forms $`\mathbf{P}\mathbf{u}`$ and lst |

**Lemma 8 (the theorem stands).** Theorem 5 (a) holds for the tied form, with $`2^{-128}`$ added for each number $`r \le R`$ and $`256(m + 1)\iota \lt 2^{-100}`$ added to $`\Lambda_{\rm emb}`$.<sup>proof, as a change of those of Lemmas 3 and 4; figures [computed](../code/calc/variants/group_keys_veto.py)</sup>

*Proof. The rounds.* Now $`\tau_0`$ is the moment at which the first run accepts a list in round 5. Add later to (B1), and cm2 to the digests of (B2), at the moment of (G3). A run accepts $`3(T - 1)`$ digests at corrupt places, 36 or 48, and makes over $`2N - 1`$ calls in round 1, 37 or 49, so the count stands. Add to (B6) (e) a query under later or project, by another than the drawing run, that holds an unsent second coin, and to (f) the key of a screen. These strings have 64 bytes. When the first run passes (G3), read the corrupt second coins from the log, and abort if one has no preimage, which is free since this run cannot pass (G6′). So one known input under project can pass round 5. It holds all honest second coins, so nobody queries it before the last of them is sent. Hence the game may draw $`\mathbf{P}`$ at the numbering and plant it now.

A run sends com after it has accepted its points, so by step 3 all points of honest runs are fixed at $`\tau_0`$. Step 6 of Lemma 4 makes the values of each honest $`f_l`$ on $`U^\ast`$ uniform in all polynomials. So an honest run opens $`L(x_l)\mathbf{t}^\ast`$ and $`L(x_l)\mathbf{z}^\ast`$ plus known values, as in Lemma G′ (d).

No message before $`\tau_0`$ reads a screen or $`\mathbf{s}^\ast`$, so Lemma 2 (a) serves the write of Lemma F as before. Hand out $`\mathbf{z}^\ast`$ with $`\mathbf{t}^\ast`$, after this write. No later step reads Lemma 2 (a) but the embedding. In Lemma 4 (d) the sentence on uniform openings falls. The game still reads the points of corrupt parties from the replies of round 4, now all before $`\tau_0`$, and (g) reads the share of round 4. The test of degree on images is that of the five rounds, and gives $`\mathbf{t} = \mathbf{t}^\ast + \mathbf{t}'`$ with $`\mathbf{t}'`$ known at $`\tau_0`$.

The tests on $`\mathbf{z}`$ read $`\mathbf{z}^\ast`$ and sent values, so each game computes them. These values have no commitment, so runs can pass (G7) on unlike values $`\mathbf{z}`$, and so on unlike lst, and the coalition picks kid after $`\tau_0`$. Abort when two runs sign unlike kids, which is free by Lemma 1 (iv) of the base, since a run signs once. So (a) stands. A pair key of two honest parties is read at one input that holds a hidden root, whatever kid is. The game knows the others, which read the hidden draws only through $`\mathbf{t}`$ and $`\mathbf{z}^\ast`$.

*The norm of $`\mathbf{P}`$.* An entry $`\pi`$ has $`\mathbb{E}e^{\lambda\pi} = \cosh^2(\lambda/2) \le e^{\lambda^2/4}`$. So for a unit vector $`\mathbf{u}`$ each column $`\pmb{\pi}`$ gives $`\mathbb{E}e^{\theta\langle\pmb{\pi}, \mathbf{u}\rangle^2} \le (1 - \theta)^{-1/2}`$. Chernoff's bound on an $`\epsilon`$-net of $`(1 + 2/\epsilon)^{256}`$ points, at the loss $`1/(1 - 2\epsilon)`$, puts the largest eigenvalue of $`\mathbf{P}\pmb{\Delta}\mathbf{P}^\top`$ under 3,960 but for $`2^{-128}`$. Abort at the numbering if it is larger. On each class $`3{,}960/V'`$ and the budget of Table 3 sum to under 1.

*The embedding.* Read Lemma 3 and the end of Theorem 5 with $`(\mathbf{y}, \mathbf{z}^\ast)`$ for $`\mathbf{y}`$, where $`\mathbf{z}^\ast`$ is handed out at $`\tau_0`$. By $`m - 1`$ steps as in Lemma 2 (a), the sum of the screens lies within $`e^{\pm(m-1)\iota}`$ of one discrete Gaussian of variance $`V' + 4`$ in each value. Put $`\mathbf{C}^{-1} = \mathrm{diag}(\sigma'^{-2}) + \mathbf{P}^\top\mathbf{P}/V'`$, so that $`\mathbf{C} \succeq \pmb{\Delta}`$. The reduction of Lemma 3 first draws real normals $`\pmb{\xi}^\circ`$ of variance $`\sigma'^2`$ and $`\tilde{\pmb{\chi}}`$ of variance $`V'`$, keeps $`\pmb{\zeta} = \mathbf{P}\pmb{\xi}^\circ + \tilde{\pmb{\chi}}`$ and forgets both. It adds $`\mathbf{C}\mathbf{P}^\top\pmb{\zeta}/V'`$ and a normal vector of covariance $`\mathbf{C} - \pmb{\Delta}`$ to the samples, in place of the normals that Lemma 3 adds. The error $`\pmb{\xi}`$ then has the distribution of $`\pmb{\xi}^\circ`$ given $`\pmb{\zeta}`$. So $`\pmb{\xi}`$ has independent entries of variance $`\sigma'^2`$, and $`\pmb{\zeta} - \mathbf{P}\pmb{\xi}`$ is normal of variance $`V'`$ and independent of it. All else runs as in Lemma 3. For $`\mathbf{z}^\ast`$ it rounds $`\pmb{\zeta} + \mathbf{P}(\hat{\mathbf{s}} - \pmb{\phi})`$ to integers by a discrete Gaussian of variance 4. Since $`\hat{\mathbf{s}} - \pmb{\phi} = \mathbf{s} - \pmb{\xi}`$ and $`\mathbf{P}\mathbf{s}`$ is integral, this is $`\mathbf{P}\mathbf{s}`$ plus $`\pmb{\zeta} - \mathbf{P}\pmb{\xi}`$ rounded, within $`e^{\pm\iota}`$ of the true masses. Both sides of the premise show the same fractions, and a solver draws $`\mathbf{z}^\ast`$ with $`\mathbf{y}`$. The $`m`$ screens add under $`2^{-80}`$ to the price of exact draws, inside $`2^{-71.5}`$. $`\square`$

**Proposition 9 (a short key beside few cheaters).** Let at most $`N - T`$ parties be corrupt. Up to $`\varepsilon'_{\rm gen}`$ with $`N`$ for $`m`$, and $`2^{-39}`$ for each numbered name, a certified record has these properties. The values $`\mathbf{F}_l`$ of all honest parties lie on one polynomial $`F`$ of degree $`T - 1`$ or less, $`\mathbf{t}`$ is the image of $`\mathbf{s} = F(0)`$, and $`\lVert\mathbf{s}\rVert \lt 15{,}000`$. With no cheater the size test fails with chance under $`2^{-19}`$.<sup>proof; figures [computed](../code/calc/variants/group_keys_veto.py)</sup>

*Proof.* Read Lemma 8's first paragraph with all honest parties for $`H^\ast`$. All signed one kid, so they hold one list, and it has the true image and the true $`\mathbf{z}_l`$ at each honest place. All $`(\mathbf{F}_l, \mathbf{X}_l)`$ are fixed before $`\mathbf{P}`$ shows, and $`\mathbf{P}`$ is independent of them. Let $`F`$ and $`X`$ pass through the first $`T`$ honest points.

*One row.* Fix $`\mathbf{v} \ne 0`$ modulo $`q`$ with largest centred entry $`M`$, any $`x`$, and all entries of a row $`\pmb{\pi}`$ but the one at this place. The value $`\langle\pmb{\pi}, \mathbf{v}\rangle + x`$ is $`a`$ with chance $`1/2`$, and else $`a \pm M`$. Since $`2M \lt q`$, not both $`a`$ and $`a \pm M`$ lie within $`M/2`$ of zero. So the value has size $`M/2`$ or more with chance at least $`1/2`$, in each row independently. If an honest $`\mathbf{F}_l`$ misses $`F`$ by $`\mathbf{v}`$, the test of degree asks $`\mathbf{P}\mathbf{v}`$ to cancel a fixed vector, at $`2^{-256}`$. So all lie on $`F`$, and $`T`$ honest points give $`\mathbf{t} = \bar{\mathbf{A}}F(0)`$ and $`\mathbf{z}_0 = \mathbf{P}\mathbf{s} + X(0)`$.

*Size.* If an entry of $`\mathbf{s}`$ passes $`M_0 = 21{,}800`$, at least 73 rows have size $`M_0/2`$ but for $`2^{-40}`$, and the test fails. Else let $`\lVert\mathbf{s}\rVert \ge b`$. The value $`X(0)`$ is the sum of $`T`$ honest screens, of variance $`V_T = T\sigma_\chi^2`$, and a vector, with the other screens in it, that is independent of these, as is $`\mathbf{s}`$, since corrupt parties see uniform points only, as $`N - T \le T - 1`$. For $`w \gt 0`$ bound $`e^{-z^2/2w}`$ by its sum over all shifts by $`q`$, and apply Poisson summation. The term $`n`$ carries $`e^{-2\pi^2(w + V_T)n^2/q^2}`$, up to terms under $`2^{-1000}`$, times $`\prod_j\cos^2(\pi ns_j/q)`$. This product is at most 1, and at most $`e^{-\pi^2n^2b^2/q^2}`$ for $`\lvert n\rvert \le q/2M_0`$. Hence each row has

```math
\mathbb{E}\,e^{-z^2/2w} \le p = \sqrt{\frac{w}{w + V_T + b^2/2}} + \frac{\sqrt{2\pi w}}{q} + \sqrt{\frac{w}{w + V_T}}\;\mathrm{erfc}\Big(\pi\sqrt{2(w + V_T)}\Big(\frac{1}{2M_0} - \frac{1}{q}\Big)\Big),
```

and the test passes with chance at most $`(e^{b_{\rm z}^2/2w}p)^{256}`$. The best $`w`$ puts this under $`2^{-40}`$ at $`b = 15{,}000`$. These are exact draws, and Hölder's inequality, as in Lemma 11, moves the exponent by under 0.01. For an honest run each value of $`\mathbf{z}_0`$ is subgaussian with the variance $`N\sigma_\chi^2 + \lVert\mathbf{s}\rVert^2/2`$, the squared norm of an honest key passes 1.5 times its mean with chance under $`2^{-100}`$, and below this Chernoff's bound gives $`2^{-20}`$. $`\square`$

*Consequence.* Under the premise of Proposition 9 and up to its error terms, each listed set of honest parties holds shares of a preimage of $`\mathbf{t}`$ with norm below 15,000. An honest key, for comparison, has norm 800 at 13 of 19 and 920 at 17 of 25. Beside $`N - T`$ cheaters there is at most one such set, and a short list may not contain it. On a model of the format, a key at this bound still signs. On rows 12 to 14, one run lowers the pass by under two percentage points. The drop is up to about 8.4 points if the cheaters restart as often as the cap on runs allows and keep the longest $`\mathbf{t}_0`$.<sup>[computed](../code/calc/variants/group_keys_veto_pass.py)</sup> For rows 1 to 3 and 5 to 11, the cost model estimates under one point for one run, with the excess kept off the centred polynomial.<sup>[computed](../code/calc/variants/group_keys_veto.py)</sup> On a toy at 17 of 25, tests that use only images let three things through: a part whose image is zero, a long part and points off the polynomial. The tests that include the projection catch all three.<sup>[measured](../code/calc/variants/group_keys_veto.py)</sup>

*Rules.* Round 1 binds the second coin. If it did not, a cheater would show two parties different values cm2, and they would apply different matrices. Alternatively, the coordinator would name all second coins in round 3, and a dealer would fit a long part to the kernel of $`\mathbf{P}`$. Without the binding, a cloned run of one party would also meet a fresh $`\mathbf{P}`$ on the same shares. Every replay would then expose 256 exact equations in $`\mathbf{s}^\ast`$, and alongside $`T - 1`$ cheaters, seven replays with $`\mathbf{t}`$ would reveal the key. The second coin is opened only once the points have been accepted, since an earlier opening lets a dealer fit a long part to the kernel of $`\mathbf{P}`$. The values $`\mathbf{z}_l`$ go into lst, and each party tests that its own stands at its place as it was sent. Without that, the coordinator would show each party a short polynomial through its point. The runs of all parties in one key generation apply the same matrix. If two of them applied different matrices, their openings would differ by 256 exact equations in $`\mathbf{s}^\ast`$, and $`T - 1`$ cheaters would fit their values $`\mathbf{z}`$ around them. Through the value $`\mathbf{P}\mathbf{u}`$ in lst, builds that use different matrices end up with different kids. That value does not catch a build that omits the screen or flips its sign, and such a build would reveal $`\mathbf{P}\mathbf{s}^\ast`$. This step therefore has to be covered by test vectors. A screen's width is taken from the code.

*Limits.* When one party's run is cloned, the veto returns with just one cheater that sends that party a point. The replay meets the known $`\mathbf{P}`$, and the cheater adds a vector in the kernel of $`\mathbf{P}`$ whose image is zero. At 17 of 25 every message repeats and the kid is certified. The sets containing the copied party rebuild a first part of norm $`1.0 \cdot 10^8`$ rather than 665, so only these sets are barred.<sup>[measured](../code/calc/security/attacks-glaze-group-keys-runs.py)</sup> By the first rule, a matrix that read the commitments would reveal the key instead. As with the five rounds, more than $`N - T`$ cheaters retain their veto. Any party is still able to abort a run, and no one is named. A tied key uses $`f`$ modulo $`q`$, so it cannot take short masks modulo a smaller prime. For ML-DSA-65, the wide first part calls for screens wider by a factor of five to six, and the bound increases along with them.<sup>[computed](../code/calc/variants/group_keys_veto.py)</sup>

*Credit.* The test is the random submersion from [Pelican](../references.md#pelican) (sections 4.2, 5.1 and 6). The embedding of $`\mathbf{z}^\ast`$ follows Pelican's reduction for MatrixHint-MLWE (Theorems 1 and 2), but no such problem is assumed here. The one-row claim is Lemma 2.7 of [Lyubashevsky, Nguyen and Plançon](../references.md#lnp22). Their Lemma 2.9 follows [Gentry, Halevi and Lyubashevsky](../references.md#ghl22) (Corollary 3.3). It bounds the norm under an arbitrary shift, for norms up to $`q/41`$ over the length, which is 53 in our case. In our setting, a single projection covers the sum of all parts, and a coin toss produces the matrix. Secrecy holds with up to $`T - 1`$ of $`N`$ corrupt, and the size bound relies on the honest screens.

## 10. Credit

- The case $`h = 1`$ coincides with the adversary bound of the threshold function. [Belovs, 2014](https://arxiv.org/abs/1402.3858) (Proposition 3.32, equation 3.22 and Lemma 3.33) exhibits the dual solution with entries $`1/\lvert x \cap S\rvert`$. It uses a power series to show that this solution is positive semidefinite. [Reichardt, 2009](../references.md#reichardt09) (Proposition A.4, Claim A.5) constructs a span program of this witness size recursively over ordered lists. It places at most $`1/(j - l + 1)`$ on inputs of weight $`j`$ at or above the threshold $`l`$.

  Belovs's thesis gives a second construction of such a solution, over subsets. It uses an adaptive learning graph for thresholds (section 5.1, at $`d = 1`$ and $`k = m - 1`$). In this graph, an arc from a set of $`z - 1`$ places to one further place carries the flow $`1/(z\binom{m}{z})`$. Every arc contributes a rank-one term to the dual solution (section 4.3.2). The thesis credits the proof of this to Lee. Section 5.1 says that the proof adapts to adaptive graphs and leaves out the details of this step. For $`h = 1`$ these arcs are our copies and the flow is our plain weight, and its optimal arc weights yield $`\Phi_1 = m`$. Section 5.1 targets the order (Proposition 5.1), where at most $`N`$ arcs out of a set are enough. Our count shows that $`T`$ arcs give the exact value, namely that of Proposition 3.32.

  The plain weights also coincide with the probabilities of a random order in [Shapley, 1952](https://www.rand.org/pubs/papers/P295.html) (equation 12, section 6).
- Theorem 1 (i) is certified by an adversary bound with masks on sets of inputs. This is similar to the bound for parallel queries in [Jeffery, Magniez and de Wolf, 2017](https://arxiv.org/abs/1309.6116) (section 3.1, where $`\lVert\Gamma \circ \Delta_J\rVert = \sqrt{\lvert J\rvert}`$ for OR). Their mask demands that some input in $`J`$ differ, whereas ours demands that every party in $`H`$ be honest. Permutation-invariant weights of either sign come from [Høyer, Lee and Špalek, 2007](https://arxiv.org/abs/quant-ph/0611054) (Definition 2, Theorem 9). We average as in [the shortest linear sharing](rime-variants.md#91-the-shortest-linear-sharing), within the Hilbert space programs of [Dibert and Csirmaz, 2014](../references.md#dc12) (section 7).
- Independent values handed to subsets of parties, who then combine them locally, make up the model of [Gilboa and Ishai, 1999](../references.md#gi99). We use the statement in [Benhamouda et al., 2021](../references.md#gprss) (section 3.2), where the number of subsets counts as one of the model's two costs. Outputs in that model are exact, and security amounts to a rank test on the values the coalition lacks (Lemma 3.1). We permit a public difference per set, as does [Cachin, 1995](../references.md#cachin95) (section 3). There, a board keeps one offset for each minimal qualified set behind a one-way function. Our offsets are short and noisy, and they are never transmitted.
- Shamir shares that respond under pairwise masks come from [Threshold Raccoon](../references.md#raccoon-t). Versions 1 to 3 of [Kao's preprint](https://arxiv.org/abs/2601.20917v1) do the same for ML-DSA's verifier, sending responses under such masks (section 1.3). As in [Hint-MLWE](../references.md#klss23), the precisions of noisy samples add up. [Hermine](../references.md#hermine) and [LaTSEC](../references.md#latsec) check every response separately, and LaTSEC builds on the sharing [SEC](../references.md#sec26). Hence both need short shares that reconstruct the key with short weights.
- [Jeffery, 2022](https://theoryofcomputing.org/articles/v018a011/) gives a non-trivial lower bound on the size of approximate monotone span programs for an explicit function (section 1), which is not a threshold function. Reichardt notes, after Proposition A.4, that the recursive program has exponential size and is not the smallest of its witness size. For thresholds, no bound relating size to witness size is known to us.
- The rounds are [those of Glaze's key generation](glaze-keygen.md#7-credit). Deriving points from pair keys, so that a dealer sends only the others, is a known optimisation, reviewed in [ATLAS](../references.md#atlas) (section 2.4). The root of a group of two or more is the common key of [Fiat and Naor](../references.md#fn93) (section 2.1), restricted to the seeds of sets of $`h`$ and with a hash in place of the sum. Rounding a real normal by a narrow discrete Gaussian, as Lemma 3 does, is due to [Peikert](../references.md#peikert10) (Theorem 3.1).

Independent keys for groups of one size have exact bounds in secure aggregation, on lengths over finite fields. [Zhao and Sun, 2024](https://arxiv.org/abs/2205.08458) (Theorem 2) determine the minimum key length in the presence of colluders. Among $`K`$ users of whom $`U`$ remain, with no colluders, [Wan, Yao, Sun, Ji and Caire, 2024](https://arxiv.org/abs/2204.11364) (Theorems 1 and 2) show that groups of more than $`K - U`$ lose no rate relative to dealt keys and that smaller groups do. They also assign keys to runs of neighbours on a circle (section IV-A), the arrangement our windows use. [Wan, Sun, Ji, Mi and Caire, 2024](https://arxiv.org/abs/2310.09889) (Theorem 4) characterise the exact region.
