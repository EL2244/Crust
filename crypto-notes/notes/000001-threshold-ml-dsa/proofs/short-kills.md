# Short arguments against cheap signers

Seven short results follow, each about one way to make threshold signing cheaper and what that way costs. They start from [the bound on grids](lower-bounds/plain-nonce.md#6-a-joint-grid-with-local-fine-pieces).

A threshold signer can save work in several ways:

- reveal the side of a placed edge on which each coefficient lies;
- publish the carry of a sum of nonce pieces;
- test each coefficient alone against soft edges;
- add a joint multiple of the key to the nonce;
- trust one party with a polynomial of the key;
- let each party draw its own term of the coin;
- leave a score unchecked.

An *attempt* here is one nonce used with one challenge, and a *piece* is the term that one party adds to the nonce.

The results are of two kinds.

- **Bounds on proofs.** Sections 1, 2 and 4 put limits on proofs without breaking any scheme. If a simulation has to present a coalition with the same view under all keys, then with these savings an attempt passes at best about as often as under the standard's box and in many cases far less often (sections 1 and 2), or at most as often as the bound for local tests allows (section 4).
- **Attacks.** When the standard's tests are the sole check, a public carry leaks $`\mathbf{s}_1`$. If pieces fill the other directions, the key is revealed (last paragraph of section 2). If one party owns a polynomial of the key, the lattice problem left over is smaller (section 3). Section 5 computes how much one unchecked lie leaks and the loss it causes a pointwise proof. Results marked measured are also attacks.

The file also gives the ways round:

- In [Nunatak](../ideas/test-opened/nunatak.md) the carry is kept secret.
- A coin read from a sum modulo a prime is hidden from $`T - 1`$ parties, at the cost of calls or stores.
- A pointwise proof needs a check on each released attempt.

[A script](../code/calc/obstacles/short_kills.py) computes the numbers. Each section defines its letters afresh.

**Model for sections 1 and 2.** $`T`$ parties sign. The nonce $`\mathbf{y}`$ has $`n`$ coefficients and the response, taken over the integers, is $`\mathbf{z} = \mathbf{y} + c\mathbf{s}`$. Any vector with coefficients in $`[-4, 4]`$ may be the key, so each coefficient of $`c\mathbf{s}`$ can be any integer in $`[-\beta, \beta]`$, where $`\beta = 196`$. The protocol is arbitrary and decides on honest inputs whether an attempt passes, and $`p`$ is the pass rate. A *view* $`V`$ is a part of what a coalition holds besides $`\mathbf{z}`$. It holds neither $`\mathbf{t}`$ nor $`\mathbf{w}`$, which [fix the key](lower-bounds/short-shares.md#8-local-pieces-under-any-test), and no check on $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$ is part of the pass. The simulation is *exact for* $`V`$ when, given any $`c`$, the measure of $`(V, \mathbf{z})`$ on a pass does not vary with the key. In Shamir's sharing, $`T - 1`$ shares are independent of the key. An exact proof whose simulator reads neither the key nor $`\mathbf{t}`$ thus has this property for everything a coalition holds apart from $`\mathbf{t}`$ and $`\mathbf{w}`$, and so for each part of it. Section 1 takes the nonce, the pieces and the thresholds to be independent of the key and of $`c`$, a fresh output of a random oracle.

## 1. Edges

**Lemma 1 (a placed edge).** Let the coefficients of $`\mathbf{y}`$ be independent and uniform on $`[0, W)`$, with $`W \ge 2\beta`$. Let $`V`$ hold thresholds $`\vartheta_i \in [0, W)`$ that are independent of $`\mathbf{y}`$, and the side of each $`y_i`$, that is whether $`y_i \ge \vartheta_i`$. If the simulation is exact for $`V`$, then<sup>proof</sup>

```math
p \le \mathbb{E}\prod_i\frac{(\vartheta_i - 2\beta)_+ + (W - \vartheta_i - 2\beta)_+}{W} .
```

If thresholds are independent and uniform, the bound is $`(1 - 2\beta/W)^{2n}`$, the pass rate of the box squared. Numerically, $`W = 2^{20}`$ and $`n = 1280`$ give 0.384 for this bound and 0.620 for the box. Thresholds picked by a cheater form one distribution of thresholds. Placing the thresholds in the middle of the range gives $`(1 - 4\beta/W)^n`$.

*Proof.* Let $`(V, \mathbf{z})`$ have positive measure on a pass. It has it under every key, so $`z_i - x`$ lies on the side that $`V`$ names for each $`\lvert x\rvert \le \beta`$. Under the true key $`y_i`$ is then one of $`\ell - 2\beta`$ values on a side of $`\ell`$ values. Given the thresholds the $`y_i`$ are independent. The numerators sum to $`(W - 2\beta)^2`$ over the $`W`$ values of $`\vartheta_i`$. $`\square`$

**Proposition 2 (a public carry).** Let $`T \ge 2`$, let the pieces $`\mathbf{y}^{(j)}`$ be independent and uniform on $`[0, W)^n`$, and let $`\mathbf{y} = \sum_j\mathbf{y}^{(j)} - W\mathbf{k}`$ lie in $`[0, W)^n`$ for a public carry $`\mathbf{k}`$. Put $`V_h = (\mathbf{k}, (\mathbf{y}^{(j)})_{j \ne h})`$.<sup>proof</sup>

- (a) *One key.* If the simulation is exact for $`V_1`$ and $`V_2`$, then $`p = 0`$.
- (b) *Short parts.* Let $`\mathbf{s} = \sum_j\mathbf{u}^{(j)}`$ for independent parts of [size](lower-bounds/reject.md#3-the-standards-box-split) $`\eta_j`$. Put $`\beta_j = 49\eta_j`$, $`\delta_j = 2\beta_j/W`$ and $`\delta = \sum_j\delta_j \lt 1`$. For each $`h`$ and $`c`$, given all parts, let the measure of $`(V_h, \mathbf{z})`$ on a pass not depend on $`\mathbf{u}^{(h)}`$. Then $`p \le \big((1 - \delta)\prod_j(1 - \delta_j) + \delta_1\delta_2\delta\big)^n`$.

*Proof.* Fix $`c`$, and let $`a`$ be the chance of a pass given key, pieces and carry, read as 0 if a piece leaves $`[0, W)^n`$ or $`\mathbf{k}`$ is not the carry. Given $`V_h`$ and the key, $`\mathbf{z}`$ fixes $`\mathbf{y}^{(h)}`$, and all values of a piece have one mass.

(a) So $`a`$ stays when $`\mathbf{s}`$ moves to $`\mathbf{s}'`$ and $`\mathbf{y}^{(h)}`$ moves by $`c\mathbf{s} - c\mathbf{s}'`$. Move there with $`h = 1`$ and back with $`h = 2`$. This adds $`\mathbf{d} = c(\mathbf{s} - \mathbf{s}') \ne \mathbf{0}`$ to $`\mathbf{y}^{(1)}`$ and keeps key, carry and $`a`$. After enough such steps $`\mathbf{y}^{(1)}`$ has left its range, so $`a = 0`$.

(b) Put $`\mathbf{z}^{(j)} = \mathbf{y}^{(j)} + c\mathbf{u}^{(j)}`$. Now $`a`$ stays when $`\mathbf{u}^{(h)}`$ moves and $`\mathbf{z}^{(h)}`$ is kept. Take each $`h`$ in turn: $`a`$ reads only $`\mathbf{k}`$ and the $`\mathbf{z}^{(j)}`$. If it is positive, all pieces and $`\mathbf{y}`$ are in range for all parts. In one coefficient this puts $`z^{(j)}`$ in $`I_j = [\beta_j, W - \beta_j)`$, and $`\sum_jz^{(j)}`$ modulo $`W`$ in a window $`J`$ of $`W(1 - \delta)`$ values. Each value in $`I_j`$ has mass $`1/W`$. Fix $`z^{(j)} \in I_j`$ for $`j \ge 2`$. The residues of $`z^{(1)}`$ that meet both demands number $`W(1 - \delta_1 - \delta) + o`$, where $`o`$ counts those that miss both. A residue outside $`I_1`$ and one outside $`J`$ meet at one residue of $`z^{(2)}`$, so the mean of $`o`$ over $`I_2`$ is at most $`W\delta_1\delta/(1 - \delta_2)`$. Multiply by $`P_2/W`$, where $`P_i = \prod_{j \ge i}(1 - \delta_j)`$. This gives $`(1 - \delta - \delta_1)P_2 + \delta\delta_1P_3 = (1 - \delta)P_1 + \delta\delta_1\delta_2P_3`$. Coefficients are independent. $`\square`$

If only the joint verdict of the tests on the $`I_j`$ and on $`J`$ is revealed, the premise of (b) holds for those tests. No one of them may have its verdict revealed apart from the rest, and the points below say why.

- Conditioned on the carry and the other pieces, a piece typically meets only one edge of $`I_j`$, so how likely a refusal on $`I_j`$ is depends on $`c\mathbf{u}^{(j)}`$.
- In the case $`T = 2`$, the carry is 1 if and only if $`z^{(1)} - (c\mathbf{u}^{(1)})_i + y^{(2)} \ge W`$, and a sum opened outside $`J`$ can then leak a comparison on $`c\mathbf{u}^{(1)}`$.

The count of attempts rises quickly with the size of the group. Fix $`W = 2^{20}`$ and $`n = 1280`$, and count the test on $`\mathbf{z}`$ and no other. On parts of size 4 the bound then asks for about 6.8, 120, 5,500 and $`1.2 \cdot 10^7`$ attempts at $`T`$ = 2, 5, 9 and 17. For parts of size 1 the figures are 1.6, 3.3, 8.6 and 58.<sup>[computed](../code/calc/obstacles/short_kills.py)</sup> A public carry also leaks. When no tests besides the standard's are applied, 16 cheaters out of 17 obtain $`\mathbf{s}_1`$ from the carries of about 490,000 signatures.<sup>[measured](../code/calc/security/attacks-short-kills-carry.py)</sup>

Both problems disappear when the carry is kept secret: $`\mathbf{y}`$ is then uniform given all pieces but one, and one window is enough. [Nunatak](../ideas/test-opened/nunatak.md) builds its adder in this way.

**Proposition 3 (soft edges).** Let a coefficient of the nonce have any mass function $`f`$ on the integers. Let it be tested alone and exactly, so that the mass $`g(z)`$ that passes at the response $`z`$ is the same for all shifts $`\lvert x\rvert \le \beta`$. (a) With $`L_t = \lbrace f \gt t\rbrace`$, the coefficient fails with chance at least $`\int_0^\infty\min(\lvert L_t\rvert, 2\beta)\,dt`$. If $`f`$ takes its largest value on $`2\beta`$ points or more, this is $`2\beta\max f`$, which is $`\beta`$ times the total variation of a shape that rises and then sinks. (b) If $`g`$ vanishes outside a window of $`m`$ integers, the coefficient passes with chance at most $`m/(m + 2\beta)`$.<sup>proof</sup>

*Proof.* We have $`g(z) \le f(z - x)`$ for each shift. So $`G_t = \lbrace g \gt t\rbrace`$ has $`G_t + [-\beta, \beta] \subseteq L_t`$, and $`\lvert L_t\rvert \ge \lvert G_t\rvert + 2\beta`$ if $`G_t`$ is not empty, since finite sets of integers have $`\lvert X + Y\rvert \ge \lvert X\rvert + \lvert Y\rvert - 1`$. Integrate, with $`\int\lvert L_t\rvert\,dt = 1`$ and $`\int\lvert G_t\rvert\,dt = \sum_zg(z)`$. For (b) use $`2\beta \ge 2\beta\lvert G_t\rvert/m`$. $`\square`$

Soft edges, then, gain next to nothing. For the verifier's window, $`m = 2(\gamma_1 - \beta) - 1`$. Under tests of this kind, 1,280 independent coefficients of any shape pass with probability at most 0.6197, and the figure for the standard's box is 0.6189.<sup>[computed](../code/calc/obstacles/short_kills.py)</sup> The bound speaks only to verdicts revealed coefficient by coefficient. A test that reads several coefficients together is not within its reach.

## 2. A joint term along the key

Another way to hide the key in the response is to add a joint multiple $`x\mathbf{s}`$ of it to the nonce. Suppose each pair of pieces, together with the response, has nearly the same distribution under every key. Then the added term gains nothing: a pass requires the challenge to cancel it, up to an error that grows with the distance left.

**Proposition 4 (one key).** Let $`T \ge 3`$, let the key have $`L \ge 2`$ polynomials of $`R = \mathbb{Z}[X]/(X^{256} + 1)`$, so $`n = 256L`$, and let $`\mathbf{y} = \sum_j\mathbf{y}^{(j)} + x\mathbf{s}`$ with $`x \in R`$ independent of $`c`$ given the key. Pieces and $`x`$ may have any joint distribution. On a pass let pieces and $`\mathbf{z}`$ have size at most $`\gamma`$. For each pair $`j, k`$ let the measure of $`(\mathbf{y}^{(j)}, \mathbf{y}^{(k)}, \mathbf{z})`$ on a pass lie, under every key, within $`\varepsilon`$ in $`L^1`$ of one measure. Then each key $`\mathbf{s} \ne \mathbf{0}`$ has $`p \le \max_c\Pr[c \mid \mathbf{s}] + 2n(T + 1)^2\gamma^2\varepsilon`$.<sup>proof</sup>

*Proof.* Put $`\mathbf{r} = \mathbf{z} - \sum_j\mathbf{y}^{(j)} = (x + c)\mathbf{s}`$. Each $`r_i^2`$ is a signed sum of $`(T + 1)^2`$ products of two among $`z_i`$ and the $`y_i^{(j)}`$, and each product is read from the view of one pair. So its integral on a pass differs by at most $`2(T + 1)^2\gamma^2\varepsilon`$ under any two keys. Under a key whose polynomial at place $`i`$ is zero, $`r_i = 0`$. Sum over $`i`$. As $`R`$ has no zero divisors, $`x \ne -c`$ gives $`\lVert\mathbf{r}\rVert^2 \ge 1`$, so such passes have at most this measure. The others have $`c = -x`$. $`\square`$

Take $`T = 17`$, $`n = 2816`$, $`\gamma = 2^{20}`$ and $`\varepsilon = 2^{-64}p`$. This makes the second term $`0.11p`$, and $`2^{225.3}`$ uniform challenges lead to $`p \lt 2^{-225}`$.<sup>[computed](../code/calc/obstacles/short_kills.py)</sup> Two corrupt signers are enough for this.

The premise is the one that shares give when they carry no information about the key. [The bound on local pieces](lower-bounds/short-shares.md#8-local-pieces-under-any-test) deals with $`x = 0`$ for independent pieces modulo $`q`$. Short parts are another matter. A key-free proof puts the parts in the coalition's hands. The premise is then not implied, and $`x = 0`$ gets through [local tests](lower-bounds/reject.md#3-the-standards-box-split).

The premise may hold only for $`\mathbf{s}`$ and one other key, $`\mathbf{s}'`$. Denote by $`\Pi`$ the orthogonal projection onto the complement of the real span of $`\mathbf{s}'R`$, and by $`\varsigma`$ the minimum, over the roots of $`X^{256} + 1`$, of the squared sine of the angle between $`\mathbf{s}`$ and $`\mathbf{s}'`$. Then $`\lVert\Pi\mathbf{r}\rVert^2`$ is a signed sum of $`(T + 1)^2`$ products $`\langle\mathbf{u}, \Pi\mathbf{v}\rangle`$ whose two factors come from $`\mathbf{z}`$ and the pieces. Each product has size at most $`n\gamma^2`$ and can be read from the view of one pair. The sum vanishes under $`\mathbf{s}'`$. Under $`\mathbf{s}`$, $`\Pi`$ acts root by root, where $`\mathbf{r}`$ is a multiple of $`\mathbf{s}`$, giving $`\lVert\Pi\mathbf{r}\rVert^2 \ge \varsigma\lVert\mathbf{r}\rVert^2 \ge \varsigma`$ for $`x \ne -c`$. This suffices for the bound of Proposition 4 to hold for $`\mathbf{s}`$, with its second term divided by $`\varsigma`$.<sup>proof</sup>

Pieces that fill the other directions reveal the key. Assume that the pieces are independent of $`(x, c)`$, that the test reads $`x`$ and $`c`$ and nothing else, and that on a pass $`x + c`$ is centred with covariance $`\nu\mathbf{I}`$ for some public $`\nu \gt 0`$.

- $`T - 1`$ corrupt signers learn $`\mathbf{y}^{(h)} + (x + c)\mathbf{s}`$.
- If its covariance is a public $`\Sigma`$, the piece has covariance $`\Sigma - \nu\,\mathbf{s}\mathbf{s}^\ast`$. The products have integer coefficients, so a signer who draws its piece alone can estimate this from many draws and round the estimate.
- With $`\mathbf{s} = (\mathbf{s}_1, \mathbf{s}_2)`$, knowing all $`s_as_b^\ast`$ means knowing $`\mathbf{t}s_b^\ast = [\mathbf{A} \mid \mathbf{I}] (s_as_b^\ast)_a`$.
- Given all of $`\mathbf{t}`$, an entry that is a unit modulo $`q`$ is enough to solve for each $`s_b`$.<sup>proof; [measured](../code/calc/security/attacks-short-kills-nonces.py) for the last step</sup>

## 3. An owner costs a rank

If one party is trusted with whole polynomials of the key, the rank of the MLWE instance guarding the rest of the key drops by one with each such polynomial.

**Proposition 5.** Let $`\mathbf{A}`$ be uniform, and let a coalition know $`r_1`$ polynomials of $`\mathbf{s}_1`$ and $`r_2`$ of $`\mathbf{s}_2`$, at fixed places, with $`r = r_1 + r_2 \le 5`$. A row with no noise is a known polynomial of $`\mathbf{s}_2`$. But for a chance of $`256/(q - 1) \lt 2^{-14.9}`$, it computes from $`(\mathbf{A}, \mathbf{t})`$ an MLWE instance with six rows, $`5 - r`$ columns and a uniform matrix, whose secret and error are the other $`11 - r`$ polynomials of the key. At $`r = 5`$ it reads the key.<sup>proof; [measured](../code/calc/security/attacks-short-kills-trust.py) for rows with no noise</sup>

*Proof.* Subtract the known terms from $`\mathbf{t}`$, and call the result $`\mathbf{b}`$. Let $`I`$ be the known rows, $`J`$ a fixed set of $`r_2`$ unknown columns and $`K`$ the other $`5 - r`$. The ring splits into 256 fields of $`q`$ elements, and a uniform square matrix over such a field is singular with chance at most $`1/(q - 1)`$. Let $`\mathbf{A}_{IJ}`$ be invertible, and put $`\mathbf{M} = \mathbf{A}_{IJ}^{-1}\mathbf{A}_{IK}`$. Then $`\mathbf{A}_{IJ}^{-1}\mathbf{b}_I = \mathbf{M}\mathbf{s}_K + \mathbf{s}_J`$ gives $`r_2`$ rows. Each other row $`l`$ gives $`b_l - \mathbf{A}_{lJ}\mathbf{A}_{IJ}^{-1}\mathbf{b}_I = (\mathbf{A}_{lK} - \mathbf{A}_{lJ}\mathbf{M})\mathbf{s}_K + s_{2,l}`$. Given the columns $`J`$, $`\mathbf{M}`$ is uniform, and given $`\mathbf{M}`$ so are the other rows. $`\square`$

## 4. Coins from local terms

[Glaze](../ideas/test-hidden/glaze.md#the-joint-rejection-test) adds a secret exponential to the sum of the scores. Let each party draw a term of it alone. Take conditions 1, 2, 3 and 7 of [the Gaussian model](lower-bounds/reject-gauss.md#the-model), with its $`x`$, $`V`$, $`U_j`$ and $`\kappa`$, and honest play. Party $`j`$ forms a real $`u_j`$ from the data, its state and private coins, such as its score plus its term.

**Proposition 6.** Let (P6) of [the bound on talk](lower-bounds/reject-talk.md#the-model) hold, and $`Tx \lt 1`$. (a) Let the $`u_j`$ take countably many values, let their sum open as $`\pi`$, and let a public rule on it decide. (b) Or let $`\pi`$ be the verdict alone, a pass being $`\Psi(u_1, \dots, u_T) \ge \Lambda`$ for a $`\Psi`$ that reads the data and does not decrease in any argument. In both cases $`p \le (e^{-\kappa}/(1 - x))^T/(1 - Tx)`$, the bound for local tests, which asks for 66, 1,500 and 60,000 attempts at $`T`$ = 9, 13 and 17, at an error of $`2^{-64}`$, the [reference widths](lower-bounds/leak.md#the-counts-for-ml-dsa-65) and hard key parts ([the counts](lower-bounds/reject-talk.md#the-theorem)).<sup>proof</sup>

*Proof.* (a) Let each party send $`u_j`$ in the clear. Given the data and the states and coins of all but $`j`$, this transcript and the sum fix each other, so the error stays. The protocol is plain, and [Theorem 1 there](lower-bounds/reject-talk.md#the-theorem) applies.

(b) Fix the data, and put $`A_j = \min(1, U_j/(1 - x))`$. Fix also the states and coins $`\omega`$ of all but $`j`$. The pass is then an upper set of $`u_j`$, of chance $`\bar{m}_j(\omega)`$, at an error $`e_j(\omega)`$. The display of step 1 of [the Gaussian proof](lower-bounds/reject-gauss.md#the-proof), with no average and $`M = 1`$, and its steps 2, 3 and 5 give $`(\bar{m}_j - A_j)_+ \le (1 + \sqrt{V})^2e_j/x`$. With a fresh uniform number for an atom, take an event $`G_j`$ of chance $`A_j`$ between $`\lbrace u_j \gt \tau_j\rbrace`$ and $`\lbrace u_j \ge \tau_j\rbrace`$, where $`\tau_j`$ reads only the data. An upper set lies in $`G_j`$ or holds it, so a pass outside $`G_j`$ has chance $`(\bar{m}_j - A_j)_+`$ given $`\omega`$. The $`G_j`$ are independent. A pass lies in all of them or outside one, so $`p \le \mathbb{E}\prod_jA_j + Txp`$, since $`(1 + \sqrt{V})^2\varepsilon = x^2`$. Steps 4 and 6 bound the product. $`\square`$

Proposition 6 is silent on protocols in which each party holds two numbers. In one such protocol each party has a score and an exponential of mean $`T`$, and the coin is the least of these exponentials, whose mean is 1. For the other parties, denote by $`a`$ the total and by $`m`$ the least term. The honest score $`\theta`$ then clears the level $`\Lambda`$ with probability $`\min(1, e^{(\theta + a - \Lambda)/T})`$ if $`\theta \ge \Lambda - a - m`$, and never clears it otherwise. The reason is that a pass needs both $`m`$ and the honest exponential to reach $`\Lambda - a - \theta`$. Rejection calls for the weight $`e^\theta`$, which removes the shift altogether. The score and the response being jointly Gaussian, a weight $`e^{\lambda\theta}`$ moves the mean of the response in proportion to $`\lambda`$. Below the level and away from this edge, the weight is $`e^{\theta/T}`$ and leaves a fraction $`1 - 1/T`$ of the shift in the response.<sup>proof</sup> In ML-DSA-87's format at 17 of 17, 16 cheaters who use this edge to pick their attempts have a forgery after 48,000 releases.<sup>[measured](../code/calc/security/attacks-glaze-coin-shortcuts.py)</sup> A coin read from a sum modulo a prime is hidden from $`T - 1`$ parties and not monotone, and with no [calls or stores](lower-bounds/coin-stores.md#2-what-a-coin-hides) it cannot work.

## 5. A lie on a chosen attempt

Take Glaze's attempt with a real nonce, an uncut latent and an ideal exponential $`E`$, and one honest signer with rest $`\mathbf{x}`$ and nonce $`\bar{\mathbf{y}}`$. Put $`\mathbf{z} = \bar{\mathbf{y}} + c\mathbf{x}`$, and let $`\theta`$ be the score $`\hat\theta`$ of [Lemma 2 of Glaze](glaze.md#lemmas). It is $`N(-B^2/2, B^2)`$, it has the covariance $`-c\mathbf{x}`$ with the nonce, and the weight $`e^\theta`$ centres $`\mathbf{z}`$. The others hold all other shares of $`E`$ and send last, so they see $`v = \theta + E`$ first. A false score that nobody checks moves the opened sum past the level, so they release an attempt of their choice. Let $`\varphi`$ and $`\Phi`$ be the standard normal density and distribution function, and put $`\zeta = (v - B^2/2)/B`$.

**Proposition 7.** (a) An attempt has an honest sum of at most $`v`$ with chance $`\Phi(\zeta + B) - e^{-v}\Phi(\zeta)`$. (b) On an attempt that is released at $`v`$, the density of $`\mathbf{z}`$ over its centred form is $`\Pr[\theta \le v \mid \mathbf{z}]/\Phi(\zeta)`$ under the weight $`e^\theta`$, with supremum $`1/\Phi(\zeta)`$, and $`\mathbf{z}`$ has the mean $`\frac{\varphi(\zeta)}{B\Phi(\zeta)}c\mathbf{x}`$. With no test the mean is $`c\mathbf{x}`$.<sup>proof</sup>

*Proof.* The pair $`(\theta, v)`$ has the density of $`\theta`$ times $`e^{\theta - v}`$ on $`\theta \le v`$. The weight $`e^\theta`$ turns $`N(-B^2/2, B^2)`$ into $`N(B^2/2, B^2)`$ and keeps covariances. For (a), integrate $`1 - e^{\theta - v}`$ over $`\theta \le v`$. For (b), $`\theta`$ given $`v`$ is $`N(B^2/2, B^2)`$ cut at $`v`$, a set of chance $`\Phi(\zeta)`$. The cut moves its mean by $`-B\varphi(\zeta)/\Phi(\zeta)`$, and the regression of $`\mathbf{z}`$ on $`\theta`$ has slope $`-c\mathbf{x}/B^2`$. The conditional chance tends to 1 as $`\mathbf{z}`$ moves along $`c\mathbf{x}`$. $`\square`$

As $`v`$ gets smaller, both quantities in (b) get larger. Waiting for the value of $`v`$ whose probability in (a) is $`1/N_a`$ costs $`N_a`$ attempts on average, and no lie is needed. Table 1 takes $`B = 0.0619`$ from [the row for 17 of 17 in ML-DSA-87's format](glaze.md#smaller-rows).

| $`N_a`$ | $`2^6`$ | $`2^{10}`$ | $`2^{20}`$ | $`2^{64}`$ | $`2^{72}`$ |
|-|-|-|-|-|-|
| $`\log_2(1/\Phi(\zeta))`$ | 1.5 | 4.8 | 14.2 | 57.6 | 65.6 |
| mean of $`\mathbf{z}`$, in multiples of $`c\mathbf{x}`$ | 17 | 36 | 66 | 141 | 150 |

**Table 1.** What a pointwise proof pays for one unchecked lie, and the lean of the response.<sup>[computed](../code/calc/obstacles/short_kills.py)</sup> On this row 24,000 unchecked lies, each under the $`v`$ of $`N_a = 2^{10}`$, give a forgery.<sup>[measured](../code/calc/security/attacks-glaze-proof-shortcuts.py)</sup>

Denote by $`\rho`$ the probability that a lie passes its check. Consider a simulator that draws $`v`$ from its true distribution and then releases a centred $`\mathbf{z}`$ with probability $`\rho'`$, showing a catch otherwise. If the ratio of densities never exceeds $`F`$, then $`\rho' \ge \rho/(F\Phi(\zeta))`$ and $`1 - \rho' \ge (1 - \rho)/F`$, which together give $`F \ge 1 - \rho + \rho/\Phi(\zeta)`$.<sup>proof</sup> A loss of one bit per lie at Glaze's count of $`2^{72}`$ attempts requires $`\rho`$ of roughly $`2^{-65.6}`$ or below, and hence such a proof needs a check on every released attempt. A proof of scores sent after the response leaves each lie unchecked until that proof is due.

Besides Shamir's sharing, the sumset bound for finite sets of integers and the moments of a truncated normal distribution, the arguments rely on the following:

- bounds from this note on [grids](lower-bounds/plain-nonce.md#6-a-joint-grid-with-local-fine-pieces), [local pieces](lower-bounds/short-shares.md#8-local-pieces-under-any-test), [the standard's box split](lower-bounds/reject.md#3-the-standards-box-split), [talk](lower-bounds/reject-talk.md#the-model), [the Gaussian model](lower-bounds/reject-gauss.md#the-model) and [coin stores](lower-bounds/coin-stores.md#2-what-a-coin-hides);
- [Lemma 2 of Glaze](glaze.md#lemmas).
