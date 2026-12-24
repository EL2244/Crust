# Votes that are linear shares of one response

The note looks at consensus votes that are linear shares of an ML-DSA response $`\mathbf{z}`$, much as a BLS vote is a share of a signature: from $`T`$ votes on a message, anyone can interpolate the response. Its starting point is section 2 of [short shares](short-shares.md). Lean states Theorems 1 and 3 ([votes](../../lean/LowerBounds/Joint/Statement/Votes.lean)) and Theorem 2(a) ([shares](../../lean/LowerBounds/Joint/Statement/Shares.lean)); Theorem 2(b) and (c) are proved on paper. Each number comes from [a script](../../code/calc/bounds/joint.py).

There are three results:

- Every answer consumes secret nonce material, which must then be dealt again (section 2).
- Voters' shares give them no basis for rejecting a response, so under rules that are blind to the commitment and the challenge every response reaches the attacker. When the commitments are open, at standard deviation 24,500, the key can be computed from roughly $`2^{30}`$ responses (section 3).
- Votes sent in the clear identify cheaters only when $`N + 1 \ge T + 2f`$. For $`N = 3f+1`$, blame breaks down starting at $`f = 2`$ (section 4).

Two of these are attacks. The third is an impossibility result for blame. The last part of each section lists how its result can be avoided.

## 1. Model and results

Nonce and key are shared on polynomials of degree $`T-1`$ over $`\mathbb{Z}_q`$, at distinct nonzero points, with jointly uniform upper coefficients that are independent of the secrets. A vote is $`\mathbf{z}^{(i)} = \mathbf{y}^{(i)} + c\mathbf{s}_1^{(i)}`$, sent in the clear in one message, and a party votes at most once in a view, on one nonce vector. Public data do not depend on the upper coefficients, given the secrets. At most $`f`$ of the $`N`$ parties are corrupt, $`f \ge 1`$. A *view* is one turn of consensus, under one leader; in this file the word does not mean what a party sees. A message *completes* when $`T`$ votes on it exist, so that they interpolate to its response. [Simplex](../../ideas/chain/commonware.md) has $`N = 3f+1`$ and $`T = 2f+1`$.

| | Claim | Evidence |
|-|-|-|
| Theorem 1 | a leader completes $`\lfloor(N-g)/(T-g)\rfloor`$ messages in one view, and $`K`$ stored nonces serve at most $`K`$ answers | Lean `slots`, `pool`, `material` |
| Theorem 2 | voters cannot reject on their shares; if their rules are blind to $`\mathbf{w}`$, $`\mathbf{w}_1`$ and $`c`$, the key falls after about $`2^{30}`$ answers with $`\mathbf{w}`$ open at standard deviation 24,500, and after $`2^{35}`$ with $`\mathbf{w}_1`$ alone and uniform low bits | (a) Lean `shamirBlind`, `insider`; (b), (c) proof |
| Theorem 3 | given all $`N`$ votes and $`\mathbf{z}`$, votes name their cheaters exactly when $`N + 1 \ge T + 2f`$ | Lean `noBlame`, `blame` |

## 2. Each answer spends secret material

The ring $`R_q`$ is a product of 256 copies of $`\mathbb{F}_q`$. Let $`\varepsilon_c`$ be the largest chance that a challenge takes a given value at one factor. At a root $`\zeta`$ of $`X^{256}+1`$ modulo $`q`$, the characteristic function of $`c(\zeta)`$ at the frequency $`\nu`$ is the elementary symmetric polynomial of degree $`\tau`$ in the 256 numbers $`\cos(2\pi\nu\zeta^i/q)`$, divided by $`\binom{256}{\tau}`$. Its absolute values sum to $`2^{-92.19}`$ over $`\nu \ne 0`$, so $`\varepsilon_c \le (1 + 2^{-92})/q`$ and $`256\varepsilon_c \lt 2^{-14.99}`$ (computed in floating point).

**Theorem 1.**

- (a) A leader that holds $`g \lt T`$ shares completes $`r(g) = \lfloor(N-g)/(T-g)\rfloor`$ messages in one view, and $`r(g) \le K`$ exactly when $`g \lt T - (N-T)/K`$.
- (b) Let $`\mathbf{z}_j = \sum_{k \le K}a_{jk}\mathbf{Y}_k + c_j\mathbf{s}_1`$ for $`j \le K+1`$, with independent challenges and public $`a_{jk} \in R_q`$ that read earlier challenges alone. Except with chance $`256\varepsilon_c`$, public weights turn the $`\mathbf{z}_j`$ into $`\mathbf{s}_1`$.
- (c) Let $`\mathbf{z}_j = B_j\mathbf{u} + c_j\mathbf{s}_1`$ for $`j \le r`$, with independent challenges, $`\mathbf{u} \in \mathbb{Z}_q^D`$ and public $`\mathbb{Z}_q`$-linear maps $`B_j`$ that read earlier challenges alone. The $`\mathbf{z}_j`$ give $`\mathbf{s}_1`$ up to a space of expected dimension at most $`D/r + 256\ell\varepsilon_c`$.

*Proof.* (a) Show a different proposal to each of $`r(g)`$ disjoint groups of $`T-g`$ others, and add the $`g`$ own votes to each. And $`r(g) \le K`$ holds when $`N - g \lt (K+1)(T-g)`$, that is $`N - T \lt K(T-g)`$.

(b) Work at one factor. Among $`K+1`$ rows in $`\mathbb{F}_q^K`$, let $`j`$ be the first in the span of the earlier ones, with a relation $`\chi`$ that has $`\chi_j = 1`$. Then $`\sum_i\chi_i\mathbf{z}_i = (\sum_i\chi_ic_i)\mathbf{s}_1`$. The factor is $`c_j`$ plus a value fixed before $`c_j`$, so it vanishes with chance at most $`\varepsilon_c`$. Sum over the factors.

(c) Let $`W_j`$ be the pairs $`(\mathbf{u}', \mathbf{s}')`$ that make the first $`j`$ answers zero, $`n_j = \dim W_j`$, and $`d_j`$ the dimension of its image on $`\mathbf{s}'`$. Two keys fit the same answers exactly when their difference lies in that image, and $`d_j`$ falls with $`j`$. Put $`\varepsilon' = 256\ell\varepsilon_c`$. Two independent draws $`c, c'`$ of the next challenge cut out subspaces of $`W_j`$ with the same part $`Z`$ in $`\mathbf{s}' = 0`$. They meet in at most $`\dim Z`$ dimensions plus $`\ell`$ for each factor where $`c = c'`$. Each has dimension $`\dim Z + d_{j+1}`$, and their sum lies in $`W_j`$, so $`\mathbb{E}n_{j+1} + \mathbb{E}d_{j+1} \le \mathbb{E}n_j + \varepsilon'`$. Also $`\mathbb{E}n_1 \le D + \varepsilon'`$ and $`n_r \ge d_r`$. Adding up, $`r\mathbb{E}d_r \le D + r\varepsilon'`$. ∎

As a result, a fixed pool of nonces runs out, and each view needs newly dealt material. By (a) and (b), a view in which the leader may hold $`g`$ shares needs at least $`r(g)`$ nonce vectors.

With a dealt key and static corruption, proofs of threshold BLS allow a leader with $`g = T-1`$ shares. Matching that here takes 9 vectors at 17 of 25 and 34 at 67 of 100. With one vector, at most one message completes when $`g \le 8`$ at 17 of 25, and when $`g \le 33`$ at 67 of 100.

One fresh vector in each view is still not safe over two views. The leader presents a second message to the $`N - T`$ voters it has no need for. From the completed response the leader obtains their shares of $`\mathbf{y} + c\mathbf{s}_1`$, and their votes on the second message supply their shares of $`\mathbf{y} + c'\mathbf{s}_1`$. If $`c - c'`$ is a unit, the difference then reveals their key shares.

Each view yields $`N - T`$ new key shares. At $`g = f`$ and $`N = 3f+1`$, two views give the key, on two splits and if $`c - c'`$ is a unit, which fails with chance at most $`256\varepsilon_c`$. [A script](../../code/calc/security/attacks-votes-as-shares.py) plays this at $`g = f`$: forgeries follow after two views at 7, 10 and 25 validators, and none after one view with two blocks or with one block in each view. A split over three messages does harm within one view: with the honest votes in suitable groups of $`f`$, $`f`$ and 1, the leader computes the response to the message that has one honest vote, and in [runs](../../code/calc/security/attacks-split-votes.py) at $`N = 7`$, 13 and 97 the stock verifier accepts it.

One corrupt party that leads both views is sufficient. For any $`g`$, each view leaves $`N - T = f`$ voters over, and the leader leaves a disjoint set of voters over in the second view. Counting the leader's share, the two views produce $`1 + 2f = T`$ shares, which determine the key.

More generally, each left-over voter supplies one equation besides those of the $`r(g)`$ completed messages. Consequently a view needs $`K(T - g) \ge N - g`$, the condition under which $`K`$ groups leave no voter over.

For a rule that picks among $`K'`$ challenges and accepts with probability $`p`$, $`\varepsilon_c`$ becomes $`K'\varepsilon_c/p`$: the picked challenge takes a given value only if one of the $`K'`$ does, which has chance at most $`K'\varepsilon_c`$, and conditioning on acceptance divides this by $`p`$ at most.<sup>proof</sup>

Each of these breaks a hypothesis of the counts above, and needs its own argument of security:
- a different key in each view;
- individual keys and nonces, so that no honest nonce is used with two challenges;
- votes that are partial decryptions and never touch $`c`$;
- noise or a nonlinear step on the stored nonces.

## 3. Voters cannot reject

Write $`\mathbf{v} = \mathbf{t}' - \mathbf{A}\mathbf{s}_1`$, where $`\mathbf{t}'`$ is $`\mathbf{t}`$ or $`2^d\mathbf{t}_1`$, so $`\mathbf{v}`$ is $`\mathbf{s}_2`$ or $`\mathbf{s}_2 - \mathbf{t}_0`$ and $`\tau\lVert\mathbf{v}\rVert_\infty \lt q/4`$. Let $`\mathbf{A}`$ have full column rank at each factor. Then $`\mathbf{v}`$ gives $`\mathbf{s}_1`$.

**Theorem 2.**

- (a) The pairs of shares of any $`T - f`$ honest parties are uniform and independent of $`(\mathbf{y}, \mathbf{s}_1)`$. If each decides on its shares and public data, the event that all vote is independent of the secrets given the public data. Their votes give the corrupt parties $`\mathbf{z}`$, valid or not.
- (b) Let the attacker know $`Q`$ answers with whole commitments $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$. Let the challenges be independent, uniform and independent of the $`\mathbf{y}'`$, whose coordinates are independent, centred, below $`q/4`$ and subgaussian with parameter $`\sigma`$. If $`Q \ge \max(2^{26}, 72\sigma^2/\tau)`$, least squares gives $`\mathbf{s}_1`$ with chance above 1/2.
- (c) Let it know instead $`\mathbf{w}'_k \equiv \mathbf{A}\mathbf{y}_k + \mathbf{n}_k`$ with $`\lVert\mathbf{n}_k\rVert_\infty \le B \lt q/4`$ and, on each polynomial, mean square at most $`\sigma^2`$ over all $`k`$ and coefficients, $`\sigma \ge B/16`$. Let the challenges be independent, uniform and independent of all $`\mathbf{n}_k`$. The same holds for $`Q \ge \max(2^{35}, 75\sigma^2/\tau)`$.

*Proof.* (a) is Proposition 2 of [short shares](short-shares.md) for pairs, as $`T - f \le T-1`$. The corrupt parties add their own $`f`$ votes and interpolate.

(b) Each answer gives $`\mathbf{e} = \mathbf{w} - (\mathbf{A}\mathbf{z} - c\mathbf{t}') = \mathbf{y}' + c\mathbf{v}`$, over the integers since both terms are below $`q/4`$. On one polynomial let $`C_k`$ be the matrix of $`c_k`$ and $`M = \sum_kC_k^\top C_k`$. Its eigenvalues are $`\sum_k\lvert c_k(\alpha)\rvert^2`$ at the 128 pairs of complex roots $`\alpha`$ of $`X^{256}+1`$, sums of independent terms in $`[0, \tau^2]`$ with mean $`\tau`$. By Hoeffding's inequality all exceed $`0.98Q\tau`$ except with chance $`128\exp(-8 \cdot 10^{-4}Q/\tau^2) \lt 2^{-25}`$. Given the challenges, a coordinate of $`M^{-1}\sum_kC_k^\top\mathbf{e}_k - \mathbf{v}`$ is a linear form in the noise of squared length $`(M^{-1})_{ii} \le 1/(0.98Q\tau)`$. It reaches 1/2 with chance at most $`2\exp(-0.98Q\tau/8\sigma^2) \le 2e^{-8.82}`$, and $`1536 \cdot 2e^{-8.82} \lt 0.46`$. Rounding gives $`\mathbf{v}`$.

(c) Now $`\mathbf{e}_k = \mathbf{n}_k + c_k\mathbf{v}`$. Fix the $`\mathbf{n}_k`$ and put $`V = \sum_kC_k^\top\mathbf{n}_k`$; the error is $`M^{-1}V`$. All eigenvalues are within a factor $`1 \pm 2^{-10}`$ of $`Q\tau`$ except with chance $`256\exp(-2^{-19}Q/\tau^2) \lt 2^{-31}`$. With $`\lVert V\rVert_2 \le 16\lVert V\rVert_\infty`$ this gives $`\lVert M^{-1}V\rVert_\infty \le 1.016\lVert V\rVert_\infty/Q\tau`$. A coordinate of $`V`$ is $`\sum_k\langle\mathbf{a}_k, c_k\rangle`$ with $`\mathbf{a}_k`$ a signed shift of $`\mathbf{n}_k`$. Given the supports of the $`c_k`$ the signs are fair, so it is subgaussian with squared parameter $`U`$, the sum of $`a_{kj}^2`$ over the supports. $`U`$ is a sum of independent terms in $`[0, \tau B^2]`$ with mean at most $`Q\tau\sigma^2`$, so $`U \le 1.01Q\tau\sigma^2`$ for all coordinates except with chance below $`2^{-140}`$. The coordinate reaches $`0.492Q\tau`$ with chance at most $`2\exp(-0.1198Q\tau/\sigma^2) \le 2e^{-8.98}`$, and $`1536 \cdot 2e^{-8.98} \lt 0.39`$. Last, $`1.016 \cdot 0.492 \lt 1/2`$. ∎

By (a), answers reach the attacker unfiltered whenever votes are decided on shares and on data independent of the nonce and the challenge. Part (b) then gives $`Q = 2^{29.7}`$ at $`\sigma = 24{,}500`$.

Hiding $`\mathbf{w}`$ raises that count and does not stop the attack, as every corrupt voter holds $`c`$, which a vote needs. Suppose the attacker also has $`\mathbf{w}_1`$, as is the case if voters compute $`c`$ themselves. Then part (c) applies, for $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, to $`\mathbf{w}' = 2\gamma_2\mathbf{w}_1`$ with $`\mathbf{n} = -\mathbf{w}_0`$. Taking the low bits as uniform, this yields $`Q = 2^{35.0}`$. If $`\mathbf{w}_1`$ is not available, $`\mathbf{z}`$ and $`c`$ by themselves uncover the key after $`2^{37}`$ answers for the stock nonce, which is the nonce unmodified FIPS 204 draws (Lean [`stock65`](../../lean/LowerBounds/Leak/Main.lean#L17), with chance at least 2/3). Not one of these attacks needs a lattice step.

A rule that reads $`\mathbf{w}`$, $`\mathbf{w}_1`$ or $`c`$ lies outside these counts. A filter on $`c`$ makes the challenge non-uniform, and a filter on $`(\mathbf{w}, c)`$ needs a step from MLWE. The [file on leakage](leak.md) gives the general form of this bound, with its own Lean proof.

The attack can be avoided in three ways:
- by testing the joint value before release, which adds a round;
- by keeping shares encrypted until a test passes;
- by keys whose life ends early.

## 4. Votes in the clear do not name cheaters

A *judge* sees all $`N`$ votes and $`\mathbf{z}`$. Its state and the public data are jointly independent of the upper coefficients, given the secrets. Each party may decide to vote by a rule on its pair of shares.

**Theorem 3.** (a) Let $`Y, Y'`$ be disjoint sets that leave out exactly $`T-2`$ parties. There are nonzero errors $`\mathbf{e}_i`$ such that a run in which $`Y`$ adds $`\mathbf{e}_i`$ to its nonce shares and a run in which $`Y'`$ subtracts $`\mathbf{e}_i`$ show the same votes, with the same nonce and key. (b) If $`N + 1 \ge T + 2f`$, votes that fit a polynomial through $`\mathbf{z}`$ outside at most $`f`$ parties fit no other in that way.

*Proof.* (a) Let $`O`$ be the $`T-2`$ parties left out, $`\Theta(X) = X\prod_{o \in O}(X - x_o)`$ and $`\mathbf{e}_i = \Theta(x_i)\mathbf{e}`$ for a vector $`\mathbf{e} \ne 0`$. $`\Theta`$ has degree $`T-1`$, vanishes at 0 and on $`O`$, and nowhere else. Let the nonce polynomial be $`\Pi`$ in the first run and $`\Pi + \Theta\mathbf{e}`$ in the second, which is again uniform with the same constant term. In both runs the parties act on $`\Pi + \Theta\mathbf{e}`$ in $`Y`$ and on $`\Pi`$ elsewhere. (b) Two such polynomials agree at 0 and at $`N - 2f \ge T-1`$ further points, so they are equal. ∎

Part (b) requires every vote as well as the true $`\mathbf{z}`$, and a judge in practice may lack either. If $`m`$ votes are missing, $`N`$ shrinks to $`N - m`$. A leader holding $`2f+1`$ of $`3f+1`$ votes therefore identifies no cheater, not even at $`f = 1`$. [A script](../../code/calc/security/attacks-split-votes.py) reproduces this at $`N = 7`$, 13 and 97. There, each of the $`2f+1`$ voters fits one lie, whereas at degree $`f`$ the liar is named. Without access to the true $`\mathbf{z}`$, the condition becomes $`N \ge T + 2f`$. [Hirt et al., 2011](../../references.md#hlmr11) (section 2) state this condition as $`d + 2e \lt n`$, for a degree $`d`$ and $`e`$ corrected errors.

By (a), any judge names a party of $`Y`$ with equal probability in the first run and in the second, where $`Y`$ is honest. Sets like those in (a), each of at most $`f`$ parties, exist if and only if $`N + 2 \le T + 2f`$. Hence there is no gap between (a) and (b): the boundary is the unique-decoding radius, with $`\mathbf{z}`$ added as a point.

It follows that at $`N = 3f+1`$ and $`T = 2f+1`$ blame fails from $`f = 2`$. Defeating it needs $`\lceil(N-T+2)/2\rceil`$ cheaters: 5 at 17 of 25 and 18 at 67 of 100.

To restore blame, one can check each party's share (a MAC, a proof, or a public image of a short share) or lower the degree, as [Gyre](../../ideas/test-opened/gyre.md) does. Its openings decode errors.

## 5. What Lean covers

For Theorem 1, Lean proves the groups and the equivalence in (a), (b) over any field, and (c) over any finite field, with any number of factors and for independent challenges, taking a bound $`\varepsilon`$ on their masses as a hypothesis. For Theorem 2 it proves (a) through the claims on shares. All of Theorem 3 is proved. Lean additionally checks [a case](../../lean/LowerBounds/Joint/Witness/Limits.lean) in which one missing vote breaks blame at 3 of 4.

Lean does not cover:

- the value of $`\varepsilon_c`$, computed in section 2;
- the isomorphism of $`R_q`$ with its factors;
- Theorem 2(b) and (c).
