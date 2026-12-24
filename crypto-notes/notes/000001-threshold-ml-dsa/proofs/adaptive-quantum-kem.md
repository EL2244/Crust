# KEM secrets that open later, against quantum queries

Several adaptive proofs have a step in common, and this page isolates it: against an adversary that corrupts parties adaptively and queries the oracle $`G`$ in superposition, the KEM secrets between honest parties are replaced by symbols in the random oracle's table. The proofs for [Gyre](adaptive-gyre.md) and [Gyre against quantum queries](adaptive-quantum-gyre.md), [Varve](adaptive-seed.md), [majority Moulin](adaptive-moulin-majority.md) and [its other form](adaptive-moulin-majority-ahead.md), [unaided Moulin](adaptive-quantum-moulin-unaided.md), [Graupel](adaptive-quantum-graupel.md), [late committees](adaptive-late-committees.md) and [Serac's dealing](serac-deals.md) use it, and the last of these calls part 1 of Theorem K1 under the three conditions of section 1. The model, notation and rules come from [the tools for adaptive corruption](adaptive-tools.md) and [the quantum lift](quantum-lift.md). The step sharpens Lemma N0-Q of the tools and touches no protocol. Its results are these:

- Theorem K1 (weak tests). If the KEM is IND-CCA secure when one key faces several challenges, a bound proved in the *table game*, in which the secrets not yet exposed are symbols, passes to the real game. The bound is read against an adversary $`\mathcal{A}^\ast`$ that asks the same queries and abandons the run when it touches a hidden secret, which takes three conditions (section 1). The root of the chance grows by $`c_D\sqrt{\mathrm{Kem}}`$ and a search term, beside terms with no root, with $`\mathrm{Kem}`$ the KEM's advantage summed over cells and $`c_D \approx 0.46\ln D + 1`$ logarithmic in the depth $`D`$.
- Lemmas 1 and 2, on which Theorems K1 and K2 rest.
- Three readings of the cell count, each of which shrinks it (section 5).
- Theorem K2 (phases), in which the depth drops out and the number of times of exposure enters the cost instead (section 6).
- Theorem 2′, the result for majority Moulin, with its ML-KEM term tabulated in Tables 3 and 4 (section 7).

A static proof replaces all these secrets with random strings in one step. An adaptive proof has no such option. A key or the coins of a ciphertext may be revealed later, and the proof has to show that the adversary did not query the oracle on a secret *before* that secret was revealed. The semi-classical form of one-way to hiding ([Ambainis, Hamburg and Unruh, 2019](https://eprint.iacr.org/2018/904), Theorems 1 and 2) handles this with a measurement on each layer of queries. The measurements disturb the run, and the disturbance puts a factor $`4D`$ on the KEM's advantage at depth $`D`$.

The measurements used here are *weak*. The reduction knows a candidate for the secret and draws the tables itself. With both at its disposal, it can let most of a query through and test only part of it. The final state is a polynomial in the strength of the test, and a sequence of about $`\frac{1}{3}\ln D`$ strengths runs from the real game to a game in which no query touches a hidden secret. The factor drops to $`c_D^2`$, which at $`D = 2^{32}`$ is 7 bits as opposed to 34. The count of cells is multiplied by it.

*Words.* A party *falls* when it is corrupted adaptively.

## 1. The setting and the theorem

We keep section 5 of the tools. Honest code uses a KEM secret of $`\kappa`$ bits only in one of $`\nu`$ *key fields* of an input to the random oracle $`G`$. Keys and encapsulations take fresh coins. A *cell* $`\gamma`$ is a set of at most $`r`$ places for encapsulations from one sender to one key that are exposed together. If secrets open only at falls, a cell is an ordered pair of a sender and a key. If a single secret can be disclosed, each place is a cell and $`r = 1`$. We write $`N_{\mathrm{pair}}`$ for the number of cells in both cases. All keys and places are drawn ahead, and section 5 lifts this. The adversary $`\mathcal{A}`$ queries $`G`$ on $`Q`$ slots in $`D`$ layers. There are $`n`$ *counted calls*: its classical queries, and honest calls that hold a string in a key field.

The oracle $`O_0`$ reads the table $`\mathsf{Tab}`$ with all secrets replaced by symbols, and $`O_1`$ does so for the exposed secrets only. They agree outside the set $`S`$ of inputs that hold an unexposed secret, and $`S_\gamma`$ is the part for one cell. $`O_0`$ gives the real game, but for an event of chance $`\varepsilon_0`$ on keys and coins: a decapsulation fails, or two places have equal secrets (bounded as in Lemma N0-Q). A counted call in $`S`$ is a *stop*. $`O_1`$ gives the table game up to a stop.

Inputs are *named* if each key field comes with a field for a ciphertext, honest code puts each secret beside the ciphertext that it came from, and a secret counts only beside its own ciphertext. Then $`\varepsilon_0`$ covers two places with equal ciphertexts, under any keys, in place of equal secrets, and all games end at once on such draws. An index or a hash of a committee's description cannot serve as the name, since what it points to is settled only in the run. Put $`\mu = \nu 2^{-\kappa}`$ for named inputs and $`\mu = r\nu 2^{-\kappa}`$ otherwise, and $`\eta = (2\sqrt{DQ\mu} + \sqrt{n\mu})^2`$.

The constant is

```math
c_D = 1 + \min_{J \ge 1} J\sigma\Big(\frac{\ln D}{2J}\Big), \qquad \sigma(s) = \frac{\sinh s}{\sqrt{\cosh s}} .
```

It is at most $`0.472\ln D + 1`$ for $`D \ge 16`$, and $`0.47\ln D + 1`$ for $`D \ge 82`$.<sup>[computed](../code/calc/security/adaptive-quantum-kem.py)</sup>

| $`\log_2 D`$ | 8 | 16 | 32 | 56 | 64 | 88 | 128 |
|-|-|-|-|-|-|-|-|
| steps $`J`$ | 2 | 4 | 7 | 12 | 14 | 19 | 28 |
| $`c_D`$ | 3.57 | 6.14 | 11.26 | 18.95 | 21.51 | 29.21 | 42.03 |
| $`\log_2 c_D^2`$ | 3.7 | 5.2 | 7.0 | 8.5 | 8.9 | 9.7 | 10.8 |

**Table 1.** The constant of the weak tests.<sup>[computed](../code/calc/security/adaptive-quantum-kem.py)</sup>

Let $`\mathcal{A}^\ast`$ be the adversary that runs $`\mathcal{A}`$, holds the ciphertexts and secrets of all places as advice, measures before each layer whether some slot lies in $`S`$, and gives up if so. It has the slots and layers of $`\mathcal{A}`$. Write $`p^\ast`$ for the chance of the event $`W`$ in the table game against $`\mathcal{A}^\ast`$. A bound over ideal keys or channels covers $`\mathcal{A}^\ast`$ under three conditions.
- No later step uses the secrecy of a KEM value or the freshness of a ciphertext. Events of that kind leave first, in the real game.
- Keys and coins are independent of $`G`$. If a specification draws them through $`G`$ under seeds, the step to tables for these seeds comes first ([Theorem D](adaptive-quantum-kem-draws.md#2-draws-through-the-oracle), under its rules (D1) to (D4) and with terms that count all seeds).
- All later reductions, including those to MLWE and SelfTargetMSIS, run the tests on every place. Each query is compared in superposition with a list of all places ($`2^{51}`$ in the third row of Table 3) or of the ciphertexts produced, a comparison that is cheap only given quantum-readable memory.

**Theorem K1** (weak tests). There are families of reductions with the slots and layers of the game, each with one member for each cell, against one key with $`r`$ challenges. Part 1 uses at most $`2J + 5`$ families. Let $`\mathrm{Kem} \le N_{\mathrm{pair}}\mathsf{Adv}^{\text{IND-CCA}}_r`$ bound the sum of the advantages in each family. Put $`x = c_D\sqrt{\mathrm{Kem}} + 4\sqrt{DA}`$. In general take $`A = N_{\mathrm{pair}}Q\mu`$, $`A' = N_{\mathrm{pair}}n\mu`$ and $`E = N_{\mathrm{pair}}\eta`$. For named inputs with $`n\mu \lt 1`$, $`\mu' = \mu/(1 - n\mu)`$ and $`8DQ\mu' \lt 1`$ one may also take

```math
A = \frac{2Q\mu'(1 + \mathrm{Kem})}{1 - 8DQ\mu'}, \qquad A' = 2n\mu'(1 + \mathrm{Kem} + 4DA), \qquad E = \big(2\sqrt{DA} + \sqrt{A'}\big)^2 .
```

1. *One side.* $`p_{\mathrm{real}} \le (\sqrt{p^\ast} + x)^2 + \mathrm{Kem} + E + \varepsilon_0`$.
2. *Both sides.* With $`e = \mathrm{Kem} + A' + \varepsilon_0`$, each of $`\sqrt{p_{\mathrm{real}}}`$ and $`\sqrt{p_{\mathrm{table}}}`$ is at most the root of the other chance plus $`e`$, plus $`2x`$. Also $`\lvert p_{\mathrm{real}} - p_{\mathrm{table}} \rvert \le 2x + e`$.<sup>[proof](#4-proof-of-theorem-k1)</sup>

Should the first or the third condition fail, part 2 delivers the factor $`(2c_D + 1)^2`$ all the same, or 9.1 bits at $`D = 2^{32}`$. Both parts and Theorem K2 assume the second condition. The bound does not shed the square root of the advantage. In a forgery game the bound is squared once more, and the root costs at most one bit. Whether a constant factor can replace $`c_D^2`$ at every depth, and whether a claim of secrecy can avoid the root with no guess of the corrupt set, is open.

No term gets larger as the number of corruptions goes up, and the term with the KEM's advantage depends on the depth only through its logarithm. Forgery arguments use part 1, and secrecy claims use part 2. A design that calls part 1 or 2 of Lemma N0-Q may call this theorem in place of that part, with $`r = 1`$ if it reveals secrets individually, as is the case for Varve, Gyre and changing committees. The search term on both sides is about double its size in part 1 of Lemma N0-Q, and for named inputs about double its size in part 2. For other names, part 2 of Lemma N0-Q counts its bound $`b`$, while this theorem counts all places.

The Lean files prove parts 1 and 2 of Lemma N0-Q, and this theorem for $`r = 1`$ [in general](../lean/Adaptive/Tables/Statement/Weak.lean) and [for named inputs](../lean/Adaptive/Tables/Statement/Named.lean), and for cells of any size [in general](../lean/Adaptive/Tables/Statement/Cells.lean) and [for named inputs](../lean/Adaptive/Tables/Statement/CellsNamed.lean). In Lean the named form has the same $`A`$, $`A'`$ and $`E`$ and adds the birthday bound on equal secrets to $`1 + \mathrm{Kem}`$. It holds with 1 replaced by any bound $`b`$, and in part 1 it uses $`3J + 6`$ families. In the forms for cells of any size, taking a bound $`b \gt 1`$ costs $`b^2`$. In each form, twice the birthday bound on equal secrets is added to $`\mathrm{Kem}`$ under the root, and the general forms lose the chance of equal ciphertexts on top of that.<sup>[Lean](../lean/Adaptive/Tables/Statement/Weak.lean)</sup>

## 2. Weak tests

Let $`P`$ project on the basis states of a layer in which some slot lies in the present $`S`$. For $`0 \le w \le 1`$, a *test with pass* $`w`$ is the instrument with $`M_0 = 1 - (1 - w)P`$ and $`M_1 = \sqrt{1 - w^2}P`$. The outcome 1 is a *find* and ends the run. At $`w = 1`$ the test does nothing, and at $`w = 0`$ it is the full puncture of the semi-classical lemma. A circuit computes the bit $`P`$, turns a fresh qubit by the angle $`\arccos w`$ if the bit is set, uncomputes the bit and measures the qubit.

Let $`\Gamma_w`$ be a game with a test of pass $`w`$ before each layer, $`F(w)`$ its chance of a find, and $`\Psi(w)`$ the list of the vectors at all leaves with no find, each scaled by the root of its classical weight. Then $`F(w) = 1 - \lVert\Psi(w)\rVert^2`$. The lemma bounds the distance between no test and the full test by chances of finds.

**Lemma 1.** For $`s \gt 0`$ and an integer $`J \ge 0`$ put $`w_j = \tanh((j - \frac12)s)`$ and $`w_\ast = \tanh(Js)`$. Then

```math
\lVert\Psi(1) - \Psi(0)\rVert \le \sigma(s)\sum_{j=1}^{J}\sqrt{F(w_j)} + \sqrt{D}e^{-Js}\sqrt{F(w_\ast)} .
```

<sup>[Lean](../lean/Quantum/Weak/Statement/Sharp.lean)</sup>

*Proof.* All other steps are linear maps that do not read $`w`$ and keep the total squared norm. So each entry of $`\Psi(w)`$ is a polynomial in $`w`$ of degree at most $`D`$, and we may put in complex values. For $`\lvert w \rvert = 1`$ the map $`M_0`$ is unitary, so $`\lVert\Psi(w)\rVert = 1`$ on the unit circle.

*One step.* For real $`a`$ with $`\lvert a \rvert \lt 1`$, the map $`\varphi(z) = (z + a)/(1 + az)`$ sends the circle to itself and 0 to $`a`$. Write $`\Psi(\varphi(z)) = \sum_k v_kz^k`$. Parseval's identity on the circle gives $`\sum_k \lVert v_k \rVert^2 = 1`$, and $`v_0 = \Psi(a)`$, so $`\sum_{k \ge 1}\lVert v_k \rVert^2 = F(a)`$. For $`0 \lt t \lt 1`$, Cauchy-Schwarz gives

```math
\lVert\Psi(\varphi(t)) - \Psi(\varphi(-t))\rVert \le 2\sum_{k\ \mathrm{odd}}\lVert v_k \rVert t^k \le \frac{2t}{\sqrt{1 - t^4}}\sqrt{F(a)} .
```

With $`a = \tanh u`$ and $`t = \tanh(s/2)`$ we have $`\varphi(\pm t) = \tanh(u \pm s/2)`$ and $`2t/\sqrt{1 - t^4} = \sigma(s)`$. The steps at $`u = (j - \frac12)s`$ lead from 0 to $`w_\ast`$.

*The last step.* Let $`\psi_t`$ be the state of $`\Gamma_{w_\ast}`$ before test $`t`$, on all branches. The difference $`\Psi(1) - \Psi(w_\ast)`$ is the sum of the vectors $`(1 - w_\ast)P\psi_t`$, each carried to the leaves by the untested run. Its norm is at most $`(1 - w_\ast)(D\sum_t\lVert P\psi_t \rVert^2)^{1/2}`$, and $`F(w_\ast) = (1 - w_\ast^2)\sum_t\lVert P\psi_t \rVert^2`$. Now $`(1 - w_\ast)/(1 + w_\ast) = e^{-2Js}`$. $`\square`$

At $`J = 0`$ the lemma coincides with the bound $`\sqrt{DF(0)}`$ of the semi-classical lemma. A full test at each layer removes an amplitude before it can grow, and in doing so can miss what a run of $`D`$ layers builds up. A test removing a fraction $`1/L`$ of the amplitude picks up what $`L`$ layers accumulate. Putting one test at each scale $`L`$ from 1 to $`D`$ catches all of it, and each scale costs a constant amount.

*The step with real passes.* Lean proves the step with no complex values. Let $`\psi_+`$, $`\psi_-`$ and $`\psi_0`$ be the runs at $`\varphi(t)`$, $`\varphi(-t)`$ and $`a`$, and follow $`\Phi = \lVert\psi_+ - \psi_-\rVert^2 + t^{-2}\lVert\psi_+ + \psi_- - 2\psi_0\rVert^2`$, which starts at 0. Other steps keep $`\Phi`$. A test raises it by $`(1 - a^2)\frac{4t^2}{1 - t^4}\lVert P\psi_0\rVert^2`$, less the square $`(1 - a^2)(t^{-2} - t^2)\lVert P(\frac{\psi_+}{1 + at} + \frac{\psi_-}{1 - at} - \frac{2\psi_0}{1 - t^4})\rVert^2`$. The first terms sum to $`\sigma(s)^2F(a)`$.

*An elementary form.* A comparison of two runs alone loses only 8%. For real $`w = \tanh y`$ and $`w' = \tanh y'`$, a layer lowers the inner product of the two runs by $`(1 - ww')\langle P\psi_t, P\psi'_t \rangle`$, and other steps keep it. Cauchy-Schwarz gives $`1 - \mathrm{Re}\langle\Psi(w), \Psi(w')\rangle \le \cosh(y - y')\sqrt{F(w)F(w')}`$. Hence $`\lVert\Psi(w) - \Psi(w')\rVert^2 \le 4\sinh^2((y - y')/2)\sqrt{F(w)F(w')}`$. With tests at $`\tanh(js)`$ the constant is $`1 + 2J\sinh(\ln D/4J)`$, which is 12.2 at $`D = 2^{32}`$ and $`J = 22`$, and tends to $`1 + \frac12\ln D`$.<sup>[Lean](../lean/Quantum/Weak/Statement.lean)</sup>

For the lemma to apply, the tester must know $`S`$ and the oracle's values on $`S`$, as in the double-sided lemmas. Here the tester does know them: the entries under a symbol were drawn by the reduction itself.

## 3. A search under weak tests

When the secret has been swapped for a random string, a find can happen only by chance. A weak test leaves room for amplification, with the result that this chance rises as $`w`$ approaches 1. Lemma 2 puts a bound on it.

**Lemma 2.** Let $`\omega`$ be random. Run $`u`$ and $`v`$ along one classical history. Let each layer act on $`u`$ by a contraction $`L`$ and on $`v`$ by $`L_\omega`$. Both keep the inputs of the slots, agree off a projection $`P_\omega`$ on inputs, and $`L_\omega P_\omega`$ is $`w`$ times an isometry. Put $`A = \mathbb{E}\sum_t\lVert P_\omega u_t \rVert^2`$. Then $`(1 - w^2)\mathbb{E}\sum_t\lVert P_\omega v_t \rVert^2 \le 4A(1 + w)/(1 - w)`$, and $`\mathbb{E}\lVert v_t - u_t \rVert^2 \le 4DA`$ at all times.<sup>proof; [Lean](../lean/Quantum/Weak/Statement.lean "Luck, LuckTwo") for chances of finds and stops</sup>

*Proof.* Put $`\delta = v - u`$, $`a = P_\omega u`$ and $`b = P_\omega v`$. Before a layer $`\lVert\delta\rVert^2 \ge \lVert(1 - P_\omega)\delta\rVert^2 + (\lVert b \rVert - \lVert a \rVert)^2`$. After it $`\lVert\delta\rVert^2 \le \lVert(1 - P_\omega)\delta\rVert^2 + (w\lVert b \rVert + \lVert a \rVert)^2`$. So the squared norm gains at most $`2(1 + w)\lVert a \rVert\lVert b \rVert - (1 - w^2)\lVert b \rVert^2`$, other steps do not raise it, and it starts at 0 and stays nonnegative. With $`B = \mathbb{E}\sum_t\lVert b_t \rVert^2`$ this gives $`(1 - w^2)B \le 2(1 + w)\sqrt{AB}`$. For the second claim, $`\lVert\delta\rVert`$ gains at most $`2\lVert a \rVert`$ in a layer. $`\square`$

Setting $`w = \tanh y`$ gives the bound $`4Ae^{2y}`$. Its values run from $`4A`$, the value for full tests, to $`4DA`$, the cost of a Grover search. The square roots of these bounds make a geometric series over the passes. Its final terms dominate the sum, which keeps any logarithm out of the search term.

## 4. Proof of Theorem K1

**The games.** $`\Gamma_w`$ answers the layers of $`\mathcal{A}`$ by $`O_0`$, after a test with pass $`w`$ on $`S`$. A stop ends the run at a leaf that we keep in $`\Psi(w)`$ and do not count as a win. Let $`\Pi`$ project on the leaves in $`W`$. $`\Gamma_1`$ is the real game up to a stop, so $`p_{\mathrm{real}} \le \lVert\Pi\Psi(1)\rVert^2 + \Lambda + \varepsilon_0`$, where $`\Lambda`$ is the chance of a stop in $`\Gamma_1`$. In $`\Gamma_0`$ no slot of a surviving branch lies in $`S`$, the only set on which $`O_0`$ and $`O_1`$ differ. So these branches are those of the table game against $`\mathcal{A}^\ast`$, and $`\lVert\Pi\Psi(0)\rVert^2 \le p^\ast`$. It remains to bound $`F(w)`$ and $`\Lambda`$.

**The reduction.** $`\mathcal{B}_{\gamma,w}`$ gives its public key to the receiver of $`\gamma`$ and its challenge ciphertexts to the places of $`\gamma`$. It draws $`\mathsf{Tab}`$ and all other keys and places itself, and runs $`\Gamma_w`$ with its challenge secrets in the role of the secrets of $`\gamma`$. The receiver's other decapsulations are answered by symbols or by the oracle of the IND-CCA game, and both are classical. At a find it measures the inputs of the layer and outputs 1 if one lies in $`S_\gamma`$. It outputs 0 at an exposure of $`\gamma`$, at a stop and at the end. Before that exposure it needs no coins and no secret key of $`\gamma`$.

With true secrets it runs $`\Gamma_w`$ exactly, and outputs 1 with chance $`(1 - w^2)\sum_t\lVert P_\gamma\psi_t \rVert^2`$. Since $`P \le \sum_\gamma P_\gamma`$, these chances sum to at least $`F(w)`$.

With random secrets $`\omega`$, compare its run $`v`$ with the run $`u`$ that neither tests nor replaces $`\omega`$ in a layer. End both at the exposure of $`\gamma`$ and at each stop. A stop on $`\omega`$ only removes branches from $`u`$, so the weights of $`u`$ are at most those of a run that does not read $`\omega`$. Lemma 2 applies, with $`A_\gamma \le Q\mu`$, since a slot holds a random secret with chance at most $`\mu`$. With $`w = \tanh y`$ and $`A \ge \sum_\gamma A_\gamma`$ we get $`\sqrt{F(w)} \le \sqrt{\mathrm{Kem}} + 2e^y\sqrt{A}`$.

**The sum.** Take $`s = \ln D/2J`$, so that $`\sqrt{D}e^{-Js} = 1`$. The coefficients of Lemma 1 add up to $`c_D`$. For the search term, $`\sigma(s)\sum_j e^{(j - 1/2)s} = \sigma(s)(\sqrt{D} - 1)/(2\sinh(s/2)) \le \sqrt{D}`$, because $`\cosh^2(s/2) \le \cosh s`$. The last step adds $`e^{Js} = \sqrt{D}`$. So $`\lVert\Psi(1) - \Psi(0)\rVert \le x`$.

**Stops.** The reduction at $`w = 1`$ that outputs 1 at a stop in $`S_\gamma`$ does so with chance at most $`\eta`$ on random secrets, since the root of this chance is at most $`\sqrt{n\mu}`$ in $`u`$, and $`v`$ lies within $`2\sqrt{DQ\mu}`$ of $`u`$ by Lemma 2. So $`\Lambda \le \mathrm{Kem} + N_{\mathrm{pair}}\eta`$.

**Named inputs.** Let $`V_\gamma`$ be the total weight, over slots and key fields, on inputs that name an unexposed ciphertext of $`\gamma`$. On a branch of $`u`$ with no stop so far, a secret of $`\omega`$ is uniform on all but the strings of the counted calls. So $`A_\gamma \le (\mu'/\nu)V_\gamma(u)`$. By the proof of Lemma 2, $`V_\gamma(u) \le 2V_\gamma(v) + 8\nu QDA_\gamma`$: the part of $`v - u`$ that is born in one layer meets at most $`\nu Q`$ fields, and the roots add over layers. A reduction that runs $`\Gamma_w`$ to a random slot and field, and outputs 1 if it names $`\gamma`$, shows that $`V_\gamma(v) \le V_\gamma(\Gamma_w) + \nu Q\mathsf{Adv}_\gamma`$. A field names one place, so $`\sum_\gamma V_\gamma(\Gamma_w) \le \nu Q`$. Hence $`\sum_\gamma A_\gamma \le 2Q\mu'(1 + \mathrm{Kem}) + 8DQ\mu'\sum_\gamma A_\gamma`$. The same steps on the $`\nu n`$ fields of counted calls bound by $`A'`$ the sum of the chances $`A'_\gamma`$ of a stop on $`\omega`$ in $`u`$. At $`w = 1`$ a stop on $`\omega`$ in $`v`$ has chance at most $`(\sqrt{A'_\gamma} + 2\sqrt{DA_\gamma})^2`$, and Minkowski's inequality sums these to $`E`$.

**Both sides.** Let $`\Gamma'_w`$ answer by $`O_1`$. Its branches at $`w = 0`$ are those of $`\Gamma_0`$, and all steps above hold for it. So the unit vectors $`\Psi(1)`$ and $`\Psi'(1)`$ lie within $`2x`$. $`\Gamma'_1`$ is the table game up to a stop. There $`u = v`$, so a stop has chance at most $`\mathrm{Kem} + A'`$. Count stops as wins in one direction and as losses in the other. $`\square`$

*Cost of the reductions.* They make the comparisons with hidden secrets that $`O_0`$ needs anyway, as in Lemma N0-Q, and one rotation and one measurement for each layer. A rotation that is off by $`\epsilon`$ adds at most $`D\epsilon`$ to each norm. One reduction for each cell can also draw its pass at random, in proportion to the coefficients of Lemma 1. Cauchy-Schwarz then gives $`c_D\sqrt{\mathrm{Kem}}`$ again, with $`\sqrt{6c_DDA}`$ in place of $`4\sqrt{DA}`$: each pass $`\tanh y`$ has the search term $`4Ae^{2y}`$, and the coefficients times $`e^{2y}`$ sum to $`(D - 1)/(2\sqrt{\cosh s}) + D \le 3D/2`$.

Taking $`J = 0`$, part 1 becomes $`x = \sqrt{D(\mathrm{Kem} + 4A)}`$. This removes the factor 4 of Lemma N0-Q in a forgery game, even with full tests.

## 5. What the count of cells can be

The factor $`N_{\mathrm{pair}}`$ is not a quantum effect and is already present in Lemma N0. The next three readings each cut it down.

**Ciphertexts that are made.** Let inputs be named, and let at most $`n_{\mathrm{made}}`$ ciphertexts be made on each branch. [Theorem K3](adaptive-quantum-kem-draws.md#1-places-that-join-late) carries Theorems K1 and K2 to places that join when they are made, for a root step $`(\sqrt{\xi}, \xi)`$ with $`\xi = (Q + n)\nu n_{\mathrm{made}}2^{-256}`$ for ML-KEM. Failures of decryption count over all places, and equal ciphertexts cost $`n_{\mathrm{made}}^22^{-257}`$. The caps on the cells of a key are set before it shows, and the advantage is read in a game that gives challenges at any time (at $`r = 1`$ the usual game serves, for one more term).

After it a place enters $`S`$ only when it is made, $`\mathcal{B}_{\gamma,w}`$ asks for a challenge only then, and the tests of $`\mathcal{A}^\ast`$ read only ciphertexts that are made.<sup>[proof](adaptive-quantum-kem-draws.md#1-places-that-join-late)</sup> The numbers of challenges of all cells then sum to at most $`n_{\mathrm{made}}`$ on each branch, where the places number $`N_{\mathrm{pair}}r`$. This form [does not serve where a receiver is cloned](caps-at-birth.md#4-majority-and-helped-moulin-with-the-sealed-layer).

**Planted sets.** Consider one committee with at most $`f`$ falls and no disclosures. A reduction plants keys at a random set of $`m`$ parties, turns every ciphertext among them into a challenge, and stops once one of them falls. It outputs 1 if the least cell hit by a find is planted. Under true secrets the set stays independent of the run up to that stop. Consequently each find is counted with probability at least $`\alpha = \binom{N - 2 - f}{m - 2}/\binom{N}{m}`$, the probability that the set contains both ends of the cell and none of $`f`$ other parties. Under random secrets and named inputs a key field names one place, which allows Lemma 2 to be applied once to all planted cells, with $`A \le Q\mu`$. This yields $`\alpha F(w) \le \mathsf{Adv} + 4e^{2y}Q\mu`$ at $`w = \tanh y`$, and by the same argument $`\alpha\Lambda \le \mathsf{Adv} + \eta`$. For named inputs it follows that the general form of Theorem K1 holds with $`1/\alpha`$ in place of $`N_{\mathrm{pair}}`$, and with the advantage against $`m`$ keys and $`(m-1)r`$ challenges to each.<sup>proof</sup> The sampler here is that of [Bellare, Riepel, Tessaro and Zhang, 2024](https://eprint.iacr.org/2024/1258) (Theorem 3.3), used with two marked parties. The loss stays under $`1.85(f+2)^2`$. For $`m = 2`$ it equals $`\binom{N}{2}`$.

| $`N`$, $`f`$ | 5, 1 | 10, 3 | 25, 8 | 100, 33 | 128, 42 | 100, 1 |
|-|-|-|-|-|-|-|
| ordered pairs | 20 | 90 | 600 | 9,900 | 16,256 | 9,900 |
| best $`m`$ | 3 | 4 | 5 | 5 | 5 | 67 |
| $`1/\alpha`$ | 5 | 21 | 117 | 1,724 | 2,777 | 6.6 |

**Table 2.** The loss on the multi-user advantage that static proofs use.<sup>[computed](../code/calc/security/adaptive-quantum-kem.py)</sup>

The gain is large only where few parties fall. If the advantage rises with the number of challenges to one key, which is the case for a search on the 32-byte message, then $`m = 2`$ is about the best choice at $`f \approx N/3`$, and one bit is gained.

**The find game.** Lemma 1 requires only that finds be rare. In this game a challenger holds all keys, creates ciphertexts on request, decapsulates other ciphertexts, opens keys and coins on request, and answers in superposition whether $`K`$ is the secret of an honest ciphertext $`ct`$. A player wins by outputting an unexposed pair $`(ct, K)`$. With named inputs a single player runs $`\Gamma_w`$, making two calls per key field. The first call returns whether the field holds the secret of the ciphertext next to it (the only information that $`O_0`$ and the test read from the secrets), and the second uncomputes that bit. Honest code keeps symbols, while an exposure opens keys or coins. On a find the player measures the layer's inputs and returns a pair in $`S`$. On a stop it returns the pair from that call. This bounds both $`F(w)`$ and $`\Lambda`$ by $`\mathsf{Adv}^{\mathrm{find}}`$. Since the coefficients of Lemma 1 sum to $`c_D`$, the games of section 4 give

```math
p_{\mathrm{real}} \le \big(\sqrt{p^\ast} + c_D\sqrt{\mathsf{Adv}^{\mathrm{find}}}\big)^2 + \mathsf{Adv}^{\mathrm{find}} + \varepsilon_0 .
```

<sup>proof</sup> If the player asks only for ciphertexts that are made, the step with $`\xi`$ comes first. The game is OW-ChCCA of [Pan, Wagner and Zeng, 2023](https://eprint.iacr.org/2023/823) (Definition 3), with coins that open, and with the check in superposition and on honest ciphertexts only, where theirs checks any ciphertext. It follows from IND-CCA at a loss of the count of cells, or of places if coins open one by one, plus a term for a search through the check: a reduction for each cell plants its challenges there, answers the check on them from its challenge secrets, and outputs 1 if the player's pair is a ciphertext of this cell with its challenge secret, while the cell is unexposed. On random secrets only a search finds such a pair. Used directly, it is a further assumption on ML-KEM. Its purpose is to show what the count of cells hides. A guess of a message is hashed with one key and meets only the ciphertexts to that key, while a guess of a key's seed meets all keys, and the price of a search is the larger of these two counts. A guess of the coins is hashed with no key, but must be multiplied out under each key on which it is tried.

## 6. Phases: no depth at all

The double-sided lemma of [Bindel et al., 2019](https://eprint.iacr.org/2019/590) (Lemma 5) places both oracles under one control qubit, with no loss in the depth. Reading the qubit is possible at any time, and in particular a reduction can do so just before an exposure. With many cells, the exposures come in an unknown order, and the run gets cut at each one. Assume that on each branch there are at most $`F`$ times at which exposures happen. The exposures then divide the run into $`F + 1`$ *phases*.

**Theorem K2** (phases). Put $`y = 2\sqrt{(2F+1)N_{\mathrm{pair}}(\mathsf{Adv}^{\text{IND-CCA}}_r + \eta)}`$. Part 2 of Theorem K1 holds with $`y`$ in place of $`2x`$. Also $`p_{\mathrm{real}} \le (\sqrt{p_{\mathrm{table}}} + y)^2 + N_{\mathrm{pair}}(\mathsf{Adv}^{\text{IND-CCA}}_r + \eta) + \varepsilon_0`$.<sup>[Lean](../lean/Adaptive/Tables/Statement/Phases.lean)</sup>

*Proof.* Add a qubit $`\beta`$ in the state $`\lvert + \rangle`$. A cell is *on* in a layer if its secrets are replaced by symbols at $`\beta = 0`$ and left as strings at $`\beta = 1`$. It is *off* if they are left as strings at both values. Exposed secrets are always replaced, and only cells that are on cause stops. With all cells on, the state is $`(\lvert 0 \rangle\psi + \lvert 1 \rangle\psi')/\sqrt{2}`$ for the runs $`\psi`$ on $`O_0`$ and $`\psi'`$ on $`O_1`$ along one history. So $`\beta`$ reads $`\lvert - \rangle`$ at the end with chance $`m = \lVert\psi - \psi' \rVert^2/4`$.

For a phase $`k`$ and $`0 \le j \le N_{\mathrm{pair}}`$, let the game $`(k, j)`$ have all cells on before phase $`k`$, and the first $`j`$ cells off in phase $`k`$. It reads $`\beta`$ at the end of phase $`k`$, before the exposure is answered, or at an earlier stop or end. Let $`m_{k,j}`$ be its chance of $`\lvert - \rangle`$. A phase with all cells off does not touch $`\beta`$, so $`m_{k,N_{\mathrm{pair}}} = m_{k-1,0}`$. Also $`m_{0,0} = 0`$ and $`m_{F+1,0} = m`$. Hence $`m = \sum_{k,j}(m_{k,j-1} - m_{k,j})`$.

The games $`(k, j-1)`$ and $`(k, j)`$ agree on the branches where cell $`j`$ was exposed before phase $`k`$. On the others it stays unexposed until $`\beta`$ is read, so a reduction runs either game with its challenge secrets. It outputs 1 on $`\lvert - \rangle`$, and 0 if cell $`j`$ is exposed before phase $`k`$. With random secrets each game lies within $`\eta`$ of the game in which cell $`j`$ is always off, by the rule Never shown of the quantum lift. There $`\beta`$ is a part of each input, and a stop is a flag in the oracle's answer, so that the game does not read the random secrets. So a term is at most $`2(\mathsf{Adv} + \eta)`$. For $`k = 1`$ the game $`(1, j)`$ has cell $`j`$ always off, and the term is at most $`\mathsf{Adv} + \eta`$. So $`\lVert\psi - \psi'\rVert \le y`$, and section 4 bounds the stops in either game. $`\square`$

Lean proves the theorem over cells of any size, in general and for named inputs, with $`A' = N_{\mathrm{pair}}n\mu`$ in both. There the games $`(k, j)`$ are defined on all keys, equal or not, so the chance of equal secrets stands outside $`y`$. The general form also pays the chance of equal ciphertexts.

**Counting in $`F`$.** An exposure enters $`F`$ exactly when a layer or a counted call lies between it and the most recent exposure that was counted, or the start of the run. Each exposure of this kind must be counted, as a player that uses a secret after one exposure shows.<sup>[Lean](../lean/Adaptive/Tables/Witness/Phases.lean "Adaptive.Tables.Witness.CutNeeded")</sup> Parties corrupt from the outset are not counted, and simultaneous corruptions count as one. Every disclosure counts, as do corruptions in committees of other keys, unless their cells are handled separately. With $`F = 0`$ the theorem reduces to the static step in root form. For $`D = 2^{32}`$, the factor of phases on the advantage is the smaller one up to $`F = 62`$ for secrecy claims ($`4(2F+1)`$ versus $`4c_D^2`$) and up to $`F = 15`$ for forgeries ($`4(2F+1) + 1`$ versus $`c_D^2 + 1`$). It also multiplies $`\eta`$. So for inputs that are not named both counts need an advantage of $`8\eta`$ or more, and at an advantage of $`\eta`$ they fall to about 43 and 10. Against the form of Theorem K1 for named inputs they need $`2^7\eta`$, and fall to 31 and 7.<sup>[computed](../code/calc/security/adaptive-quantum-kem.py)</sup> [The step with the qubit](../lean/Quantum/Phases/Statement.lean) holds for any two oracles that agree outside a set, with each run cut at its first classical call in that set. It is tight: [one query on eight points](../lean/Quantum/Phases/Witness.lean) attains equality.

## 7. Majority Moulin, recomputed

In majority Moulin each input under a KEM secret has one key field and holds the ciphertext of that secret. The indices in the input say which of its two ciphertexts that is. So $`\nu = 1`$ and inputs are named. The static term for repeated ciphertexts counts across keys. Take $`\kappa = 256`$, $`\mathrm{Kem} = N_{\mathrm{pair}}\mathsf{Adv}^{\text{IND-CCA}}_r`$, and $`A`$, $`E`$ as in Theorem K1.

**Theorem 2′.** In the setting of [Theorem 2](adaptive-moulin-majority.md#1-the-game-and-the-theorems), a claim that fails with chance $`x_0`$ over ideal pairwise keys fails on bytes, against quantum queries in $`D`$ layers, with chance at most

```math
\big(\sqrt{x_0 + \mathrm{Col}} + X + c_D\sqrt{\mathrm{Kem}} + 4\sqrt{DA}\big)^2 + \mathrm{Kem} + E .
```

The term for failed or repeated ciphertexts is read over all $`N_{\mathrm{pair}}r`$ places.<sup>proof</sup> *Proof.* Part 1 of Theorem K1, with $`\varepsilon_0`$ inside $`\mathrm{Col}`$. The model takes fresh coins for ML-KEM, and no later step reads a ciphertext but as a public string. The steps for 64-byte keys, tags and collisions then run against $`\mathcal{A}^\ast`$, which has the same queries. $`\square`$

The specification draws these coins through $`\mathsf{PRF}`$ under a party's own seeds. [Theorem 2″](adaptive-quantum-kem-draws.md#3-majority-moulin-with-the-draws-of-its-specification) adds this step, at a root term whose square is under $`2^{-229}`$ and a term under $`2^{-190}`$ beside the bound (at the counts given there, with $`Q, n \le 2^{180}`$ and $`D \le 2^{32}`$), if the hosts that run the parties use fresh strings of 64 bytes and labels of their own, as its rule (Dr) asks.

Table 3 prices the term by Grover's search for the 32-byte message of a ciphertext, at $`4DQ2^{-256}`$ for each target. At this depth the lattice estimate of [the margins](../security/margins.md#five-cost-models) lies 2.5 bits lower. It leads below $`D = 2^{29.5}`$ and for classical queries. The columns differ in the lemma and in what they count as targets.

| Setting | Lemma N0-Q | Theorem 2′ | K1, ciphertexts made | phases | find game | static advantage |
|-|-|-|-|-|-|-|
| 17 of 25, one key run | $`-50.8`$ | $`-77.7`$ | $`-77.7`$ | $`-77.7`$ | $`-82.4`$ | $`-89.4`$ |
| two committees of 128, $`2^{23}`$ key runs | $`-21.0`$ | $`-48.0`$ | $`-48.0`$ | $`-44.4`$ | $`-56.0`$ | $`-63.0`$ |
| $`2^{20}`$ keys, $`2^8`$ senders to a key, $`2^{23}`$ key runs | $`-9.0`$ | $`-36.0`$ | $`-48.0`$ | | $`-56.0`$ | $`-63.0`$ |
| changing committees, 25 parties, $`2^{41}`$ runs | $`-9.8`$ | $`-36.8`$ | $`-36.8`$ | | $`-41.4`$ | $`-48.4`$ |

**Table 3.** $`\log_2`$ of the ML-KEM term at $`Q = 2^{128}`$, $`D = 2^{32}`$ and $`n \le Q`$. A count of runs counts whole sessions. It is the cap $`r`$ in the first three rows, and the last row has $`600 \cdot 2^{41}`$ places. The targets are the $`N_{\mathrm{pair}}r`$ places, or the ciphertexts made ($`2^{39}`$ in the middle rows, after the step with $`\xi`$ of section 5, where $`\xi \le 2^{129} \cdot 2^{39} \cdot 2^{-256} = 2^{-88}`$, and $`\xi \lt 2^{-76}`$ in all rows, far below the entries). In the last two columns they are the ciphertexts to one key, or the keys if these are more. Phases take $`F = 8`$, and $`F = 191`$ where the other key's committee may fall whole. The last row takes each place as a cell, and [the theorem for that form](adaptive-moulin-majority-ahead.md#13-the-theorems) groups them by pairs.<sup>[estimated](../code/calc/security/adaptive-quantum-kem.py)</sup>

The prices in Table 3 are those of a generic search, and those in Table 4 add the lattice estimate of the margins file. The columns for ciphertexts made and for the find game rest on how such a search splits its work, and no theorem gives them from single-challenge IND-CCA.

Under Theorem 2′ the term lies between $`2^{-78}`$ and $`2^{-36}`$, where under Lemma N0-Q it lies between $`2^{-51}`$ and $`2^{-9}`$. By Theorem 2′ the four rows are void from $`2^{206}`$, $`2^{176}`$, $`2^{164}`$ and $`2^{165}`$ queries, where Lemma N0-Q leaves the last three void from $`2^{149}`$, $`2^{137}`$ and $`2^{138}`$. Of the 15 bits between $`2^{-48}`$ and the static $`2^{-63}`$, seven are the constant $`c_D^2`$ ($`c_D = 11.3`$ at $`D = 2^{32}`$) and eight are the count of keys, which a classical adaptive proof also pays.

[The margins file](../security/margins.md) gives ML-KEM-1024 a reserve over ML-DSA-65 of 52.4 bits at circuit depth $`2^{40}`$ and 31.1 bits at $`2^{64}`$, with $`D = 2^{30}`$ and $`2^{54}`$. A term $`(\sqrt{x_0} + \sqrt{y})^2`$ is at most $`(1 + a)x_0 + (1 + 1/a)y`$ for each $`a \gt 0`$, so a root term is priced as the linear term $`y`$, up to one bit on the sum $`x_0 + y`$. Table 4 gives the number of ciphertexts at which $`y`$ reaches the level of the stock key.

| Circuit depth | Lemma N0-Q | Theorem K1, one side | both sides | static hybrid |
|-|-|-|-|-|
| $`2^{40}`$ | 20.4 | 45.6 | 43.4 | 52.4 |
| $`2^{64}`$ | none | 22.7 | 20.6 | 31.1 |

**Table 4.** $`\log_2`$ of the ciphertexts that the reserve bears, against one key and one challenge.<sup>[estimated](../code/calc/security/adaptive-quantum-kem.py)</sup>

Another application is [Varve](adaptive-seed.md), whose claim is about secrecy. The term $`2\sqrt{(D+1)N_{ct}\mathsf{Adv}}`$ is replaced by $`2c_D\sqrt{N_{ct}\mathsf{Adv}}`$, smaller by 12.5 bits at $`D = 2^{32}`$, and the search term that accompanies it is at most double the old one.

## How the Lean model differs

The Lean code contains proofs of Lemma 1 for chances of events, going through the step with real passes of section 2, and of Lemma 2 for chances of finds and of stops. Its proofs of Theorems K1 and K2 are for cells of any size, in general and for named inputs. Any difference between the Lean statements and those above is noted where the theorem in question is stated. In section 1, the notes for Theorem K1 concern the case $`r = 1`$, the forms for cells of any size, the families in part 1 and the place of equal secrets. For [Theorem K2](../lean/Adaptive/Tables/Statement/Phases.lean), section 6 notes the games defined on all keys. In all these forms the hashes inside the KEM are fixed functions, all keys and ciphertexts are drawn at the start, and the comparisons with secrets and the private table of a reduction have no price.

[The script](../code/calc/security/adaptive-quantum-kem.py) puts Lemma 1 and its elementary form to the test on random runs, Lemma 2 on Grover's search, and the telescope of Theorem K2 on random runs. On the bounds $`A`$, $`A'`$ and $`E`$ for named inputs it tests one example, for $`\mu'`$, and nothing more. The readings of section 5 and Theorem 2′ are proved in prose.

## Credit

The weak tests contain the semi-classical one-way-to-hiding lemma of [Ambainis, Hamburg and Unruh, 2019](https://eprint.iacr.org/2018/904) as a special case: its full puncture is the test at $`w = 0`$, and Lemma 1 at $`J = 0`$ gives back its bound. The proof of Theorem K2 goes through the double-sided lemma of [Bindel et al., 2019](https://eprint.iacr.org/2019/590), whose control qubit runs both oracles simultaneously without adding depth and thereby lets the run be cut at each exposure. Section 5 plants its sets with the sampler of [Bellare, Riepel, Tessaro and Zhang, 2024](https://eprint.iacr.org/2024/1258) (Theorem 3.3). The find game is the OW-ChCCA game of [Pan, Wagner and Zeng, 2023](https://eprint.iacr.org/2023/823) (Definition 3), equipped with coins that open and a check in superposition on honest ciphertexts.
