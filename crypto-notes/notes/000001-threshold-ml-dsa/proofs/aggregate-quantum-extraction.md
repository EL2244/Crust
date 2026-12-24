# Extraction from a quantum prover

Here we prove Lemma 9 of [the main proof](aggregate.md#appendix-b-extraction-from-a-quantum-prover). The lemma bounds by $`\Psi^2`$ the probability that a quantum prover against flat or two-layer Moraine makes the check accept while extraction from the measured database fails. The prover may mix classical calls with calls in superposition; the hash is a uniform function with no inverse. Costs are measured by the number of slots $`Q`$, of layers $`d'`$ and of classical calls $`Q_c`$, including those made by the check. Appendix B of the main proof uses the bound of Theorem 1. Theorem 7, the version for the inner proof, jointly bounds the three events of Lemma 5 there, assuming an ideal inner hash.

The argument follows a potential defined on bad databases. A database counts as bad when two of its cells clash, or when a chain of rounds in it ends doom while extraction fails. Across all layers of slots, the square root of the potential grows by at most $`(\phi + b) \mathsf{amp}(\kappa) + a \cdot \mathsf{amp}(0)`$. A classical call adds a probability to the potential itself, since recording a cell reduces the weight of the databases that require that cell. The weight on bad databases is bounded by the potential, which never exceeds $`\Psi^2`$ during the run.

We use the notation and terms of Appendices [A](aggregate.md#appendix-a-extraction-from-a-compiled-proof) and [B](aggregate.md#appendix-b-extraction-from-a-quantum-prover) of the main proof, which should be read beforehand. The general statement, for proofs whose hash inputs name their positions, is in [note 000012](../../000012-pq-zcash/12-quantum-proofs.md#reading-queries-costs-a-square); this file proves the instance for Moraine on its own.

## 1. Model and claim

**Cells.** A *cell* is an input of $`H_{\mathrm{out}}`$. Its value $`u`$ lies in a group of $`M`$ strings of bits under XOR, and holds all blocks that a check can read. A call on one block is a call on the cell whose answer register is uniform on the other blocks. The *key* of a tree cell is its digest, and that of a round cell or a string $`\mathsf{cm}`$ has 512 bits. A uniform value gives a fixed key with chance at most $`\sigma_p`$, which is $`\epsilon_0^2`$ or $`2^{-512} \le \epsilon_0^2`$ by the cell's label $`p`$. By the first rule of Appendix A a cell holds at most one pointer to each label and none to its own. At most two of its pointers are digests, and at most one is not: the key of the round before or, in round 0, the identifier.

In each system one round commits a tree, and a node points to the two places under it. By the third rule the check's log holds the call whose key is the pointer of round 0. The statement's hash inside labels may be any string here. It parts trees and rounds into classes. A tree that round 0 commits may carry in its label another string that $`\mathsf{m}_0`$ holds. So does tree 0 of [the registered flat form](../specs/moraine-flat.md#8-the-registered-form), under the list's name: there the name is the pointer of round 0, $`\mathsf{cm}`$ is the call on the keys' hashes, and the calls of registration count as the check's. The relation and doom take their keys from the rows of tree 0, and $`\mathsf{Ext}`$ counts as failing only if these rows, as read, encode a table of keys as registration does, since [the round errors](aggregate-rounds.md#13-the-flat-forms-with-scalar-folds) need an exact codeword. The call on the header has the label of $`\mathsf{cm}`$ too, and cells of this label hold no pointer. So with no clash the check's header, with count, labels, name and root, is that of registration, whose tree is in the log. The check's chain then reads these rows, and the test passes. Other inputs, such as the call that gives the statement's hash, have no label and only count as cells.

**Programs.** One program holds all parties and the check. It measures and transforms its own registers, makes classical calls, and runs *layers* of $`k`$ slots $`\lvert x, z \rangle \mapsto \lvert x, z \oplus H_{\mathrm{out}}(x) \rangle`$. Widths may follow measured outcomes. Each branch has at most $`Q`$ slots, $`d'`$ layers and $`Q_c \ge 1`$ classical calls.

**The database.** Hold the function in uniform superposition, with one register for each cell, as in [Zhandry, 2019](https://eprint.iacr.org/2018/276). A classical call measures its cell, which is *recorded* from then on in the log. Add a symbol $`\bot`$ to each register, and let $`\lvert + \rangle`$ be the uniform state on values. The *turn* $`C_t`$ rotates $`\lvert + \rangle`$ to $`\cos t \lvert + \rangle + \sin t \lvert \bot \rangle`$ in the plane of these two states, and fixes all else, as in [the quantum lift](quantum-lift.md#54-databases-by-quarter-turns-and-collisions). We view recorded cells at the angle 0 and the others at $`\pi/2`$, and write $`\psi(D)`$ for the part of the state at the database $`D`$, a partial map from cells to values. The view acts on the function's registers alone, so the program's outcomes keep their distribution. The *measured database* is a measurement in this view after the last call. It holds the log. $`E[j \mapsto u]`$ adds the cell $`j`$ to a database $`E`$ that lacks it, and *measure* is the share of the values $`u`$.

**Theorem 1** (Lemma 9). For all $`a, b \gt 0`$, with chance at most $`\Psi^2`$ two cells of the measured database share label and key, or the check accepts while $`\mathsf{Ext}`$ fails on that database.<sup>proof; Lean: [the bound on bad databases](../lean/Aggregate/Outer/Statement/Chains.lean#L254 "Aggregate.Iop.Chains.ObLift"), [the check](../lean/Aggregate/Outer/Statement/Compile.lean#L81 "Aggregate.Outer.Compile")</sup>

The view is a product over cells, and measuring the registers of some cells at the start commutes with all steps. So a reduction holds the superposition only for the cells under the numbers of the trees that round 0 commits, in all classes, and a uniform function answers the rest. With no clash $`\mathsf{Ext}`$ reads the same cells in this part and the log as in the whole database, and a clash lies inside the bound. [The reductions](aggregate-quantum.md#3-ideal-runs) take this cut.

## 2. Bad databases

A database has a *clash* if two of its cells share label and key. A *chain* is a list of round cells $`0, \dots, i`$ of one class and system, with $`i \lt \rho'`$, in which each cell holds the key of the value of the one before. It *reads* its own cells and, by descent, each cell of the right length whose key a read cell holds as its pointer to that label. $`\mathsf{Rd}_D(\mathsf{ch})`$ is the set of read cells. Its *prefix* is $`\mathsf{m}_0, \dots, \mathsf{m}_i`$ with the coins of the rounds before $`i`$, and with the arrays and the keys of $`\mathsf{cm}`$ read from $`D`$. A chain is *bad* in $`D`$ if it reads a string $`\mathsf{cm}`$, its prefix is doomed, $`\mathsf{Ext}`$ fails on it, and the value of its last cell ends doom and passes the round's test. $`\mathcal{P}`$ holds the databases with a clash or a bad chain.

**Lemma 2.** Let $`D`$ and $`E`$ have no clash, and let $`E`$ lack the cell $`j`$.<sup>proof</sup>

1. A round cell ends at most one chain. A chain reads at most one cell of each label, so at most $`\nu_1`$ cells.
2. If a chain does not read $`j`$ in $`D`$, it reads the same cells in $`D`$ without $`j`$, and is bad in both or in neither.
3. The key of each read cell but the last is a pointer in another read cell.
4. The $`u`$ for which $`E[j \mapsto u]`$ has no clash and a bad chain that ends at $`j`$ have measure at most $`\kappa`$.
5. Let a chain be bad in $`E`$. The $`u`$ for which $`E[j \mapsto u]`$ has no clash and the chain reads $`j`$ have measure at most $`\epsilon_0^2`$.
6. If the check accepts on the log, $`D`$ holds the log and $`\mathsf{Ext}`$ fails on $`D`$, then $`D`$ has a bad chain.

*Proof.*

1. With no clash a pointer resolves at most once. Go back along the chain, and down each tree: only the parent's place, or the round that commits the tree, points to a place.
2. Removing a cell resolves no new pointer, and being bad depends on the read cells and their values alone.
3. This is the definition.
4. By (1), $`E`$ and the input $`j`$ fix the chain and all arrays, those of the last message too, since a round cell resolves no pointer of a tree. Property 4 of Appendix A gives $`\kappa`$.
5. The chain lies in $`E`$, so $`j`$ is none of its cells. It reads a string $`\mathsf{cm}`$ in $`E`$, so a second one would clash, and so would a second round cell under a pointer of the chain. So $`j`$ is a tree cell. The descent to its parent passes other labels only, so $`E`$, the chain and the label of $`j`$ fix the digest that $`u`$ must give.
6. By the third rule of Appendix A the check's rounds are a chain, which reads the string $`\mathsf{cm}`$ in the log, and each row that it hashed is the row read from $`D`$. So the full transcript with these arrays is accepted and not doomed. Its first message is doomed and messages keep doom, so some round ends doom, and the chain up to it is bad. $`\square`$

Hence, for Theorem 1, it suffices to show that the measured database lies in $`\mathcal{P}`$ with probability at most $`\Psi^2`$.

## 3. Heights and the potential

Put $`\eta = Q_c \lambda_1 + \nu_1 Q \epsilon_0^2`$, and let $`Y_1 = \sqrt{Q_c \eta}`$, $`Y_2 = \epsilon_0 \sqrt{Q_c Q}`$ and $`Y_3 = \epsilon_0 Q_c / \sqrt{2}`$ be the three terms of $`Y`$. Put $`b_i = b Y_i / Y`$. When a cell $`j`$ of label $`p`$ is recorded, it gets the weight $`\tau_j = b_1 (\varsigma_j + Q \epsilon_0^2) / \eta`$, where $`\varsigma_j`$ is $`\sigma_p`$ times the count of cells recorded earlier that point to $`p`$. The *height* of $`D \in \mathcal{P}`$ depends on the log.

- With no clash, $`\mathsf{ht}(D)`$ is the most, over bad chains, of the sum of $`\tau_c`$ over the recorded read cells but the last, plus $`a`$ if the last is recorded. A chain with this value *attains* the height.
- With a clash, $`\mathsf{ht}(D)`$ is $`a + b_1`$, plus $`b_2`$ if some clashing pair has a recorded cell, plus $`b_3`$ if some pair has two.

The weights of one chain sum to at most $`b_1`$. Its cells have distinct labels, so each of at most $`Q_c`$ recorded cells adds at most $`\lambda_1 = 2\epsilon_0^2 + 2^{-512}`$ to the sum of the $`\varsigma_c`$, and there are at most $`\nu_1`$ terms. So $`0 \le \mathsf{ht} \le a + b`$, and a clash stands at least as high as any database with none. Put $`\omega = \phi - \mathsf{ht}`$ on $`\mathcal{P}`$ and $`\omega = 0`$ elsewhere, and $`\Phi = \sum_D \omega(D) \lVert \psi(D) \rVert^2`$. On $`\mathcal{P}`$ we have $`1 \le \omega \le \phi`$, so $`\Phi`$ bounds the weight on $`\mathcal{P}`$. With the *levels* $`L_t = \lbrace D \in \mathcal{P} : \mathsf{ht}(D) \ge t \rbrace`$,

```math
\omega = \phi \cdot 1_{L_0} - \int_0^{a+b} 1_{L_t} \, dt .
```

Let $`j`$ be unrecorded and $`D = E[j \mapsto u]`$. The edge from $`E`$ to $`D`$ *rises* if $`D \in \mathcal{P}`$, and $`E \notin \mathcal{P}`$ or $`\mathsf{ht}(E) \lt \mathsf{ht}(D)`$.

**Lemma 3** (edges).<sup>proof</sup> (a) On a rising edge, each chain that attains the height of $`D`$ reads $`j`$, or $`D`$ has a clash and each pair with the most recorded cells holds $`j`$. (b) For $`E \in \mathcal{P}`$ there is a set $`\mathsf{Rm}(E, j)`$ of measure at most $`\epsilon_0^2`$, outside which $`D \in \mathcal{P}`$ and $`\mathsf{ht}(D) \ge \mathsf{ht}(E)`$.

*Proof.* (a) Otherwise that chain or pair stands in $`E`$ with the same value, by Lemma 2(2). (b) A clash stays, with its pairs. If $`E`$ has none, take an attaining chain and the set of Lemma 2(5). Outside it $`D`$ has a clash, or the chain does not read $`j`$ and keeps its value. $`\square`$

For $`\kappa' \in \lbrace \kappa, 0 \rbrace`$ put $`\gamma(\kappa') = \sqrt{\kappa'} + \sqrt{(Q + Q_c) 2^{-512}}`$ and $`g_s(\kappa')^2 = \gamma(\kappa')^2 + \lambda_2 s`$.

**Lemma 4** (edges into a level).<sup>proof</sup> Take the edges with $`E \notin L_t`$ and $`D \in L_t`$, where $`D`$ has at most $`s \le Q + Q_c`$ cells. For all $`x, y \ge 0`$ the sum of $`x(E, j) y(D) / \sqrt{M}`$ over them is at most $`g_s(\kappa') \lVert x \rVert \lVert y \rVert`$, with $`\kappa' = \kappa`$ for $`t \le b`$ and $`\kappa' = 0`$ for $`t \gt b`$.

*Proof.* Give each edge a weight $`v \gt 0`$, such that $`1/(Mv)`$ sums to at most 1 over the edges from one $`(E, j)`$, and $`v`$ to at most $`\bar{v}`$ over the edges into one $`D`$. Cauchy-Schwarz on $`x/\sqrt{Mv}`$ and $`y \sqrt{v}`$ then gives the factor $`\sqrt{\bar{v}}`$. All these edges rise.

For each $`D`$ with no clash fix an attaining chain, which reads $`j`$. Let $`N_p`$ count the cells of $`E`$ that point to the label $`p`$ of $`j`$, and fix $`\theta \gt 1`$. Take $`v = \kappa \theta / (\theta - 1)`$ if $`j`$ is the chain's last cell, $`v = \theta N_p 2^{-512}`$ if it is an earlier round cell, and $`v = N_p \sigma_p`$ otherwise. By Lemma 2(4) and (3) the values have measure at most $`\kappa`$ in the first case and $`N_p \sigma_p`$ in the others, so the first sum is at most $`(\theta - 1)/\theta + 1/\theta`$ at a round cell and 1 elsewhere. The cells $`j`$ under one $`D`$ have distinct labels. Counted by the cells that point, the second sum is at most $`\kappa \theta/(\theta - 1) + \theta s 2^{-512} + \lambda_1 s`$, and the best $`\theta`$ gives $`\gamma(\kappa)^2 + \lambda_1 s`$. For $`t \gt b`$ the chain's last cell is recorded and is not $`j`$, so $`\kappa`$ leaves.

For each $`D`$ with a clash fix a pair as in Lemma 3(a). It leaves two cells $`j`$, each with values of measure at most $`s \epsilon_0^2 = v`$, so $`\bar{v} = 2 s \epsilon_0^2`$. The two kinds of $`D`$ are disjoint, so the squares of the factors add, and $`\lambda_2 = \lambda_1 + 2 \epsilon_0^2`$. $`\square`$

## 4. A layer

Split the state on functions at an unrecorded cell $`c`$ into its part on $`\lvert + \rangle`$ and the rest, with squared norms $`\mathsf{flat}_c`$ and $`\mathsf{rough}_c`$. At the angle $`t`$ the cell has weight $`\sin^2 t \cdot \mathsf{flat}_c`$ on $`\bot`$, whatever the angles of the other cells. Let $`K`$ be the sum of $`\mathsf{rough}_c`$ over unrecorded cells, plus $`\lVert \psi \rVert^2`$ times the count of slots that are left.

**Lemma 5.** After $`n`$ slots, each database in the state has at most $`n`$ unrecorded cells. A layer of $`k`$ further slots does not raise $`K`$, and it raises $`\sqrt{\Phi}`$ by at most $`\lVert \psi \rVert`$ times<sup>proof</sup>

```math
(\phi + b) \left( g_s(\kappa) \sqrt{2k} + \pi \epsilon_0 k \right) + a \left( g_s(0) \sqrt{2k} + \pi \epsilon_0 k \right), \qquad s = Q_c + n + k .
```

*Proof.* Take the Fourier basis on the answer registers. A *sector* fixes the slots' inputs and Fourier values, and there the layer multiplies by a character $`\chi_j`$ of each cell's value. Let $`\mathcal{T}`$ hold the unrecorded cells with $`\chi_j \ne 1`$, at most $`k`$. In our view the layer turns the cells of $`\mathcal{T}`$ from $`\pi/2`$ to 0, multiplies each database by a phase, and turns them back. A turn changes cells of $`\mathcal{T}`$ alone, and a classical call fills no unrecorded cell, which gives the first claim and the size $`s`$. Cells outside $`\mathcal{T}`$ keep $`\mathsf{rough}_c`$, and each cell of $`\mathcal{T}`$ has at most the sector's weight, so $`K`$ does not rise.

The generator of a turn is antisymmetric, with entries $`\pm 1/\sqrt{M}`$ on the edges $`(E, j, u)`$ with $`j \in \mathcal{T}`$. So the weight on a level $`L`$ moves at a rate of at most $`2 \sum \lVert \psi(E) \rVert \lVert \psi(D) \rVert / \sqrt{M}`$, over the edges with one end in $`L`$. Let $`w_L`$ be this weight, and $`\beta(t)`$ the sum over $`j \in \mathcal{T}`$ of the weights on $`\bot`$. Edges with $`D \in L`$ give at most $`2 g \sqrt{\beta w_L}`$ by Lemma 4. Edges with $`E \in L`$ have $`u \in \mathsf{Rm}(E, j)`$, and each $`D`$ has at most $`k`$ of them, so Cauchy-Schwarz gives $`2 \sqrt{k \epsilon_0^2 w_L} \sqrt{k} \lVert \psi \rVert`$. Now $`w_L \le \Phi`$. In the formula for $`\omega`$, the level $`L_0`$ counts $`\phi`$ times, the levels up to $`b`$ have length $`b`$, and the others length $`a`$. Sum over sectors by Cauchy-Schwarz. Then $`\sqrt{\Phi}`$ moves at a rate of at most $`G \sqrt{\beta} + (\phi + b + a) \epsilon_0 k \lVert \psi \rVert`$, with $`G = (\phi + b) g_s(\kappa) + a g_s(0)`$.

Both turns last $`\pi/2`$, and $`\sin t`$ integrates to 1 on each. So the first term adds $`G (\sqrt{F} + \sqrt{F'})`$, where $`F`$ and $`F'`$ sum $`\mathsf{flat}_j`$ over $`\mathcal{T}`$ before and after the phase. The states $`\lvert + \rangle`$ and $`\chi_j \lvert + \rangle`$ are orthogonal, so $`F + F' \le k \lVert \psi \rVert^2`$ and the roots add to at most $`\sqrt{2k} \lVert \psi \rVert`$. $`\square`$

*All layers.* Let the widths be $`k_1, k_2, \dots`$ with partial sums $`n_i`$. Then $`2 k_i g_{s_i}^2 = x_i + \lambda_2 k_i^2`$ with $`x_i = 2 k_i (\gamma^2 + \lambda_2 Q_c) + \lambda_2 (n_i^2 - n_{i-1}^2)`$. The $`x_i`$ sum to at most $`2 Q \Xi`$, so their roots sum to at most $`\sqrt{2 d' Q \Xi}`$. The rest sums to $`Q (\sqrt{\lambda_2} + \pi \epsilon_0)`$. So any sequence of widths within the caps gains at most $`(\phi + b) \mathsf{amp}(\kappa) + a \cdot \mathsf{amp}(0)`$.

## 5. A classical call

**Lemma 6.** Let a call record the cell $`j`$ when $`i`$ cells are recorded, and put $`\xi^2 = \mathsf{rough}_j`$. Summed over the outcomes, $`K`$ drops by $`\xi^2`$, and the new potential is at most $`(\sqrt{\Phi + c_i \lVert \psi \rVert^2} + \phi \epsilon_0 \xi)^2`$, where<sup>proof</sup>

```math
c_i = \frac{\phi (1 + b) \kappa}{a} + \phi^2 \left( \frac{\eta}{b_1} + \frac{Q \epsilon_0^2}{b_2} + \frac{i \epsilon_0^2}{b_3} \right) + \phi \epsilon_0^2 .
```

*Proof.* The measurement commutes with the splits at other cells, and $`j`$ leaves the sum in $`K`$. Fix a basis state of the program and the database $`E`$ on the other cells. Write the amplitudes on the values of $`j`$ as $`f_u = m + \xi_u`$ with $`\sum_u \xi_u = 0`$. Before the call the view has $`\sqrt{M} m`$ on $`\bot`$ and $`\xi_u`$ on $`u`$, and after it $`f_u`$ on $`u`$. Let $`o = \omega(E)`$, and let $`p_u`$ and $`p'_u`$ be $`\omega(E[j \mapsto u]) - o`$ under the old and the new log. Recording lowers no height, so $`p'_u \le p_u`$. Since $`\sum \lvert f_u \rvert^2 = M \lvert m \rvert^2 + \sum \lvert \xi_u \rvert^2`$, the potential changes by the sum over $`u`$ of $`p'_u \lvert f_u \rvert^2 - p_u \lvert \xi_u \rvert^2`$.

*The edge rises.* Then recording lifts the height by some $`\tau`$, on values of the measure in the table. In the last two rows no pair of recorded cells clashes, and in the third no clashing pair has a recorded cell, since such a pair would lie in $`E`$ and the edge would not rise.

| $`j`$ is | $`\tau`$ | Measure, at most |
|-|-|-|
| the last cell of an attaining chain | $`a`$ | $`\kappa`$ |
| another cell that it reads | $`\tau_j`$ | $`\varsigma_j + Q \epsilon_0^2`$, from recorded and unrecorded cells that point to its label |
| in a clash with unrecorded cells only | $`b_2`$ | $`Q \epsilon_0^2`$ |
| in a clash with a recorded cell | $`b_3`$ | $`i \epsilon_0^2`$ |

So $`-\phi \le p'_u \le p_u - \tau`$ and $`p_u \le \phi`$, while $`\lvert f_u \rvert`$ and $`\lvert \xi_u \rvert`$ differ by at most $`\lvert m \rvert`$. For $`p = p_u \gt \tau`$ the term is at most the maximum over $`y`$ of $`(p - \tau)(y + \lvert m \rvert)^2 - p y^2`$, which is $`p (p - \tau) \lvert m \rvert^2 / \tau`$. For $`p \lt 0`$ it is at most the maximum of $`(p - \tau) y^2 - p (y + \lvert m \rvert)^2`$, which has the same value, and there $`\tau - p \le \phi`$. Between these it is not positive. So the term is at most $`\phi (\phi - \tau) \lvert m \rvert^2 / \tau`$. With $`\phi - a = 1 + b`$ and the measures, these terms add to the first two parts of $`c_i`$ times $`M \lvert m \rvert^2`$. (For $`Q = 0`$ the third row is empty, and its part of $`c_i`$ is left out.)

*The edge does not rise, $`E \in \mathcal{P}`$ and $`u \in \mathsf{Rm}(E, j)`$.* The term is at most $`p_u (\lvert f_u \rvert^2 - \lvert \xi_u \rvert^2) \le \phi \lvert m \rvert^2 + 2 \phi \lvert m \rvert \lvert \xi_u \rvert`$. Over a set of measure $`\epsilon_0^2`$, and with $`o \ge 1`$, these add to at most $`\phi \epsilon_0^2 M \lvert m \rvert^2 + 2 \phi \epsilon_0 \sqrt{o M} \lvert m \rvert \lVert \xi \rVert`$.

*Otherwise* $`p_u = 0`$ by Lemma 3(b), and the term is not positive.

Sum over $`E`$ and the basis states. The values $`o M \lvert m \rvert^2`$ sum to at most $`\Phi`$, so Cauchy-Schwarz bounds the change by $`c_i \lVert \psi \rVert^2 + 2 \phi \epsilon_0 \xi \sqrt{\Phi}`$. $`\square`$

*All calls.* We have $`Q_c \eta / b_1 = Y_1 Y / b`$, $`Q_c Q \epsilon_0^2 / b_2 = Y_2 Y / b`$, and the sum of $`i \epsilon_0^2 / b_3`$ over $`i \lt Q_c`$ is $`Y_3 Y / b - Q_c \epsilon_0^2 / (2 b_3)`$. From $`\eta \ge 2 Q_c \epsilon_0^2`$ follows $`Y_1 \ge 2 Y_3`$, so $`2 b_3 \le 2b/3 \le \phi`$, and the negative part covers the last term of each $`c_i`$. So the $`c_i`$ sum to at most $`\phi (1 + b) Q_c \kappa / a + \phi^2 Y^2 / b`$.

## 6. Proof of Theorem 1

Take a node of the tree of outcomes, with the state $`\psi`$ and $`r`$ classical calls left. Let $`G_{\mathrm{left}}`$ be the most that the bounds of Lemma 5 sum to on widths within the caps that are left, and $`c_{\mathrm{left}}`$ the sum of the next $`r`$ charges $`c_i`$. We claim that the final weight on $`\mathcal{P}`$ below the node is at most the square of

```math
G_{\mathrm{left}} \lVert \psi \rVert + \phi \epsilon_0 \sqrt{r K} + \sqrt{\Phi + c_{\mathrm{left}} \lVert \psi \rVert^2} .
```

At an end of the tree this holds since $`\Phi`$ bounds the weight. Go up the tree. At a step on the program's own registers $`\lVert \psi \rVert^2`$, $`K`$ and $`\Phi`$ add over the outcomes, and Minkowski's inequality joins the children. At a layer, a gain in $`\sqrt{\Phi}`$ bounds the gain in the third term, and $`G_{\mathrm{left}}`$ pays it. A repeated classical call changes nothing. At a first call Minkowski's inequality joins the values, Lemma 6 moves $`c_i`$ from $`c_{\mathrm{left}}`$ into the potential, and $`\xi + \sqrt{(r - 1)(K - \xi^2)} \le \sqrt{r K}`$. At the root the database is empty, so $`\Phi = 0`$, $`K = Q`$ and $`r = Q_c`$. The sums of sections 4 and 5 give $`\Psi`$. $`\square`$

## 7. Labels with no place

Let $`H_{\mathrm{in}}`$ be a uniform function on the inputs of [Lemma 6 of the main proof](aggregate.md#6-what-the-inner-game-asks). One program as in section 1 holds $`\mathcal{Z}`$ and the challenger of that lemma. $`Q`$, $`d'`$ and $`Q_c`$ count calls of $`H_{\mathrm{in}}`$, and the challenger's calls (registration's trees, each $`\mathsf{mh}_i`$, path, fold and native verifier) are classical and among the $`Q_c`$. Labels name a domain, all round cells share one, and keys of rounds have 507 bits. As in that lemma the keys of the proof systems are fixed strings that differ, so a first message names its system. Read along its chain, a round's message holds at most 160 digests of trees, beside the $`\mathsf{mh}_i`$ of a first message, and a node has fewer children.

A chain is an inner proof with one list of messages, or a fold with at most four lists and no tree. A bad chain must read a list of admitted length under each $`\mathsf{mh}_i`$. For an inner proof this length is the weight of the bitmap, and the chain must read the whole tree under the commitment to the keys, whose rows encode a table of keys as registration does. These are tests on read cells that call no oracle. Doom is that of Theorems [3](aggregate-rounds.md#9-the-inner-proof) and [2](aggregate-rounds.md#8-the-fold-of-claims) on round errors. $`\mathsf{Ext}`$ fails if no table in the decoding list of the slots' commitment is good, or if a claim that the fold absorbs is false on the lists read.

**Theorem 7.** Let the constraint systems mean what the specification says. For all $`a, b \gt 0`$, the three events of Lemma 5 of the main proof have chance at most $`\Psi^2`$ together, with the values that Appendix B gives for the inner proof.<sup>proof; [Lean](../lean/Aggregate/Built/Statement.lean#L388 "Aggregate.Built.IdealHash") for a clash or an accepted false run in the log</sup>

*Proof.* Each event puts each database $`D`$ that holds the log into $`\mathcal{P}`$. The first is a clash in the log. Let $`D`$ have no clash. In the second event the log holds the fold's chain and lists, a claim is false, and the native test of $`\mathsf{acc}`$ passes, which a doomed end fails. In the third the path leads to registration's commitment, whose whole tree is in the log, a false digest leaves no good table whatever $`D`$ reads for the slots, and the native verifier with its six claims accepts. In both some round ends doom, as in Lemma 2(6). One cell may now serve many places, so four counts change.

- *Lemma 2.* A first message differs in form from a later round, so with no clash the cells of a chain differ, and a round cell ends at most one chain. This chain fixes how its message parses, and pointers are read by place. When $`j`$ is a tree cell or a list, $`E`$ fixes these chains. A chain still reads at most $`\nu_1`$ cells, one for each round, place and list. In (5), $`j`$ is first read at one of at most $`n_b`$ places, whose digest $`E`$ fixes. So $`\mathsf{Rm}`$ has measure $`n_b \epsilon_0^2`$.
- *Lemma 4.* Take $`v = \theta s 2^{-507}`$ for an earlier round cell, $`160 s \epsilon_0^2`$ for a tree cell and $`s \epsilon_0^2`$ for a list, since all pointers of a first message that $`E`$ leaves open must be this list's digest. The sum under one $`D`$ is at most $`\kappa \theta/(\theta - 1) + \theta \rho' s 2^{-507} + (160 n_b + 1) s \epsilon_0^2`$. A clash adds $`2 s \epsilon_0^2`$.
- *Weights.* Take $`b_1 = b/2`$, $`b_2 = b_3 = b/4`$ and $`\tau_j = b/(2 \nu_1)`$. The second row of the table has measure at most $`160 (Q + i) \epsilon_0^2`$.
- *Charges.* Beside the term in $`\kappa`$, the $`c_i`$ sum to at most $`(320 \nu_1 + 4) \phi^2 Q_c (Q + Q_c/2) \epsilon_0^2 / b + \phi n_b Q_c \epsilon_0^2`$. This is at most $`\phi^2 Y^2 / b`$, since $`161 (2 \nu_1 + 4)`$ passes the first factor by over $`2 \nu_1`$, and $`\phi \gt b`$. $`\square`$

In Lean, Lemma 2 is [`UniqueStmt`, `StepStmt` and `AcceptStmt`](../lean/Aggregate/Outer/Statement/Cells.lean), the registered form is [`CompileTwo`](../lean/Aggregate/Registered/Statement/Keyed.lean), sections 3 to 6 are the [potential and its steps](../lean/Aggregate/Outer/Proof/Quantum/Defs.lean), and the two choices of constants are [`ob_lift`](../lean/Aggregate/Outer/Proof/Quantum/Root.lean) and [`lift`](../lean/Aggregate/Outer/Proof/Quantum/Whole.lean).

## 8. Limits

Both theorems treat a uniform function on whole inputs, with no inverse, and measure cost in calls and layers. The database lives in [a circuit](quantum-database.md#2-the-theorem), with [the costs that the reductions incur](aggregate-quantum.md#4-three-circuits). The bound takes the largest round error $`\kappa`$ and the shortest digests among all systems accepted by a check under one oracle. Consequently, a single system with a weak round or short digests weakens the bound for all of them. For Theorem 7, the Lean formalisation covers a clash or an accepted false run in the log.

Zhandry introduced the database held in uniform superposition, with one register per cell ([Zhandry, 2019](https://eprint.iacr.org/2018/276)). For the turns between $`\lvert + \rangle`$ and $`\lvert \bot \rangle`$ we follow [the quantum lift](quantum-lift.md#54-databases-by-quarter-turns-and-collisions).
