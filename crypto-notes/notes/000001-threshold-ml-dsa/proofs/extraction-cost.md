# What straight-line extraction costs a circuit

*The result is a lower bound on proofs: if a circuit with fixed wires runs a quantum adversary once and afterwards outputs the inputs behind its shorter digests, it spends gates in every layer on every call that it stores. The argument combines [online extraction](quantum-lift.md#59-online-extraction) with [the method of the margins](../security/margins.md#the-method).*

We bound the cost to a simulator that answers an adversary's hash calls the way a random function would and afterwards outputs the input behind a digest. The simulator is a circuit whose gates act on one or two qubits. It runs the adversary once, as a black box, and responds to the adversary's quantum calls to the hash. If the stored qubits that a layer touches are chosen by the circuit before that layer, it spends no less than nearly a quarter of a gate in each layer for each stored call and each of that call's input bits beyond the digest. If measured outcomes instead select among $`2^v`$ sets of qubits, that figure halves, and an input bit counts only if it is beyond the digest and $`v`$ more bits.

Lemma 1 limits the gates spent in one step. Theorem 1 goes from there to a faithful simulator, and Theorem 2 to one that may lose. Corollary 3 translates the gate counts into bits of margin lost for Moraine's trees and for openings on a ramp.

## 1. Model

Letters are local to this file. An adversary calls a function $`H`$ in *layers*. A layer of width $`k`$ hands over $`k`$ *slots*, each with an input register and an answer register of $`\kappa`$ qubits, and a true oracle adds $`H(x)`$ to each answer, bit by bit. All inputs below share one classical part, which the adversary writes afresh for each call and drops afterwards, and differ in $`n`$ *free* bits. Nothing changes if a layer also shows the classical part. A *simulator* $`\mathcal{B}`$ runs the adversary once, as a black box, and answers its layers and classical messages. It may act on a slot in any way while it holds it. Between layers it holds *stored qubits*, a classical *record* that only grows and takes each message and each measured outcome, and fixed *tables*, such as private random functions and the oracles of its own problem. It may read record and tables at quantum addresses. It may halt, which we read as handing back all slots with no further gate and answering no message. Two premises fix the machine.

- (M1) *Wires.* The record and the tables at the start of a layer, with the registers that it hands over, fix a list of at most $`2^v`$ sets. The set $`\mathcal{T}`$ of stored qubits that the layer touches is on this list, and outcomes that are measured in the layer select it. At $`v = 0`$ it is fixed before the layer, and a layer that skips qubits on a measured bit has $`v \ge 1`$.
- (M2) *Price.* The layer costs at least $`\lvert \mathcal{T} \rvert/2`$ gates. Gates on one or two qubits meet this, and reads are charged so that they meet it.

**The pool and the steps.** For each $`j \le I`$ the adversary prepares $`n`$ Bell pairs, the state $`\Phi`$, on a private register $`X_j`$ and the free part $`x_j`$ of a slot, in $`2n`$ gates. It calls all $`I`$ slots in a first layer, on answers $`a_j = 0`$. These slots are the *pool*. Each later *step* has one of four kinds, draws its indices $`j \ne j'`$ uniformly from the pool, and uses layers of width one. All these run on one fixed register, into which the adversary swaps the slot and back, so that the wires do not name it.

| Step | Action | It passes |
|-|-|-|
| N | At $`v = 0`$, one layer on a new slot with a fixed input. At $`v \gt 0`$, two layers on slot $`j`$ | always |
| U | One layer on slot $`j`$ | if $`(X_j, x_j)`$ is found in $`\Phi`$ |
| J, at $`v \gt 0`$ | A qubit in $`\lvert + \rangle`$ controls the swaps, and so selects slot $`j`$ or $`j'`$ for two layers | if the qubit is found in $`\lvert + \rangle`$ |
| O | At $`v \gt 0`$, first one layer on slot $`j`$. Measure $`X_{j'}`$ and $`a_{j'}`$, and send the second outcome in messages that read nothing else of the pool. Then $`\mathcal{B}`$ writes a string $`\hat{x}`$, and later messages may read $`X_{j'}`$ | only if $`\hat{x}`$ is the outcome of $`X_{j'}`$ |

After U or O the indices that it used leave the pool. At a true oracle two calls on one slot cancel, so U and J always pass. Entropies and logarithms are binary, but for $`\ln`$, and $`h_2`$ is the binary entropy. Put

```math
\Delta(e) = e\,n + (1 + e)\,h_2\Big(\frac{e}{1 + e}\Big), \qquad \phi_v(f, f', g) = (1 - g)\,n - \kappa - 1 - v - \Delta\big(\sqrt{f} + 2\sqrt{f'}\big),
```

with $`f' = 0`$ at $`v = 0`$, and put $`r_0 = 0`$ and $`r_v = 3n + 2\kappa + 2v + \log I`$ for $`v \gt 0`$. The function $`\Delta`$ is concave and increasing, so $`\phi_v`$ is convex and decreasing in $`(f, f', g)`$.

## 2. One step

**Lemma 1.** Take any joint state between two steps, with $`I' \ge 2`$ indices in the pool. Let U, J and O fail from it with chances $`f`$, $`f'`$ and $`g`$, and let $`\mathcal{T}`$ be the set of the last layer of N. Then $`2\,\mathbb{E}\lvert \mathcal{T} \rvert \ge I'\phi_v(f, f', g) - r_v`$.<sup>proof</sup>

The adversary entangles each input with a private register. Unless O fails, the simulator's stored state determines much of each $`X_j`$, and unless U fails, the part of that state which the layer does not touch determines little of it. That leaves the layer touching at least the difference.

*Proof.* Let $`X`$ be all $`X_j`$ of the pool, measured, and $`X_{-j}`$ those other than $`X_j`$. The simulator never holds them, so this measurement commutes with its steps.

(a) *What it holds.* Let $`Z`$ be record, tables, stored qubits and the classical data that the adversary holds before the step, let $`\mathcal{J}`$ be a set of indices, and let $`Y`$ be their answers, measured. Suppose that for each $`o \in \mathcal{J}`$ a channel on $`(Z, Y)`$ gives $`X_o`$ but for a chance $`g_o`$, with mean $`g`$. Fano's inequality gives $`H(X_o \mid Z, Y) \le 1 + g_on`$, and these add by subadditivity. As $`Y`$ is classical, $`H(X_{\mathcal{J}} \mid Z) \le H(Y \mid Z) + H(X_{\mathcal{J}} \mid Z, Y) \le \lvert \mathcal{J} \rvert(\kappa + 1 + gn)`$.

(b) *After U.* Let U at $`j`$ fail with chance $`f_j`$, and let $`\omega`$ be the state after its layer. Projecting on $`\Phi`$ gives a state $`\Phi \otimes \sigma`$, whose purification has overlap $`\sqrt{1 - f_j}`$ with that of $`\omega`$. So the two lie within trace distance $`\sqrt{f_j}`$. For two states at distance $`e \le 1`$ in which $`X_j`$ is classical, the entropies of $`X_j`$ given the rest differ by at most $`\Delta(e)`$ ([Winter, 2016](https://arxiv.org/abs/1507.07775), Lemma 2). For $`e \gt 1`$ this holds too, since $`\Delta(e) \ge n`$.

(c) *The case $`v = 0`$.* The layers of N and of U run on one register, so they have one set $`\mathcal{T}`$, which record and tables fix. Let $`V`$ be $`Z`$ at the start, less the qubits of $`\mathcal{T}`$. The layer of U leaves $`(X, V)`$ as it was, and in $`\Phi \otimes \sigma`$ the outcome of $`X_j`$ is uniform and independent of $`(V, X_{-j})`$. So $`H(X_j \mid V, X_{-j}) \ge n - \Delta(\sqrt{f_j})`$ by (b). The chain rule and concavity give $`H(X \mid V) \ge I'(n - \Delta(\sqrt{f}))`$. A qubit lowers a conditional entropy by at most two bits, so $`H(X \mid V) \le H(X \mid Z) + 2\,\mathbb{E}\lvert \mathcal{T} \rvert`$. Step O is a channel as in (a), with the whole pool for $`\mathcal{J}`$, and the claim follows.

(d) *The case $`v \gt 0`$.* Run N at $`j`$. Let $`Z'`$ be $`Z`$ after the first layer, let $`\vartheta`$ name the set $`\mathcal{T}_\vartheta`$ of the second layer, and let $`V`$ be $`\vartheta`$ with $`Z'`$ less the qubits of $`\mathcal{T}_\vartheta`$. Let $`\tau_j`$ be the state of $`(X, V)`$, and $`\tau`$ its mean over $`j`$. Given record and tables, the branch $`\vartheta`$ has an effect $`0 \le E_\vartheta \le 1`$ on $`(x_j, a_j, \mathcal{T}_\vartheta)`$, and $`\tau_j`$ reads the layer through these effects alone.

$`V`$ *knows little of $`X_j`$ in $`\tau_j`$.* The first layer is that of U, so replace the state after it by $`\Phi \otimes \sigma`$. Given $`X_j = x`$, the part of the state of $`(V, X_{-j})`$ at $`\vartheta`$ is at most the marginal $`\sigma_\vartheta`$ of $`\sigma`$ on these registers, because $`E_\vartheta \le 1`$. So for each $`x`$ this state is at most $`2^v\xi`$ for $`\xi = 2^{-v}\bigoplus_\vartheta \sigma_\vartheta`$, which has trace at most 1 and does not read $`x`$. Its relative entropy to $`\xi`$ is then at most $`v`$, and $`H(X_j \mid V, X_{-j}) \ge n - v`$.

$`\tau_j`$ *lies near $`\tau`$.* Purify the start and both layers. In J the two values of the qubit carry the pure states $`\psi_j`$ and $`\psi_{j'}`$ of N at $`j`$ and at $`j'`$, and J fails with chance $`f'_{jj'} = (1 - \mathrm{Re}\langle \psi_j \vert \psi_{j'} \rangle)/2`$. So their distance is at most $`2\sqrt{f'_{jj'}}`$. One channel maps each $`\psi_j`$ to $`\tau_j`$, since the second layer leaves $`V`$ in place. Hence the distance $`d_j`$ of $`\tau_j`$ and $`\tau`$ has mean at most $`2\sqrt{f'}`$. By (b), $`H(X_j \mid V, X_{-j}) \ge n - v - \Delta(\sqrt{f_j} + d_j)`$ in $`\tau`$, and so $`H(X \mid V) \ge I'(n - v - \Delta(\sqrt{f} + 2\sqrt{f'}))`$ there.

*The other side.* As $`j`$ is classical, $`H(X \mid V)`$ in $`\tau`$ is at most $`\log I'`$ plus its mean in the $`\tau_j`$. Reach $`V`$ from $`(Z', x_j, a_j)`$ in three moves: apply the isometry $`\sum_\vartheta \sqrt{E_\vartheta} \otimes \lvert \vartheta, \vartheta \rangle`$, drop the second register for $`\vartheta`$, and drop $`\mathcal{T}_\vartheta`$, $`x_j`$ and $`a_j`$. At two bits a qubit, $`H(X \mid V) \le H(X \mid Z') + 2v + 2\,\mathbb{E}\lvert \mathcal{T} \rvert + 2n + 2\kappa`$ in $`\tau_j`$. Further $`H(X \mid Z') \le n + H(X_{-j} \mid Z')`$. Step O with its layer at $`j`$ is a channel as in (a) on $`Z'`$, for the other $`I' - 1`$ indices. Take the mean over $`j`$, and bound $`I' - 1`$ by $`I'`$. ∎

## 3. Many steps

**Theorem 1 (a faithful simulator).** After the first layer and fewer than $`s`$ steps N, let U and J fail with chance at most $`\varepsilon`$ and O with chance at most $`\varepsilon'`$. Then $`s`$ steps N cost $`\mathcal{B}`$ a mean of at least $`s\,(I\phi_v(\varepsilon, \varepsilon, \varepsilon') - r_v)/4`$ gates.<sup>proof</sup>

*Proof.* Apply Lemma 1 before each step, and then (M2). ∎

A simulator fulfils the first condition in Theorem 1 if no adversary with $`I + s`$ calls in $`s + 1`$ layers, or with $`I + 2s`$ calls in $`2s + 1`$ layers for $`v \gt 0`$, distinguishes it from a random function with advantage more than $`\varepsilon`$, even in runs that contain an extraction. If the simulator also has the property Binding of [online extraction](quantum-lift.md#59-online-extraction) with error $`\varepsilon_{\rm b}`$, the second condition holds with $`\varepsilon' = \varepsilon + \varepsilon_{\rm b}`$, since a logged call at the outcome of $`X_{j'}`$ returns the measured answer except with probability $`\varepsilon`$.

A reduction need not be faithful, since it may lose on most runs. The next theorem charges the loss. Fix $`\pi, \pi' \gt 0`$ with $`2\pi + \pi' \lt 1`$, and put $`m = \pi's`$. After the first layer the *tester* makes $`s \lt (I - 2)/2`$ steps. Fresh coins make each step U with chance $`\pi`$, J with chance $`\pi`$ (N at $`v = 0`$), O with chance $`\pi'`$, and N otherwise. The tester stops when a step fails, and in place of the step O that follows $`2m`$ others.

**Theorem 2 (a simulator that may lose).** Let $`\beta`$ be the chance that the tester ends with no stop and no halt, and let $`\bar{G}`$ be the mean number of gates of $`\mathcal{B}`$ and of the tester inside it. Then $`\bar{G} \ge \beta\,\Gamma`$ for

```math
\Gamma = \tfrac{1}{4}\,(1 - 2\pi - \pi')\,s\,\Big((I - 2s)\,\phi_v\Big(\frac{\ln s}{\pi s}, \frac{\ln s}{\pi s}, \frac{\ln s}{m}\Big) - r_v\Big) .
```

<sup>proof</sup>

*Proof.* Let $`p_1`$ be the chance that the pool is made before a halt. If $`\beta \le p_1/s`$, then $`\bar{G} \ge 2nIp_1 \ge 2nIs\beta \ge \beta\Gamma`$. Else read later halts as in section 1, which only raises $`\beta`$ and adds no gate of $`\mathcal{B}`$. Let $`f_r`$, $`f'_r`$ and $`g_r`$ be the chances that U, J and O fail at step $`r`$, given the pool and no stop before it. The coins are independent of the state, so $`\beta \le p_1\prod_r(1 - \pi f_r - \pi f'_r - \pi'g_r)`$. Hence $`\pi\sum f_r`$, $`\pi\sum f'_r`$ and $`\pi'\sum g_r`$ are each at most $`\ln s`$. Condition also on the indices that remain, at least $`I - 2s`$ of them. Lemma 1 holds with $`I - 2s`$ for $`I'`$, since for $`\phi_v \lt 0`$ it claims nothing, and by convexity it holds for the mean over these sets. Step $`r`$ is reached with chance at least $`\beta`$ and is then N with chance at least $`1 - 2\pi - \pi'`$. Sum the price (M2) over $`r`$, and apply convexity once more. ∎

The inequality $`\phi_v \ge 0.97n - \kappa - v - 2`$ holds at $`\pi = 2^{-8}`$ and $`m = 2^{14}`$ throughout $`2^{26} \le s \le 2^{54}`$.<sup>[computed](../code/calc/obstacles/extraction_cost.py)</sup> If moreover $`I \ge 2^{40}s`$, the bound in Theorem 2 is not quite a quarter of a gate for each free bit beyond $`\kappa + v`$, each call of the pool and each step. A step consists of two layers when $`v \gt 0`$. When a reduction guesses which call will be opened, the cost of that guess shows up in $`\beta`$. [A circuit on hashed buckets](quantum-database.md#2-the-theorem) provides an upper bound.

## 4. Trees and openings

**Corollary 3.** Let $`v = 0`$ and $`\varepsilon, \varepsilon' \le 2^{-16}`$. A simulator that can give both children of a node from its digest, whatever strings they are, has $`n = 2\kappa`$. It spends at least $`2^{5.9}`$, $`2^{6.5}`$ and $`2^{6.7}`$ gates on each stored call and layer at $`\kappa`$ = 256, 384 and 448, the digests of flat Moraine at categories 1 and 3 and of the inner proof of two layers. In the count for [flat Moraine](aggregate-flat-forms.md#1-what-the-database-costs), at $`2^{19.2}`$ gates a call and $`2^{32}`$ layers, this is at least 17.1, 17.6 and 17.9 bits under a list, and about one bit less if $`v = 1`$. For [a bare commitment on a ramp](rime-wider-quantum.md#5-what-the-database-costs), the last two blocks hold $`74 + 136`$ bytes, of which 32 are fresh and 1,424 bits end the packed image. The strings whose entries lie under $`q`$ have $`n = 1{,}423.9`$ at $`\kappa = 512`$. An adversary that keeps the state of the sponge runs two permutations in sequence for such a call. At [2<sup>21</sup> gates and depth 2<sup>10</sup>](../security/margins.md#five-cost-models) for each, the same count gives 13 and 37 bits at the depths $`2^{40}`$ and $`2^{64}`$.<sup>proof; [computed](../code/calc/obstacles/extraction_cost.py)</sup>

*Proof.* Theorem 1 gives $`\phi_0/4`$ gates, with $`\phi_0 \ge n - \kappa - n/2^8 - n/2^{16} - 1.04`$, and nearly $`\phi_1/8`$ at $`v = 1`$. At $`v = 0`$ Lemma 1 reads $`n`$ only as the logarithm of the number of inputs, so $`\Phi`$ may be uniform on any set of them. ∎

## 5. What the premises are for, and limits

| Dropped | What then costs little |
|-|-|
| extraction | A private random function answers all calls, and nothing is stored. |
| $`n \gt \kappa + v`$ | The bound is void. Rime hashes a seed of 384 bits to a digest of 512, and [step F](rime-quantum.md#3-proof-of-theorems-1-and-2) reads the pad from the digest with no database. A measured address has about $`\log I`$ bits, so a few of them in a layer void the bound for nodes of trees. |
| (M1) or (M2) | [Memory with quantum addresses](rime-wider-quantum.md#5-what-the-database-costs) serves a call at a price that grows only with the logarithm of the number stored. |
| step J | A simulator stores each input with its digest, finds the stored call by comparing digests, measures its address and touches that call alone. U and O pass, and the price does not grow with $`n`$. J fails on it. |
| one fixed register | A simulator keeps a bucket for each register, adds the input to it at each layer, answers by a private function, and scans the buckets only at an opening. All steps pass. |

- The adversary holds $`I(2n + \kappa)`$ qubits, and the losses in Corollary 3 need a pool that contains nearly all its calls. These theorems make no claim about proofs that bound the adversary's memory or count idle qubits against it.
- The nodes that Corollary 3 opens have uniform children. A solver might need children only in places where they are digests of stored calls. Conditioned on the database, such children carry about $`\log I`$ bits each, and for $`2\log I \lt \kappa`$ the count gives nothing at such nodes.
- The theorems restrict proofs, and no attack follows from them. Solvers that [rewind](rime-wider-quantum.md#4-a-bare-commitment-by-rewinding) or inspect the adversary's circuit are not constrained by them.

Winter's continuity bound for conditional entropy ([Winter, 2016](https://arxiv.org/abs/1507.07775), Lemma 2) is used in step (b) of Lemma 1.
