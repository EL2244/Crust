# Moraine against quantum attackers: each term and its price

This file bounds what flat and two-layer Moraine keep against quantum attackers whose programs are plain circuits. It recasts the quantum reductions of [the main proof](aggregate.md#8-quantum-attackers) as programs whose size and depth are counted: for its Theorem 1, for the second form of Theorem 2 with the registered and half forms, and for the first form of Theorem 3. Every premise that these programs use is stated, and every term is given a price. Calls to the oracles are made in superposition, and SHA-512 is modelled as a uniform function. Theorems 6 and 9 have reductions to ML-DSA forgery under one key, to the lattice problems of the digests, to the inner game and to one PRF. Theorem 6 in addition uses the premise (P), on how hash calls are paid for. Theorem 8 uses (P) as well, and reduces instead to games in which the record of calls costs nothing, priced by the premises (R1) and (R2). Notation is shared with the main proof. Two other sources are used in the arguments: [the proof of its Lemma 9](aggregate-quantum-extraction.md) and [the circuit for a database](quantum-database.md).

## 1. Results

A reduction must answer three oracles in superposition, and some reductions must also keep a record of the calls.

- For the lattice problems of the digests the plain form is used, with every sample given in the clear. Their distinguishers need no PRF and no premise on the record (Lemma 5).
- When a form shows its digest, one PRF term is added for every key, at a level much higher than that of the form (Theorem 6). If the forger may read classical memory in superposition, the large forms match a list at depth $`2^{40}`$ under the premise (P) on how hash calls are paid. There, on plain circuits, the proof gives up 6 to 11 bits.
- When there is no digest, or the digest is hidden, the record is held by the forger and the inner player. One bound assumes the record to be free, a premise that we state as a game (Theorem 8). Another bound dispenses with that premise and applies to attackers whose classical calls on the first tree fall within a bounded number of steps (Theorem 9).

| Form | Premises beside the oracles, ML-DSA and the lattices | depth $`2^{40}`$ | depth $`2^{64}`$ |
|-|-|-|-|
| key search on AES-128; on AES-192 | | 117; 181 | 93; 157 |
| flat with a digest, small; registered, small | (F), (P) | 130.1; 129.4 | 109.0 |
| flat with a digest, half and registered, large | (F), (P), read memory | 181.8 | 170.0 |
| the same on plain circuits | (F), (P) | 170.9 | 165.3 |
| two layers near category 3 | (F), (P), read memory, (R2) | 181.8 | 169.8 |
| flat, no digest | (P), (R1) | 130.1 | 109.0 |
| | (F), at most $`2^{54}`$ steps | 129.9 | 107.6 |
| | (F) | 104.2 | 92.7 |
| two layers | (P), (R1), (R2) | 130.1 | 109.0 |
| | (F), (I), at most $`2^{54}`$ steps | 122.5 | 98.5 |
| | (F), (I) | 99.1 | 87.5 |

**Table 1.** Levels at 1,024 keys and drawn salts, in $`\log_2`$ of gates.<sup>estimated; [computed](../code/calc/aggregate/quantum-terms.py)</sup> The half form takes relaxed forgery at the price of forgery, and (I) and (R2) stand at their first price. [The margins](../security/margins.md#lists-aggregates-and-seeds) print 130.5, 130.0, 108.0, 169.0 and 171.0, since they price each call of an oracle, classical or not, at $`2^{21}`$ gates and depth $`2^{10}`$, and a call of $`H_{\mathrm{in}}`$ at $`2^{20}`$ and $`2^9`$.

At depth $`2^{40}`$ the small forms reach 129 to 130 bits, compared with 117 for key search on AES-128. A level sets a bound on advantage against the attacker's gates, as defined in section 2, and so assumes that advantage grows with work. The premises (R1) and (R2) on a free record, stated in section 7, are on rung 4b: no reduction from a studied problem is known for them. Without them, and with no cap on the attacker's steps, the flat form with no digest reaches only 104.2, below AES-128. This is a limit of the proof, not an attack (section 8).

## 2. Model, prices and premises

**Programs.** A classical program picks each gate and its qubits from what it has measured, as in [the model of the circuit](quantum-database.md#1-the-machine-and-the-model). Its *size* counts gates and bit operations, and an access to its memory costs one for each bit of address and word. All moves stand in one order, on one clock. Quantum gates on distinct qubits may share a tick, classical work takes none, and the *depth* is the count of ticks. Such a program is *plain*. A program with *read memory* may also add a word of its classical memory, at an address in superposition, to a register. [The quantum lift](quantum-lift.md#3-pointwise-reductions) takes such reads for lists, and we price one, with a copy of its input, at no more than a pass. Sizes and depths below drop a factor under 1.001 for copying and selecting.

**The attacker** is plain and plays Definition 1 with size $`G`$ and depth $`D`$. Each oracle is a uniform function on the inputs that an honest call can have, of at most $`l = 15{,}618`$ blocks of SHA-512 in the built forms, and a call returns one value of 512 bits. That SHA-512 behaves so under calls in superposition is a premise, as in the main proof. On the clock stand $`d'`$ layers, which do not overlap, with $`Q_q`$ slots in all, and all parties make $`Q_c`$ classical calls.

A *pass* runs the compression function once, forward or back, and keeps its work wires. It costs the gates $`g'`$ and ticks $`\delta'`$ of the circuit that the reductions run, or $`g'_c`$ gates if it is classical. The model takes the lower bounds $`g' \ge 2^{20}`$, $`\delta' \ge 2^{12}`$ and $`g'_c \ge g_c = 2^{18}`$.<sup>estimated</sup> A classical pass has $`2^{18.3}`$ gates by a direct count,<sup>[computed](../code/calc/aggregate/reduction-costs.py)</sup> and [the classical figures](aggregate-costs.md#1-model) grant the attacker the lower price $`2^{17.2}`$. A quantum pass with ripple adders has $`2^{20.2}`$ gates,<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup> and the circuit for low depth of [Jang et al., 2024](https://eprint.iacr.org/2024/513), Table 6, has $`2^{21.7}`$ gates at depth $`2^{14.1}`$. A slot or a call costs at least one pass, and provers and verifiers count as the attacker. So $`Q_q \le G/g'`$, $`d' \delta' \le D`$, and $`Q_c`$ is at most $`G/g_c`$ plus the calls of registrations and of the final check. All figures take these caps together and $`G \le 2^{197}`$, and they are for 1,024 keys where no other count is named. $`F_0`$ is [the fixed work of a reduction](aggregate-costs.md#3-honest-work) under the caps given there: keys, signatures with their messages, registrations, one planted matrix for each address, and $`\mathsf{Ext}`$.

- **(P)** The attacker reaches the oracles through *nodes* alone. A node is a name for a path of blocks, that is a register which holds the path. One pass makes it from a block and its parent (a node, a copy or the start), unmakes it with the same two, or clears it against an equal node. A node whose path is a whole input is an *end*. Its answer stands on wires that serve as controls, and to make, unmake or clear it is a slot. A copy of any other node is made, or cleared against an equal one, at 512 gates in one tick. Which nodes a move takes, the oracle and the length are classical.

These moves belong to a program that evaluates SHA-512 itself and never reads inner state. For sponges the matching premises are [(P3) and (P4)](counted-premises.md#1-premises), in which drops and clearings are free.

**Prices** are those of [the margins](../security/margins.md#five-cost-models).<sup>estimated</sup> They take a call at $`g = 2^{21}`$ gates and depth $`\delta = 2^{10}`$. For a program of size $`G`$ and depth $`D`$ let $`q g \le G`$ count its quantum gates, and put $`C(G, D) = (\sqrt{G/g_c} + 2\sqrt{q \min(q, D/\delta)})^2`$, the factor of Lemma 7 of the main proof. The work $`F_0`$ is classical and does not enter $`q`$.

| Problem | Price |
|-|-|
| forgery under one key, also relaxed | $`\mathcal{L}(G) + \mathcal{S}(G, D)`$, with $`\mathcal{L} = G (2^{-191.8} + 2^{-199.1})`$ for the lattices and $`\mathcal{S} = C (2^{-225.35} + 2^{-256})`$ for the searches on challenges and seeds |
| the digests' lattice problems | $`G 2^{-289.4}`$ modulo $`P`$, and $`G 2^{-367.8}`$ at the prime of the flat forms, at any depth |
| the inner game | $`\mathcal{I}_\pi(G, D)`$, the bound of [Appendix B of the main proof](aggregate.md#appendix-b-extraction-from-a-quantum-prover) with advice at [known attacks](../security/recursion-inner-game.md#advice-from-precomputation), at a price $`\pi`$ of a call of $`H_{\mathrm{in}}`$ |

The *level* is the least value of $`\log_2(G/\mathrm{bound})`$, with fixed work and fixed terms left out, as in the margins.

**The inner game** is read [with served streams](aggregate-costs.md#5-the-inner-player-and-the-yardstick): its challenger answers reads of the planted $`H_{\mathrm{mat}}`$ block by block, here also in superposition and at the price of a slot. Under hashed salts it serves $`H_{\mathrm{salt}}`$ too, in section 7 by the moves of (P). $`\mathsf{Adv}^{\mathrm{in}}`$ is the advantage in this game, for programs that are plain beside these reads. We take three prices $`\pi`$. The first is $`2^{19}`$ gates at depth $`2^8`$, half of the margins' price in each, since a premise that takes the bound of Lemma 6 of the main proof at the exact price of a call is [false by a little](../security/recursion-inner-game.md#the-premise). The second is $`2^{17}`$ gates at depth 63, the price that [the yardstick of that page](../security/recursion-inner-game.md#security-target-in-gates) takes, under the mean of computing and clearing a call on each of five circuits.<sup>[computed](../code/calc/security/recursion-calls.py)</sup> At both a classical call costs $`2^{15}`$ gates. The third is one gate for any call.

- **(I)** A program of size $`G`$ and depth at most $`D`$ has $`\mathsf{Adv}^{\mathrm{in}} \le \mathcal{I}_\pi(G, D)`$.

(I) costs more than the three lines of that page, since it includes advice at known attacks. At the first two prices it also costs more in calls, like the premise that the page names for the form near category 3. It speaks only of programs with no read memory. Under our price for classical memory, a round of the permutation takes [22 lookups](../code/calc/security/recursion-trial.py) of 100 bits in and 75 out, which replace 6,400 gates. This brings [the cheapest known trial](../security/recursion-inner-game.md#the-premise) from $`2^{15.7}`$ to about $`2^{15}`$ gates, on a round of the proof with error $`2^{-218.4}`$, which stays below the price.

**The private function.** Let $`\mathsf{F}_\kappa(x)`$ be SHA-512 of $`B^\ast \Vert x`$, where the block $`B^\ast`$ holds a label of its own and a uniform key $`\kappa`$ of 64 bytes, and $`x`$ is a call in [the framing of the scheme](../specs/moraine-two-layer.md#3-hash-functions), under its labels or one more label for errors. The state after $`B^\ast`$ is a constant, and the length in the last block counts $`B^\ast`$, which adds a classical constant. So $`\mathsf{F}_\kappa`$ is SHA-512 from another start. No party runs this function.

- **(F)** $`\mathsf{F}`$ is a PRF against calls in superposition. $`\mathsf{Adv}^{\mathrm{prf}}(\mathcal{T})`$ is the advantage of $`\mathcal{T}`$ in telling $`\mathsf{F}_\kappa`$ from a uniform function. In section 6 the tester makes the moves of (P) in place of calls, and its challenger runs them on real states of $`\mathsf{F}_\kappa`$ or on names beside a uniform function.

On *real states* a node holds its block, its chaining value and the work wires of its pass, and a copy holds the value. Each move is the pass from the parent's value, this pass backward or an addition of equal wires. So a program that knows $`\kappa`$ makes it at the attacker's own price, in gates and in ticks.

Both readings are premises whose only subject is SHA-512. [Song and Yun, 2017](https://eprint.iacr.org/2017/509) obtain the first for NMAC, HMAC and AMAC, and for the cascade at one input length, from the security of the compression function. $`\mathsf{F}`$ is a cascade on inputs of many lengths, where the head keeps a padded input from beginning another, so their theorems do not state (F). The second is stronger: a copy can outlive its node, and its 512 bits must then act as a name for the path. Both are priced by the generic search for the first state or for a collision of inner states, at $`C(G, D)(n_{\mathsf{F}} + 1) 2^{-512}`$ for $`n_{\mathsf{F}}`$ passes on the function, with $`2^{20}`$ for $`g`$ and $`2^{12}`$ for $`\delta`$.<sup>estimated</sup> [The PRF of the other designs](counted-premises.md#8-private-functions) would be dearer per block.

## 3. Ideal runs

Fix a set $`K`$ of inputs of $`H_{\mathrm{out}}`$ and $`H_{\mathrm{salt}}`$ that holds those of the trees which the first message $`\mathsf{m}_0`$ commits. An *ideal run* in a world plays the attacker, the honest parties and the check. The machine of the database answers the calls on $`K`$, with each classical call recorded, no level of extractions, and one measurement at the end. Uniform functions answer all other calls of the two oracles, and $`H_{\mathrm{mat}}`$ is a table drawn in that world. $`\mathsf{Ext}`$ then reads the log and the measured database. In the flat form with no digest and in the forms with two layers, $`\mathsf{m}_0`$ commits one tree. Its inputs are those under the label of trees with the number 1. They have at most 4,688 bits (key, head, a row of 64 words and a length), and we call this set $`K_1`$.

**Lemma 1** (the cut).<sup>proof</sup> The joint distribution of all outcomes, the log and the output of $`\mathsf{Ext}`$ is the same for each such $`K`$, and the same as in [the experiment of Lemma 9](aggregate-quantum-extraction.md#1-model-and-claim) of the main proof.

*Proof.* That experiment holds the function in uniform superposition, with one register for each cell. A slot uses these registers as controls in the basis of values, and a classical call measures one in this basis. The compression before the last measurement acts cell by cell. Beside the log, $`\mathsf{Ext}`$ reads the cells of the trees of $`\mathsf{m}_0`$ alone. So on any other cell the compression may be dropped, or done block by block, since such a cell is a product of registers for single blocks. Where it is dropped, the measurement in the basis of values commutes with all steps and may come first, which draws a uniform function. On $`K`$ the machine applies its reflection around each call, which is the same run in the compressed basis, and a cell is never empty when it is recorded. $`\square`$

Let $`\mathsf{W}_u`$ be the event of Theorem 1, of Theorem 2's second form or of Theorem 3, and $`p_0[\cdot]`$ and $`p_u[\cdot]`$ the chances in ideal runs in the real world and in world $`u`$. Let $`p_u^{\mathrm{uf}}`$ be the chance that the signature which $`\mathcal{B}_u`$ would output is a forgery under key $`u`$, $`p_u^{\mathrm{in}}`$ the chance of the second case in step 3 of Theorem 3, and $`\tau`$ the chance that [the noise of a ring digest](aggregate.md#9-concrete-security) passes its bound (three times this in [the registered form](aggregate-callers.md#4-the-registered-flat-form)). By Lemmas 1 and 9 and the steps of those theorems,<sup>proof; Lean for [one proof](../lean/Aggregate/Statement/Quantum.lean#L159 "Aggregate.Quantum.Flat"), [two layers](../lean/Aggregate/Statement/Quantum.lean#L138 "Aggregate.Quantum.TwoLayer") and [shown digests](../lean/Aggregate/Statement/Shown.lean#L48 "Aggregate.Quantum.Shown")</sup>

```math
\mathsf{Adv}(\mathcal{A}) \le \Psi^2 + \sum_u p_0[\mathsf{W}_u], \qquad p_u[\mathsf{W}_u] \le p_u^{\mathrm{uf}} + p_u^{\mathrm{in}} + \tau .
```

A form with one proof has $`p_u^{\mathrm{in}} = 0`$, and when there is no digest, world $`u`$ is the real world. Later sections realise ideal runs as programs.

## 4. Three circuits

Comparators, sorts and merges have the prices of [Table 2 of the circuit](quantum-database.md#6-gates-and-depth). The rewritten $`H_{\mathrm{mat}}`$ has $`N = 2^{64} n_s`$ blocks, for streams of $`n_s`$ blocks: 685 in the flat forms, 807 for the ring modulo $`P`$ and 906 for the module.

**Lemma 2** (reading a table).<sup>proof; constants [computed](../code/calc/aggregate/quantum-terms.py)</sup> Let a classical table hold a value of $`v`$ bits for each of $`N`$ keys of $`b_0`$ bits. A plain circuit answers a layer of $`k`$ slots exactly, with at most $`t_1 N + t_2 k`$ gates in depth $`\delta_{\mathrm{T}}`$. Put $`p = \lceil \log_2 N \rceil`$ and $`t_0 = 102(b_0 + 2) + 19(b_0 + v + 2)`$, the price of a comparator. Then $`t_1 = (p + 2)t_0 + 130(v + 2) + 2b_0`$ and $`t_2 = 2t_1 + p(p + 3)t_0/2 + 212 b_0 + 8v`$. For $`H_{\mathrm{mat}}`$ this gives $`t_1 N \le 2^{94.4}`$, $`t_2 \le 2^{25.8}`$ and $`\delta_{\mathrm{T}} \le 2^{21.5}`$.

*Proof.* Cut the layer into groups of at most $`N`$ slots, which run side by side, each on its own copy of the table. A *card* is a key of $`b_0 + 2`$ bits and a payload of $`v`$ bits. A slot's card holds a bit that marks a slot on another oracle or on a key with no entry, its address, the bit 1, and its answer register. Sort the slots. Load the table into cards whose keys end in the bit 0, by bit flips, and merge the two lists. Each slot on the table now stands behind the entry of its address, with only slots between. A scan passes on the payload of the last entry to the left. Its leaves copy a payload only from an entry, so a slot enters as zero. The rule "take the right side if it holds an entry, else the left" is associative, and costs $`20(v + 2)`$ gates. Add the result to the payload where the card is a slot on the table, and clear the scan. No key has changed, so merge and sort run backward and clear their bits.

A group of $`k'`$ slots takes two sorts, two merges of at most $`(N + k')(p + 2)/2`$ comparators each, and for each of its $`N + k'`$ cards a leaf made and cleared, four steps of the scan and one addition. Over all groups $`N + k'`$ sums to at most $`N + 2k`$. The depth is $`(p + 1)(p + 2)`$ comparators and $`4(p + 2)`$ steps of the scan. $`\square`$

The circuit follows the parallel look-up of [Beals et al., 2013](https://arxiv.org/abs/1207.2307), Theorem 5 and section 4.3, which sorts queries among the entries, passes each value along and undoes the sort. Here the table is classical and already in order, so a merge takes it in, and the gates are counted.

**Lemma 3** (a planted read).<sup>proof; constants [computed](../code/calc/aggregate/quantum-terms.py)</sup> Let $`R`$ be a function to 512 bits. A plain circuit that knows the trapdoor and the marked address answers a slot on $`H_{\mathrm{mat}}`$ from $`n_s + n_e`$ values of $`R`$, with $`n_e = 6`$ in the flat forms and 2 otherwise. It costs at most $`\chi_{\mathrm{P}} g'`$ gates, in the ticks of two passes and $`\delta_{\mathrm{P}} = 2^{15.9}`$ more, where $`\chi_{\mathrm{P}}`$ is $`2^{11.0}`$, $`2^{11.3}`$ or $`2^{11.8}`$. If $`R`$ is uniform, its answers have the distribution of world $`u`$.

*Proof.* Read the stream of the address from $`R`$. Keep the draws that give $`\mathbf{G}_a`$ (or the first ring element) as they are, and write $`\mathbf{K}\mathbf{G}_a + \mathbf{E}_a`$, with $`\Lambda\mathbf{I}`$ at the marked address, over the draws that give $`\mathbf{G}'_a`$. Read the error for a draw from $`R`$, at a point that names the address and the draw's place in the stream. A short stream stays as it is. Given the places of the kept draws, their values are uniform and independent (Lemma 3 of the main proof), and distinct places have distinct error bits. So the distribution is that of world $`u`$.

A block meets at most 12 draws. The circuit calls $`R`$ on all points at once and tests each draw against the modulus. It counts the refused draws before each place by a tree of additions, and closes the gaps in at most nine shifts by powers of two, lowest first, which never send two kept draws to one place. It selects the block and the rank $`r`$ of its first draw, and multiplies each element by $`X^{-r}`$ in one controlled rotation for each bit of $`r`$. Each wanted coefficient is now a sum of 4,096 terms with known small factors, 12 such sums for a ring and 48 for the four entries of the module. It adds them by a tree of carry-save adders, with the error, reduces, writes the results into the block, adds the block to the answer, and runs all steps backward. So each value of $`R`$ is made and unmade, at one pass each, since its point has one block after constant ones. The arithmetic takes at most $`2^{30.6} \le 2^{10.6} g'`$ gates. $`\square`$

**The record.** Let $`\mathsf{Sim}`$ be the circuit of [Theorem 1 on the database](quantum-database.md#2-the-theorem), with the record under a flag, no level, and the first of the rows $`2^{30}`$ (13 places), $`2^{54}`$ and $`2^{86}`$ of its Table 1 that caps $`d'`$. So each result below that runs $`\mathsf{Sim}`$ takes $`d' \le 2^{86}`$, which depth $`2^{96}`$ meets.<sup>[computed](../code/calc/terms/aggregate_precomputation.py)</sup> Its symbols $`c`$, $`c_{\mathrm{slot}}`$, $`c_{\mathrm{call}}`$, $`L`$, $`B`$, $`W`$, $`a`$, $`k_0`$ and $`D'`$ keep their meaning. Let $`n \le Q_c`$ classical calls lie in $`K`$, and put $`M = Q_q + n + 1`$, $`d_0 = L 2^j (a + 1)/a`$, $`\eta = 2^{-10}`$ and

```math
\varepsilon_{\mathrm{S}} = 2^{-193} M + 2^{-357} n^2, \qquad G_{\mathrm{S}} = c (M + L) D' + c_{\mathrm{slot}} Q_q + c_{\mathrm{call}} n + (B/L)(M + L) W .
```

The cap on $`G`$ gives $`M \le 2^{180}`$. A *step* is a set of classical calls on $`K`$ that follow one another on the clock, with no layer between them, and are all named before any of them is answered.

| Points; cap on depth | $`c`$ | $`c_{\mathrm{slot}}`$ | $`c_{\mathrm{call}}`$ | depth $`\delta_{\mathrm{S}}`$ of a sub-layer | depth $`\delta_{\mathrm{c}}`$ of a call | $`d_0`$; $`a`$ |
|-|-|-|-|-|-|-|
| 4,688 bits; $`2^{40}`$ | 22.3 | 35.7 | 32.2 | 25.1 | 20.7 | 27.2; 13 |
| 4,688 bits; $`2^{64}`$ | 21.4 | 35.7 | 32.2 | 24.3 | 20.7 | 51.2; 7 |
| $`2^{24}`$ bits; $`2^{40}`$ | 33.3 | 40.4 | 41.6 | 33.8 | 30.1 | 27.2; 13 |
| $`2^{24}`$ bits; $`2^{64}`$ | 32.4 | 38.6 | 41.6 | 32.9 | 30.1 | 51.2; 7 |

**Table 2.** The record with values of 512 bits, in $`\log_2`$ but for $`a`$ and rounded up, at attackers of $`2^{130}`$ and $`2^{108}`$ gates. At 4,688 bits the rate in the sense of Table 1 there is $`2^{22.5}`$ and $`2^{21.6}`$.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>

**Lemma 4** (a switch).<sup>proof</sup> Let an event have the chance $`x`$ beside the machine and $`x'`$ beside $`\mathsf{Sim}`$. (a) Then $`x \le (1 + \eta)x' + 1025 \varepsilon_{\mathrm{S}}`$, and the same holds with $`x`$ and $`x'`$ exchanged. $`\mathsf{Sim}`$ adds $`G_{\mathrm{S}}`$ gates, and depth $`D' \delta_{\mathrm{S}} + n \delta_{\mathrm{c}}`$. (b) Let the calls on $`K`$ come in at most $`d_c \le 2^{56}`$ steps. Then $`\mathsf{Sim}`$ may stop some runs, so that it adds depth $`D' \delta_{\mathrm{S}} + (d_c + d_0) a \delta_{\mathrm{c}}`$, and $`x \le (1 + \eta)x' + 1026 \varepsilon_{\mathrm{S}}`$ for the chance $`x'`$ of the event in runs that do not stop.

*Proof.* (a) The roots of $`x`$ and $`x'`$ differ by at most $`e_1 + e_2`$, where $`e_2 = 2n 2^{-180}`$ and $`e_1 \le \sqrt{M}(2^{-97.5} + 2^{-179})`$ by Theorem 1 and Table 1 there. So the square of the difference is at most $`2e_1^2 + 2e_2^2 \le \varepsilon_{\mathrm{S}}`$, and $`(y + z)^2 \le (1 + \eta)y^2 + (1 + 1/\eta)z^2`$. (b) Cut each step into parts of at most $`k_0`$ new points. There are at most $`d_c + n/k_0 \le d_c + d_0`$ parts. Calls in different buckets run side by side, so a part has depth $`a \delta_{\mathrm{c}}`$ unless it puts more than $`a`$ points into one bucket. The program sees this and stops. Beside the machine the points of a part do not depend on the placing function, so by Lemma 3 there all parts together do so with chance under $`2^{-202} M \le \varepsilon_{\mathrm{S}}`$. Apply (a) to the event together with "no part does so", which Theorem 1 allows. $`\square`$

## 5. The distinguishers

Let $`\mathsf{Adv}^{\mathrm{lwe}}`$ be the advantage in Definition 3, or in ring-LWE of Table 2 of the main proof, for a plain program that gets all samples in the clear at the start. Let $`h`$ count the hops, two for the module and one for a ring.

**Lemma 5.**<sup>proof</sup> There are plain programs $`\mathcal{D}_{u,i}`$ of size at most $`2^{16} G + F_0 + G_{\mathrm{S}} + t_1 N d' + (t_2 + 2^{26}) Q_q`$, with $`G_{\mathrm{S}}`$ at points of $`2^{24}`$ bits, such that

```math
p_0[\mathsf{W}_u] \le (1 + \eta)^2 p_u[\mathsf{W}_u] + (1 + \eta) \sum_{i \le h} \mathsf{Adv}^{\mathrm{lwe}}(\mathcal{D}_{u,i}) + 2052 \varepsilon_{\mathrm{S}} .
```

*Proof.* Let $`K`$ hold all inputs of $`H_{\mathrm{out}}`$ and $`H_{\mathrm{salt}}`$, each block as a point, which Lemma 1 allows. Switch to $`\mathsf{Sim}`$ in the real world. $`\mathcal{D}_{u,i}`$ makes all keys. It draws a stream for each address, and writes its samples and the other row of hop $`i`$ over the kept draws, as in Lemma 4 of the main proof. This is classical work within $`F_0`$. It answers layers on this table by Lemma 2 and all other calls by $`\mathsf{Sim}`$, where it copies the blocks of a path into the point. Under (P) it keeps each node and copy as a whole path, at under $`2^{24}`$ gates a move. It measures, runs $`\mathsf{Ext}`$ and decides $`\mathsf{W}_u`$. Its runs on the two kinds of samples are the runs beside $`\mathsf{Sim}`$ in the two worlds of the hop, exactly. So the chance of $`\mathsf{W}_u`$ moves by the sum of the advantages. Switch back in world $`u`$. $`\square`$

At the two depths the distinguisher is larger than attackers of $`2^{181}`$ and $`2^{157}`$ gates by under 45 and 68 bits, independently of the order of classical calls. Modulo $`P`$ the levels of its terms are 204 at 1,024 keys and 200 at 16,128, and in the flat forms they are 283 on held keys and 266 on registered keys.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>

## 6. Forms that show a digest

**Theorem 6.**<sup>proof</sup> Under (P), for flat Moraine with a digest, on held or on registered keys, and for two layers near category 3, there are programs with

```math
\mathsf{Adv}(\mathcal{A}) \le \Psi^2 + 1.002 \sum_u \left( \mathsf{Adv}^{\mathrm{lwe}}(\mathcal{D}_u) + \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_u) + \mathsf{Adv}^{\mathrm{prf}}(\mathcal{T}_u) + p_u^{\mathrm{in}} + \tau \right) + 2052 U \varepsilon_{\mathrm{S}} .
```

$`\mathcal{B}_u`$ and $`\mathcal{T}_u`$ hold no record. Both have one of three sizes and depths, at the choice of the proof: $`G + F_0`$ and $`D`$ with read memory; $`G + F_0 + t_1 N d' + t_2 Q_q`$ and $`D + d' \delta_{\mathrm{T}}`$; or $`(1 + \chi_{\mathrm{P}}) G + F_0 + 2^{95}`$ and $`3D + d' \delta_{\mathrm{P}}`$. Sections 7 and 8 bound $`p_u^{\mathrm{in}}`$.

*Proof.* Section 3 and Lemma 5 leave $`p_u^{\mathrm{uf}}`$. The forger decodes the digest of the statement, so this chance reads no database, and by Lemma 1 uniform functions may answer all calls. Let $`\mathcal{B}_u^O`$ play as in Theorem 2, and pass the moves on $`H_{\mathrm{out}}`$ and $`H_{\mathrm{salt}}`$ to a challenger $`O`$. It draws the table of world $`u`$ from its own coins and reads it from memory or by Lemma 2, or it takes Lemma 3 with $`R = O`$ under the labels of matrices and errors. An end on $`H_{\mathrm{mat}}`$ follows a constant first block, and it holds its own block beside the answer. On names beside a uniform function the output is a forgery with chance at least $`p_u^{\mathrm{uf}}`$. $`\mathcal{B}_u`$ draws $`\kappa`$ and runs $`O`$ itself, on real states of $`\mathsf{F}_\kappa`$. A classical read by Lemma 3 takes each value once and under a tenth of the arithmetic, so at most $`\chi_{\mathrm{P}} g'_c`$, and honest parties read each address once, at under $`2^{31}`$ gates. $`\mathcal{T}_u`$ makes key $`u`$ and its signatures itself, runs $`\mathcal{B}_u^O`$ on its challenge, and says whether the output is a forgery. $`\square`$

*Figures.* When read memory is available, the forger is as large and as deep as the attacker, and forgery is assumed hard for programs with such memory. This memory holds the whole table of $`H_{\mathrm{mat}}`$, $`2^{82.4}`$ bits in the flat forms and $`2^{82.7}`$ for two layers near category 3, whatever the attacker's size.<sup>[computed](../code/calc/terms/aggregate_precomputation.py)</sup> No level is shifted by as much as 0.05 bit by the added terms and factors. The PRF term is at level 229 or higher. A family with 256-bit keys would give 196. On plain circuits the proof takes the planted read against small attackers, at a cost of 11 bits, and the table against large ones, at a cost of 5.8 bits in gates and 9.5 in depth. The levels of the large forms then become 171 and 165, and their bound hits 1 at 176 and 165. They therefore fall below key search on AES-192 at depth $`2^{40}`$ on plain circuits. The small forms keep their levels.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>

**Corollary 7** (the half form).<sup>proof</sup> Theorem 6 holds with [relaxed forgery](aggregate-flat-forms.md#3-the-half-aggregate-with-a-digest) in place of forgery. It also holds with SHAKE256 as a uniform function $`H`$, with (F) read beside $`H`$ and with $`H`$ among the oracles that $`\mathcal{D}_u`$ records.

*Proof.* The steps of Theorem 6 read only that the decoded digits give a win in the forger's game. $`\mathcal{B}_u`$ and $`\mathcal{T}_u`$ pass calls of $`H`$ on, and $`\mathcal{D}_u`$ answers them from $`\mathsf{Sim}`$. $`\square`$

For the real SHAKE256, relaxed forgery needs a separate assumption. For uniform $`H`$, the proof of ML-DSA bounds it by the terms that bound forgery, so we price the two identically. On texts no longer than $`2^{30}`$ bytes, the term of $`\mathcal{D}_u`$ stays at level 281, and the $`2^{69}`$ honest calls of $`H`$ add $`2^{-103}`$.

## 7. The free record

**Definition** (a game beside a record). For the game of forgery or the inner game, let the challenger also run an oracle $`\mathsf{Rec}`$ that is independent of all else. On $`K_1`$, its first part, it is the machine of the database, and on all other calls in the framing a uniform function. It is called as the oracles are under (P), at their prices. After its last quantum gate and its last call of $`\mathsf{Rec}`$ the program gets the measured database in its classical memory, at no cost. $`\mathsf{Adv}^{\mathrm{uf,rec}}`$ and $`\mathsf{Adv}^{\mathrm{in,rec}}`$ are the chances of a win.

**Theorem 8.**<sup>proof</sup> Take (P). For flat Moraine with no digest, $`\mathsf{Adv}(\mathcal{A}) \le \Psi^2 + \sum_u \mathsf{Adv}^{\mathrm{uf,rec}}(\mathcal{B}_u)`$, with forgers of size $`G + F_0`$ and depth $`D`$. For two layers,

```math
\mathsf{Adv}(\mathcal{A}) \le \Psi^2 + 1.002 \sum_u \Big( \sum_{i \le h} \mathsf{Adv}^{\mathrm{lwe}}(\mathcal{D}_{u,i}) + \mathsf{Adv}^{\mathrm{uf,rec}}(\mathcal{B}_u) + \mathsf{Adv}^{\mathrm{in,rec}}(\mathcal{Z}_u) + \tau \Big) + 2052 U \varepsilon_{\mathrm{S}} ,
```

where $`\mathcal{Z}_u`$ has size $`G + F_0`$ and depth $`D`$ and reads served streams, and $`\mathcal{B}_u`$ has the sizes and depths of Theorem 6. Near category 3, $`p_u^{\mathrm{in}} \le \mathsf{Adv}^{\mathrm{in,rec}}(\mathcal{Z}_u)`$ in Theorem 6.

*Proof.* Take $`K = K_1`$. Both programs pass the moves on $`H_{\mathrm{out}}`$ to $`\mathsf{Rec}`$ unchanged. $`\mathcal{B}_u`$ does so for $`H_{\mathrm{salt}}`$ too, and serves $`H_{\mathrm{mat}}`$ as in Theorem 6, with the second part of $`\mathsf{Rec}`$ for $`O`$. $`\mathcal{Z}_u`$ passes reads of $`H_{\mathrm{mat}}`$ and requests for salts to its challenger. It passes the moves on $`H_{\mathrm{salt}}`$ to $`\mathsf{Rec}`$ under drawn salts, and to its challenger under hashed ones. Each plays an ideal run in world $`u`$ exactly, and then runs $`\mathsf{Ext}`$ as classical work. Section 3 and Lemma 5 give the sums. $`\square`$

Two premises price these games, for programs of size $`G`$ and depth at most $`D`$. Let $`G_{\mathrm{S}}`$ be the gates that $`\mathsf{Sim}`$ would take for a program's calls under the label of trees.

- **(R1)** $`\mathsf{Adv}^{\mathrm{uf,rec}} \le \mathcal{L}(G + G_{\mathrm{S}}) + \mathcal{S}(G, D)`$.
- **(R2)** $`\mathsf{Adv}^{\mathrm{in,rec}} \le \mathcal{I}_\pi(G, D)`$.

Both premises are on [rung 4b](../ideas/ground/assumptions.md). (R1) puts the whole cost of the record on the lattices, and its only assertion is that the record helps no search on SHAKE. If SHAKE were an oracle, [the rule on searches](counted-premises.md#5-searches-and-calls) would prove this, because calls are all it counts. The circuits of Moraine evaluate SHAKE, though, so that argument is not available. In the same way, [Theorem 7 on extraction](aggregate-quantum-extraction.md#7-labels-with-no-place) proves (R2) for a uniform inner hash on whole inputs without advice, on condition that the constraint systems mean what the specification says. Because a challenger can run each game, a program that beats the price of a game refutes the premise.

Under these premises the small forms keep 130.1 (129.4 in the ring form of two layers) and 109.0 at every price $`\pi`$. The levels of the lattice term of (R1) are 148 and 125. A record is also granted by [the three lines of the premise on the inner game](../security/recursion-inner-game.md#the-premise). When streams are served, these lines give a bound at one call per gate, with the ideal terms for advice, and that bound also suffices for the small forms. For the form near category 3, the three prices give 181.8 and 169.8, 181.8 and 166.0, and 167.0 and 143.0, so it needs one of the two higher prices. A player that must read the streams by Lemma 2 takes all two-layer forms down to 110 and 86.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>

## 8. With no free record

Here (P) is not needed, and (F) is read on whole calls. The attacker pays one pass for a call of any kind and length. Let $`l'`$ be the longest call in blocks, $`l`$ for the flat form and 8,200 for two layers.

**Theorem 9.**<sup>proof</sup> Let the run have at most $`D`$ ticks and $`d' \le 2^{86}`$ layers, and let the classical calls on $`K_1`$ come in at most $`d_c \le 2^{56}`$ steps. For flat Moraine with no digest and for two layers there are programs with

```math
\mathsf{Adv}(\mathcal{A}) \le \Psi^2 + 1.005 \sum_u \Big( \sum_{i \le h} \mathsf{Adv}^{\mathrm{lwe}}(\mathcal{D}_{u,i}) + \mathsf{Adv}^{\mathrm{uf}}(\mathcal{B}_u) + \mathsf{Adv}^{\mathrm{in}}(\mathcal{Z}_u) + \mathsf{Adv}^{\mathrm{prf}}(\mathcal{T}_u) + \mathsf{Adv}^{\mathrm{prf}}(\mathcal{T}'_u) + \tau \Big) + 2^{13} U \varepsilon_{\mathrm{S}} ,
```

where the flat form has the terms of $`\mathcal{B}_u`$ and $`\mathcal{T}_u`$ alone. All are plain, except that $`\mathcal{Z}_u`$ reads served streams. With $`G_{\mathrm{S}}`$ at points of 4,688 bits, $`\mathcal{B}_u`$, $`\mathcal{T}_u`$ and $`\mathcal{Z}_u`$ have size at most $`(1 + 2l' + \chi_{\mathrm{P}}) G + G_{\mathrm{S}} + F_0 + 2^{95}`$ and depth at most

```math
D + D' \delta_{\mathrm{S}} + d' (2 (l' + 1) \delta' + \delta_{\mathrm{P}}) + (d_c + d_0) a \delta_{\mathrm{c}}, \qquad d' \delta' \le D .
```

$`\mathcal{T}'_u`$ adds $`t_1 N d' + t_2 Q_q`$ gates and depth $`d' \delta_{\mathrm{T}}`$, and under hashed salts also the gates and depth of Lemma 4 (a) at points of $`2^{24}`$ bits. With no bound on steps the same holds with $`n \delta_{\mathrm{c}}`$ for the last term. Near category 3 the terms of $`\mathcal{Z}_u`$ and $`\mathcal{T}'_u`$ bound $`p_u^{\mathrm{in}}`$ in Theorem 6.

*Proof.* Section 3 and Lemma 5 leave $`p_u^{\mathrm{uf}}`$ and $`p_u^{\mathrm{in}}`$. In each take $`K = K_1`$, and switch to $`\mathsf{Sim}`$ by Lemma 4. The programs of Theorem 8 now run $`\mathsf{Sim}`$ themselves, and read a uniform function $`O`$ in place of the second part of $`\mathsf{Rec}`$. Put $`\mathsf{F}_\kappa`$ for $`O`$. The tester $`\mathcal{T}_u`$ runs the forger with its game. $`\mathcal{T}'_u`$ runs the player with its challenger, whose table it draws and reads by Lemma 2, and whose verdict is a division and one verification. Under hashed salts it also holds $`H_{\mathrm{salt}}`$ in a second $`\mathsf{Sim}`$, at two more switches. So at most five factors $`1 + \eta`$ meet a term, and the errors of a key sum to under $`2^{13} \varepsilon_{\mathrm{S}}`$. Each program keeps the attacker's order of moves. For a layer it runs, on all slots and under controls for kind and length, the sub-layers of $`\mathsf{Sim}`$, the calls of $`\mathsf{F}_\kappa`$, at two passes for each of up to $`l'`$ blocks, and the planted reads. The measurement ends the quantum gates, and $`\mathsf{Ext}`$ adds no depth. $`\square`$

*A plain player.* On the module digest and under drawn salts let the challenger draw $`\kappa`$ with the trapdoor, show both, and take the table of Lemma 3 under $`\mathsf{F}_\kappa`$. Then the same proof gives a plain $`\mathcal{Z}_u`$ at the same levels, and the ideal bounds stay, since they hold at each table whose errors lie in range. In the game of Definition 6 itself the player reads by Lemma 2, and the levels at $`2^{54}`$ steps are 105 and 81.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>

| Form, keys | Steps | first price | second price | one gate |
|-|-|-|-|-|
| flat, 1,024 | $`D/\delta`$ | 130.1; 107.6 | | |
| | $`2^{54}`$ | 129.9; 107.6 | | |
| | any | 104.2; 92.7 | | |
| two layers, 1,024 | $`D/\delta`$ | 130.1; 98.5 | 130.1; 94.5 | 118.1; 72.4 |
| | $`2^{54}`$ | 122.5; 98.5 | 118.5; 94.5 | 95.5; 72.4 |
| | any | 99.1; 87.5 | 97.1; 85.5 | 85.6; 72.4 |
| two layers, 16,128 | $`2^{54}`$ | 118.5; 94.5 | 114.5; 90.5 | 91.5; 70.6 |
| near category 3, 1,024 | $`D/\delta`$ | 145.1; 98.5 | 141.1; 94.5 | 118.1; 72.4 |

**Table 3.** Levels by Theorem 9 at depths $`2^{40}`$ and $`2^{64}`$ with $`d' \le D 2^{-12}`$, and at the three prices in (I).<sup>estimated; [computed](../code/calc/aggregate/quantum-terms.py)</sup> The ring form differs from the module form only where the outer proof binds, at 129.4. Where the inner game binds, the margins' price of an inner call adds 2 bits to the first column under a cap on steps, and 1 bit with none.

*Reading.* [NIST's call for signatures](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/call-for-proposals-dig-sig-sept-2022.pdf), section 4.B.3, suggests a cap on the running time, or depth, of a quantum attack at values from $`2^{40}`$ sequential gates, a year of a quantum machine, through $`2^{64}`$, a decade of a classical one, to $`2^{96}`$. It prices key search on AES-128 and AES-192 at $`2^{157}`$ and $`2^{221}`$ gates over the cap, and [its earlier criteria](https://csrc.nist.gov/projects/post-quantum-cryptography/post-quantum-cryptography-standardization/evaluation-criteria/security-%28evaluation-criteria%29) stood 13 and 12 bits higher. This paragraph reads the first two caps, and the end of the section the third. Each call is at least $`2^{10}`$ deep, so those two caps allow $`D/\delta`$ steps, or $`2^{54}`$ if classical calls may run for the longer time. Under these caps the reductions are larger than the attacker by under 34 and 57 bits, at depths up to $`2^{80}`$.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup> Under the same caps and with no premise on the record, the flat form keeps a margin of 12 bits over key search on AES-128 at 1,024 keys, and of 11 bits at 16,128. With two layers the margin is 5 bits at the first price, and about 1.5 bits both at 16,128 keys and at the second price with 1,024 keys. When each call costs one gate, the two-layer forms fall below key search on AES-128, except for $`D/\delta`$ steps at depth $`2^{40}`$. (R2) is needed for the form near category 3. Under these caps the levels of the PRF terms are 197 or higher for both numbers of keys, and 152 under hashed salts at 1,024 keys.

*With steps uncapped*, a chain of classical calls makes the reduction deeper than the attacker is large, because every call waits on a pass of depth $`2^{20.7}`$ over its bucket. At $`D = 2^{40}`$ the forger's term for one key hits 1 at $`G = 2^{109.2}`$, and at that size a program as large and as deep as the forger is priced to complete the search on the challenges.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup> With this circuit, therefore, no premise on all such programs yields category 1. This marks a limit of the proof and is not an attack.

*At depth* $`2^{96}`$ the record takes the row $`2^{86}`$. An attacker of $`2^{82}`$ gates may then give each slot a layer of its own, so the record grows with the square of its calls, and the reductions of Theorem 9 are 65 bits larger than the attacker, with or without a cap on steps. The flat form stands at 82.2 and two layers at 79.0 at the first price (80.8 and 77.7 at 16,128 keys). That is over the 61 bits of NIST's formula and under the 84 bits of a serial search on AES-128, which [the yardstick](../security/recursion-inner-game.md#security-target-in-gates) takes at this cap. A pass of $`2^{20}`$ gates in exactly $`2^{12}`$ ticks would lift the first two figures to 84.8 and 81.6. Under their premises Theorems 6 and 8 give 90.5 for all small forms. With read memory they give 138.0 for the large flat forms (133.3 on plain circuits) and 137.8 near category 3 at the first price, where AES-192 has 125.<sup>estimated; [computed](../code/calc/terms/aggregate_precomputation.py)</sup>

## 9. Limits

1. *Separate clocks.* Theorem 9 puts every move on a common clock, and with two layers that matters. Let processes run independently, with $`D`$ ticks and $`2^{54}`$ steps on each path alone. A turn is one step after $`\max(1, D 2^{-54})`$ ticks for a process's own gates, and one repeat is $`2^{54} \delta'/D`$ turns and one layer. All paths together fit within about $`2D/\delta'`$ repeats, and so within one clock with twice the layers, $`2^{55}`$ steps and $`4(D + 2^{54})`$ ticks.<sup>sketch</sup> Theorem 9 now gives 129.3 and 106.2 for the flat form (127.0 and 102.7 at 16,128 keys), and 120.7 and 96.9 for two layers. For the two cases of section 8 that are 1.5 bits above AES-128, this gives about 116.7 and 92.9, just below both lines.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>
2. *Honest provers* fall within the attacker's count. In a separate count, their calls on first trees figure among the entries of $`\mathsf{Sim}`$ in each layer. At $`2^{77}`$ such calls ($`2^{51}`$ aggregates in [the classical count](aggregate-costs.md#4-the-part-that-honest-work-sets)), $`2^{54}`$ steps and 1,024 keys, the forger's terms of Theorem 9 are $`2^{-38}`$ at depth $`2^{40}`$ and $`2^{-14}`$ at $`2^{64}`$ when the attacker uses all its layers; the inner terms are $`2^{-28}`$ and $`2^{-4}`$. Up to $`2^{65}`$ and $`2^{70}`$ such calls in the flat form, and up to $`2^{56}`$ and $`2^{60}`$ in two layers, they stay below the line of AES-128 plus $`2^{-50}`$. The calls made by the final check and by $`2^{54}`$ registrations put a fixed part into the term in $`\varepsilon_{\mathrm{S}}`$: $`2^{-157}`$ on held keys in Theorem 9 ($`2^{-159}`$ with a digest, in Theorem 6), $`2^{-115}`$ for two layers and $`2^{-94}`$ on registered flat keys.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup>
3. *Without (P)* Theorems 6 and 8 have larger forgers. Oracles in superposition, or free drops as in (P4), give them up to twice the gates; for the large forms at depth $`2^{40}`$ that means 180.8. Were each end to cost them a whole call, the longest input would give 166.8 and 150.5, beneath both lines of AES-192.<sup>[computed](../code/calc/aggregate/quantum-terms.py)</sup> The step from SHA-512's blocks to whole inputs is [proved for classical calls](aggregate-blocks.md#3-no-advice-and-counted-work) of an ideal cipher; for quantum calls it is a premise.
4. *Counts.* The gate counts of Lemmas 2 and 3 are [read off the steps](../code/calc/aggregate/quantum-terms.py) as written. Idle qubits add nothing to the count. The count ignores how the solvers in ML-DSA's own proof grow, as it does for a stock key.
5. *Scope.* No costs are worked out here for the first form of Theorem 2, the second form of Theorem 3 and unregistered keys. A hashed salt is handled by [the variant of the inner game](aggregate.md#5-two-layers).

The inequalities of section 3 are proved in Lean, which also states the reductions as quantum programs with [exact keyed functions](../lean/Aggregate/Statement/QuantumTables.lean). In the forms that show a digest, Lean [exchanges these for any family](../lean/Aggregate/Statement/QuantumPseudo.lean#L51 "Aggregate.Quantum.Tables.Exchange") at five to nine terms for each key, all but the forger's beside a table that the challenger draws whole. It does not count gates. In this file the programs instead hold records and tables as circuits, which leaves one or two PRF terms for each key.

Beyond the main proof, the file draws on the low-depth quantum circuit for SHA-512 of [Jang et al., 2024](https://eprint.iacr.org/2024/513), Table 6, as a point of comparison for our count of a pass, while the model itself takes only the lower bounds on a pass; the result of [Song and Yun, 2017](https://eprint.iacr.org/2017/509) on NMAC and related keyed chains against calls in superposition, a proved case close to the first reading of (F); the parallel look-up of [Beals et al., 2013](https://arxiv.org/abs/1207.2307), behind Lemma 2; and the depth caps and prices of key search in [NIST's call for signatures](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/call-for-proposals-dig-sig-sept-2022.pdf), by which the levels are judged.
