# A compressed database as a circuit

We construct a circuit for the database of [online extraction](quantum-lift.md#59-online-extraction) that avoids quantum memory at quantum addresses, and we bound its error, gate count and depth. It draws on sections 1, 5.1 and 5.9 of [the quantum lift](quantum-lift.md).

To extract from a hash, a solver records the adversary's queries in a database and updates it in superposition at every layer of queries. [One layout](rime-wider-quantum.md#5-what-the-database-costs) gives each query access to its cell in quantum memory at a quantum address. The circuit here uses no such memory. A high-degree polynomial maps points to buckets of fixed size. Batcher's networks sort the queries of a layer into their buckets. Each named entry is taken out of its sorted bucket, the layer is applied, and the steps are then undone in reverse order. With no addressed memory, each layer makes a full pass over the entries.

Theorem 1 proves that this circuit can be used in place of the database. It makes no oracle calls and needs no assumption. It moves the probability of any event, and the square root of that probability, by a small error. That error arises from buckets that overflow, are hit by too many points at a time or contain two points whose fingerprints coincide, and, where marks are extracted, from two entries carrying the same mark. We count gates following [Jaques and Schanck, 2019](https://eprint.iacr.org/2019/103). Suppose inputs are $`w`$ bits long, values are $`v`$ bits long, and the layers have a cap $`D^\ast \ge 2^{30}`$ taken from Table 1. On a row of the table for this cap, the circuit uses at most $`720(w + v) + 2.2 \cdot 10^6`$ gates for each query in each of the $`D^\ast`$ layers, excluding recorded calls, extractions and look-ups. Corollary 2 converts this bound into the cost to a solver. Certain rows of the [margins for quantum queries](../security/margins.md#quantum-queries) price a database as a circuit, and section 7 identifies which of their charges suffices for this rate.

Within a certain class of circuits, some pass of this kind is unavoidable. Consider a simulator that runs the adversary once as a black box, answers as a random function would, outputs the input behind a digest, and chooses before each layer which stored qubits it touches. For such a simulator, [a lower bound](extraction-cost.md#3-many-steps) of almost a quarter of a gate applies to every triple of stored query, layer and free input bit beyond the digest.

## 1. The machine and the model

**The machine.** An oracle $`G`$ maps *points*, coded one to one in $`w`$ bits, to values of $`v`$ bits. Each point has a cell over the values and $`\bot`$, empty at the start, and $`F`$ is the reflection of section 5.9 of the lift, which exchanges $`\lvert \bot \rangle`$ and $`\lvert + \rangle`$. A *player* (the adversary behind its host) drives four kinds of steps.

- *A layer.* Apply $`F`$ once to each unrecorded cell that a slot names, add the value of its cell to the answer of each slot by exclusive or, where $`\bot`$ adds nothing, and apply $`F`$ again. The host may *disable* a slot, which then takes no part. A slot that takes only some bits of the value adds the others to fresh qubits in the uniform state.

- *A recorded call.* At an unrecorded cell apply $`F`$, measure the cell, give it a uniform value if it is empty, and record it. At a recorded cell return its value.
- *A level of extractions.* The player names a list of distinct marks. For each, measure the least point whose cell holds a value with this mark, or that there is none. A walk down a tree is a sequence of levels.
- *The end.* Measure all cells.

The *database* holds the cells that are not empty, its *entries*. The *history* holds all messages and outcomes. On each branch there are at most $`Q`$ slots in $`D`$ layers, $`n`$ recorded calls, and $`\ell`$ marks in $`R`$ levels. Put $`s = Q + n \le 2^{190}`$. A mark is made of at most $`\tau`$ bits of the point and of the value, at places that the label of the point fixes, and the label is part of it. The marks of one level have one such shape, and a list with several shapes splits into levels. The value at a point meets the mark of a given entry at another point with probability at most $`\delta'`$. A classical query of the adversary counts as a recorded call, or as a slot whose answer is measured.

**The model.** A classical program picks each gate and its qubits from the history. We count gates and classical bit operations at one each, a Toffoli gate at 15 gates in depth 15, and idle qubits at nothing. The price of a gate holds the program's choice of it. This is the gate count of [Jaques and Schanck, 2019](https://eprint.iacr.org/2019/103). Depth is that of the quantum gates. Recorded cells are kept in one of two forms.

- *As a list.* They lie in classical memory, and each slot looks its point up in superposition. This takes $`g_{\rm L}`$ gates, which hold the look-up, the addition of its value, the bit that disables the slot and their clearing. This is the premise on lists in [section 3 of the lift](quantum-lift.md#3-pointwise-reductions), which [(P5)](counted-premises.md#1-premises) states for counted reductions. With no such memory [a plain circuit](aggregate-quantum.md#4-three-circuits), run as for a level that sorts (section 3) with the point in each value, passes over the list in each layer. Put $`M = Q + 1`$.
- *Under a flag.* They stay among the entries, with a bit that switches $`F`$ off. No memory is read at an address in superposition. Put $`M = s + 1`$.

## 2. The theorem

Fix the *load* $`L = 2^{12}`$, $`B = 5620`$ slots in a bucket and fingerprints of $`b = 384`$ bits. Take $`j`$ and the number $`a`$ of *places* from Table 1, and put

```math
N = \lceil M/L \rceil, \qquad k_0 = \max(a, \lfloor N2^{-j} \rfloor), \qquad D' = \min\big(Q,\ D + L2^j(a + 1)/a\big), \qquad p = 2^{-360}, \qquad p' = \frac{1.01\,N\,2^{-j(a + 1)}}{(a + 1)!} .
```

**Theorem 1.** There is a circuit $`\mathsf{Sim}`$ that draws a function $`\varphi`$ at the start, calls no oracle, and serves each player in place of the machine. It may stop a run, which is an outcome of its own. For each event on the player's output, the machine's history and $`\varphi`$, where the machine draws $`\varphi`$ and does not read it, the probability and its root move by at most

```math
2D'\sqrt{k_0p + p'} + 2n\sqrt{p} + 2\sqrt{R(\ell + R)p} + 2\sqrt{Mp} + 2\big(\pi\sqrt{2DQ} + 2\sqrt{2}\,n\big)\sqrt{s\delta'} ,
```

with no last term if $`R = 0`$. Beside the player's own gates, the look-ups and $`2^{32} + 2^{10}w`$ steps to draw $`\varphi`$, it takes at most

```math
c\,(M + L)D' + c_{\rm slot}Q + c_{\rm call}n + \tfrac{B}{L}(M + L)\big((64\tau + 2)\ell + 416R + W\big) + B\big((64\tau + 2)\ell_1 + 16(w + \tau) + 1300\big)\ell
```

gates, with $`W = 2 + b + w + v`$, at most $`\ell_1`$ marks in a level, $`c`$ as in section 6, $`c_{\rm slot} \le 2^{36} + 2^{18.2}(w + v)`$ and $`c_{\rm call} \le 2^{32} + 2^{17.6}(w + v)`$. Where the marks of a level are looked up in superposition, $`g_{\rm L}R`$ and $`g_{\rm L}`$ stand for $`(64\tau + 2)\ell`$ and $`(64\tau + 2)\ell_1`$. Where levels *sort* their marks, $`g_{\rm S}R`$ and 0 stand for them and $`3t_1\ell`$ gates are added. Here $`g_{\rm S} = 2t_2 + 40(\tau + 1)`$, with $`t_1`$ and $`t_2`$ of [the lemma on reading a table](aggregate-quantum.md#4-three-circuits) for $`\ell_1`$ keys of $`\tau`$ bits and values of $`\tau + 1`$ bits. Each level may take its own way, and the terms then add over the levels. For $`w + v \lt 2^{25}`$ the layers take $`D'`$ steps of depth at most $`2^{25.8} + 2^{10.4}(w + v)`$, look-ups apart, and a recorded call has depth at most $`2^{20.3} + 2^7(w + v)`$.<sup>proof; constants [computed](../code/calc/methods/quantum_database.py)</sup>

Let $`D^\ast`$ cap the layers. With the record as a list, the *rate* is the largest value of $`\big(c(M + L)D' + c_{\rm slot}Q\big)/(QD^\ast)`$ over all $`Q`$ and $`D \le D^\ast`$.

| $`D^\ast`$ | $`j`$; $`a`$ | first term of the error, squared, over $`M`$ | rate at 1,536 + 960 bits | at 32,768 + 512 | at 64,784 + 512 |
|-|-|-|-|-|-|
| $`2^{24}`$ | 9; 19 | $`2^{-202}`$ | $`2^{22.5}`$ | $`2^{25.2}`$ | $`2^{26.1}`$ |
| $`2^{30}`$ | 15; 13 | $`2^{-195}`$ | $`2^{21.9}`$ | $`2^{24.7}`$ | $`2^{25.6}`$ |
| $`2^{30}`$ | 15; 15 | $`2^{-233}`$ | $`2^{22.1}`$ | $`2^{24.9}`$ | $`2^{25.8}`$ |
| $`2^{32}`$ | 17; 12 | $`2^{-199}`$ | $`2^{21.8}`$ | $`2^{24.6}`$ | $`2^{25.5}`$ |
| $`2^{48}`$ | 33; 8 | $`2^{-229}`$ | $`2^{21.2}`$ | $`2^{24.0}`$ | $`2^{24.9}`$ |
| $`2^{54}`$ | 39; 7 | $`2^{-228}`$ | $`2^{21.1}`$ | $`2^{23.8}`$ | $`2^{24.7}`$ |
| $`2^{56}`$ | 41; 7 | $`2^{-240}`$ | $`2^{21.1}`$ | $`2^{23.8}`$ | $`2^{24.7}`$ |
| $`2^{86}`$ | 71; 4 | $`2^{-199}`$ | $`2^{20.3}`$ | $`2^{23.0}`$ | $`2^{23.9}`$ |

**Table 1.** Parameters and rates, in gates for each stored query and layer, at $`w + v`$ bits and rounded up. The rate is at most $`720(w + v) + 2.2 \cdot 10^6`$, but $`1050(w + v) + 3.2 \cdot 10^6`$ in the first row and $`820(w + v) + 2.5 \cdot 10^6`$ in the third, where two more places buy a smaller error. At $`n = 2^{100}`$, $`R = \ell = 2^{90}`$ and $`\delta' = 2^{-512}`$ the other four terms have squares of at most $`2^{-158}`$, $`2^{-177}`$, $`M2^{-358}`$ and, for $`Q \le 2^{171}`$ and $`D \le 2^{54}`$, $`2^{-109}`$ ($`2^{-178}`$ at $`Q = 2^{128}`$).<sup>[computed](../code/calc/methods/quantum_database.py)</sup>

## 3. The circuit

**Placing.** Draw a uniform linear map $`u`$ from $`w`$ to 1,024 bits and a uniform polynomial $`P`$ of degree under $`K = B - L + 1`$ over the field with $`2^{1024}`$ elements. Cut $`P(u(x))`$ into a number $`t`$ of 256 bits and a *fingerprint* of $`b`$ bits, and let $`\lfloor Nt/2^{256} \rfloor`$ be the *bucket* of $`x`$. The pair is $`\varphi(x)`$.

**The table.** An *item* holds a bit *present*, the fingerprint, the point and its *cell content*, that is the flag and the value, in $`W`$ bits. There are $`N`$ buckets of $`B`$ slots. A bucket *fits* a set of points if at most $`B`$ of them lie in it, with distinct fingerprints. It lists its items by rising fingerprint, then blank slots of zeros. With the record as a list, the table holds the unrecorded entries only. Each bucket also has $`a`$ places. A place holds a bit *used*, a fingerprint $`f`$, a point and a register for one item, all blank between steps.

**Taking an item out.** For one place and its bucket, let $`e_i`$ and $`f_i`$ be the bit *present* and the fingerprint in slot $`i`$, and $`e_0 = 1`$.

1. Compute $`c_i = e_i \wedge [f_i \ge f]`$ for each $`i`$, and one bit $`\mathit{hit} = \mathit{used} \wedge \bigoplus_i (e_i \wedge [f_i = f])`$.
2. For $`i = B`$ down to 1, swap slot $`i`$ with the register if $`\mathit{hit} \wedge c_i`$.
3. On the new contents, add $`e_i \wedge [f_i \ge f]`$ and $`\mathit{hit} \wedge \neg e_i \wedge e_{i-1}`$ to $`c_i`$. Add the register's bit *present* to *hit*. If it is set, add $`f`$ and the place's point to those in the register.

**Lemma 1.** Let the bucket fit its items, and let an item with the fingerprint of a used place have the point of this place. Then these steps move the bit *present* and the cell content of this point, if it has an item, into the register. They leave the other items in order, and all work bits blank. An unused place changes nothing, whatever the bucket holds.

*Proof.* With no hit nothing is swapped, and step 3 adds the bits of step 1 again. Else let the item stand in slot $`i^\ast`$ and the last item in slot $`i'`$. Then $`c_i = 1`$ exactly for $`i^\ast \le i \le i'`$. The swaps put the blank register into slot $`i'`$, move each later item up by one, and leave the item in the register. Now the slots $`i^\ast`$ to $`i' - 1`$ hold larger fingerprints, slot $`i'`$ is the first blank one, earlier slots hold smaller fingerprints, and later slots are blank and not the first. So step 3 clears each $`c_i`$. $`\square`$

The same gates run backward *put an item in*, if the state that they lead to meets the premises of the lemma.

**A sub-layer.** Since $`F^2 = 1`$ and the addition for a slot reads one cell, a layer is the product of its slots in any order, and each set of slots is again a layer. So cut a layer into *sub-layers* of at most $`k_0`$ slots. Their number is at most $`Q`$, and at most $`D + Q/k_0 \le D + L2^j(a + 1)/a`$, since $`Q \le LN`$ and $`k_0 \ge N2^{-j}a/(a + 1)`$. Sorts and merges are [Batcher's networks](https://doi.org/10.1145/1468075.1468121), where each comparator keeps its bit, and a run backward on unchanged keys clears these bits ([Beals et al., 2013](https://arxiv.org/abs/1207.2307), section 2.1). With the record as a list, a slot at a recorded point first takes the value from its look-up and is disabled.

1. Compute $`\varphi(x)`$ for each slot, and sort the slots, with their inputs and answers, by (disabled, bucket, fingerprint). Mark an enabled slot *first* if its left neighbour has another key. Give each slot the rank of its key among the keys of its bucket, modulo 32, by a scan along the list.
2. Merge the places, under the keys (bucket, rank, 0), with the slots, under (bucket, rank, 1) if first and (bucket, rank, 2) if not, and disabled ones last. Where a place stands before a first slot of its bucket and rank, add 1, the fingerprint and the point into the place. Run the merge backward.
3. In each bucket, take an item out for each place in turn.
4. Merge again, swap the content of each register with a blank cell at the first slot behind it, and run the merge backward.
5. Apply $`F`$ at each first slot whose flag is off. Pass each value on to the slots that repeat its key, by a scan, add it to the answers, and clear the scan. Apply $`F`$ again.
6. Run steps 4 to 1 backward.

A scan combines neighbours along a binary tree, up and then down, into fresh registers, and is cleared by the same gates backward.

**A recorded call** names its point classically. The program looks in its own list of recorded points. If the point is new, it computes $`\varphi`$, takes the item out, applies $`F`$, measures, and draws a value for an empty cell. Under a flag it sets the flag and puts the item in again. Calls that are named at once run side by side in different buckets.

**A level** with $`\ell_i`$ marks. For each slot of the table compute whether it is present and its mark is among these, add this bit to a counter of its bucket, and clear it. Measure the counters, and *stop* the run if they sum to more than $`\ell_i`$. For each bucket and each $`r`$ up to its count, pass along the slots with a running count, add the point and the mark of the $`r`$-th match to a blank register, clear the work bits and measure the register. The answer to a mark is the least point that has it, among those found and those recorded.

A level that *sorts* makes the bits of all slots at once and keeps them. Write the mark of each slot, and a bit that says that it is blank, into fresh qubits. On these run the circuit of [the lemma on reading a table](aggregate-quantum.md#4-three-circuits), for the table that gives each named mark $`\mu`$ the value $`(1, \mu)`$, where this bit alone takes a slot off the table. After the merge the last entry to the left of a present slot is the greatest named mark at or under its own. So the circuit adds its value to a blank register, or nothing if there is none, and a test of equality with 1 and the own mark gives the bit of the slot. Counters and passes read these bits. At the end, also before a stop, clear the bits, run the circuit again, which clears what it added, and clear the fresh qubits.

**The end** measures the table.

## 4. Steps on good states are exact

Let the machine $`\mathsf{M}'`$ differ from the machine at levels. It measures the set $`A`$ of all entries whose marks are named, with these marks, where recorded entries are left out if the record is a list. It stops if $`\lvert A \rvert \gt \ell_i`$, in which case it learns this alone, and else it answers as $`\mathsf{Sim}`$ does.

For a fixed $`\varphi`$ let $`T`$ map a basis state of $`\mathsf{M}'`$ to one of $`\mathsf{Sim}`$. It keeps the player's registers and the history. It writes each bucket that fits its entries as in section 3. It leaves each other bucket blank, and writes its entries into a spare register that no gate touches. It adds the measured counters to the history. After a level with no stop they are a function of $`A`$ and $`\varphi`$, and after a stop they count the matches in buckets that fit. The map is one to one, so $`T`$ is an isometry, and it takes the first state to the first state. Call a basis state *good*

- for a sub-layer, if each bucket that an enabled slot names fits its entries together with the points named in it, and at most $`a`$ points are named in it;
- for a recorded call, if the bucket of the point fits its entries and this point;
- for a level, if the first $`\ell_i + 1`$ entries of $`A`$, or all if there are fewer, lie in buckets that fit;
- for the end, if all buckets fit.

**Lemma 2.** Let $`U`$ be a step of $`\mathsf{M}'`$ and $`V`$ the step of $`\mathsf{Sim}`$, with outcomes written to the history. Then $`VT = TU`$ on good basis states.

*Proof.* *A sub-layer.* On a good state equal keys mean equal points, and the ranks in a bucket run from 1 to at most $`a`$. So both lists of step 2 are sorted, and each named point gets one place. By Lemma 1, steps 1 to 4 lead to the table without the named entries, their cells at the first slots, and work registers that depend on the inputs and $`\varphi`$ alone. Buckets that no slot names have unused places and stay as they are. Step 5 is the layer on these cells. It gives a sum of basis states with the same inputs, whose databases differ at named points only. Each is again good, and steps 1 to 4 take its image under $`T`$ to the present contents of all registers. So step 6 gives this image.

*A recorded call* is Lemma 1, forward and backward, around the step on one cell. *A level.* If $`\lvert A \rvert \le \ell_i`$, all of $`A`$ lies in the table, so the counters are those of $`A`$, and the passes measure its points and marks, in an order that $`A`$ and $`\varphi`$ fix. Else the counters sum to more than $`\ell_i`$, and both stop. All gates use the table as a control, so the work bits that a level keeps are functions of the table, and they are cleared after the measurements. *The end* is clear. $`\square`$

## 5. The error

**Lemma 3 (chances).** Fix a set $`S`$ of at most $`M`$ points and a point $`x \in S`$, with no regard to $`\varphi`$. The bucket of $`x`$ fails to fit $`S`$ with chance at most $`p`$. If $`u`$ is one to one on $`k_0`$ points, some bucket holds more than $`a`$ of them with chance at most $`p'`$.

*Proof.* Two points of $`S`$ meet under $`u`$ with chance under $`M^22^{-1025} \le 2^{-643}`$. Else the values of $`P`$ at any $`K`$ of them are uniform and independent. A bucket has chance at most $`(1 + 2^{-77})/N`$, and we drop this factor, whose $`K`$-th power moves no bound. Let $`X`$ count the other points in the bucket of $`x`$. For $`k = B - L`$, the event $`X \ge B`$ gives $`\binom{X}{k} \ge \binom{B}{k}`$, and the mean of $`\binom{X}{k}`$ is at most $`L^k/k!`$. So its chance is at most $`L^kL!/B! \lt 2^{-366}`$. Two points with one fingerprint lie in this bucket with chance at most $`(L^2/2 + L)2^{-b} \lt 2^{-360.9}`$. These three sum to less than $`p`$. For the second claim, a union over buckets and sets of $`a + 1`$ points gives $`N(k_0/N)^{a+1}/(a + 1)!`$, where $`k_0 \le N2^{-j}`$ unless $`k_0 = a`$. $`\square`$

*Proof of Theorem 1, from $`\mathsf{M}'`$ to $`\mathsf{Sim}`$.* Run both along one history, with vectors $`\psi`$, which does not depend on $`\varphi`$, and $`\Psi_\varphi`$. On a history of $`\mathsf{Sim}`$ that is no image under $`T`$ we have $`\psi = 0`$, and $`\mathsf{Sim}`$ ends a run that passes a cap. Put $`\Delta^2 = \mathbb{E}_\varphi\lVert \Psi_\varphi - T\psi \rVert^2`$, and let $`\Pi_\varphi`$ project on the basis states that are not good for the next step. The player's own steps commute with $`T`$. By Lemma 2, $`V\Psi_\varphi - TU\psi = V(\Psi_\varphi - T\psi) + (VT - TU)\Pi_\varphi\psi`$, so a step raises $`\Delta`$ by at most $`2(\mathbb{E}_\varphi\lVert \Pi_\varphi\psi \rVert^2)^{1/2}`$.

Each entry of the table was named by an earlier slot or, under a flag, by a recorded call. So the entries and the points that the step names are at most $`M`$ points, which the basis state fixes. By Lemma 3 a basis state is not good with chance at most $`k_0p + p'`$, $`p`$, $`(\ell_i + 1)p`$ or $`Mp`$, for the four kinds of steps. [The two inequalities of the lift](quantum-lift.md#51-tools) add these gains down the tree, with $`\sum_i \sqrt{\ell_i + 1} \le \sqrt{R(\ell + R)}`$. At the leaves an event is a projection that commutes with $`T`$, and the joint states over $`\varphi`$ are unit vectors at distance $`\Delta`$. This gives the first four terms.

*From the machine to $`\mathsf{M}'`$.* With $`R = 0`$ they are equal. Call a database *clean* if no two entries, recorded ones included, have one mark. On a clean database $`A`$ has at most $`\ell_i`$ entries, and the answers fix it, so both machines take the same step. Let $`\Phi`$ be the run that projects on clean databases after each layer and each recorded call. It is one run for both machines, since levels are diagonal. A step $`U`$ raises the distance of either machine to $`\Phi`$ by at most the norm of the part of $`U\Phi`$ that is not clean. [The form of Binding with depth](quantum-lift.md#59-online-extraction), at $`\rho = s\delta'`$, bounds this norm by $`\pi\sqrt{2k\rho}\lVert \Phi \rVert`$ for a layer of width $`k`$ and by $`2\sqrt{2\rho}\lVert \Phi \rVert`$ for a recorded call. So each machine ends within $`(\pi\sqrt{2DQ} + 2\sqrt{2}n)\sqrt{\rho}`$ of $`\Phi`$. $`\square`$

## 6. Gates and depth

| Part | Gates | Depth |
|-|-|-|
| taking an item out | $`Bx + x_0`$, with $`x = 17W + 114b + 160`$ and $`x_0 = 15(b + w) + 20`$ | $`102B + 32W + 106b + 100`$ |
| a comparator on keys of $`h`$ bits in records of $`W'`$ bits, one way | $`102h + 19W'`$ | under 730 for $`h \le 2^{10}`$, $`W' \lt 2^{26}`$ |
| a merge of $`m`$ places with $`k \le m`$ slots | $`(m + k)\lceil \log_2 k \rceil/2 + m`$ comparators | $`1 + \lceil \log_2 m \rceil`$ comparators |
| a sort of $`k \le 2^Y`$ slots | $`kY(Y + 3)/4`$ comparators | $`Y(Y + 1)/2`$ comparators |
| $`\varphi`$, made and cleared | $`2(2^{10}w + 17 \cdot 2^{20}K) + 2^{22.8}`$ | $`2w + 2^{22.7}`$ |
| $`F`$ under a control | $`46v + 60`$ | the same |

**Table 2.** The parts of the circuit.

*An item.* A swap under a control takes 17 gates for each bit. For a slot, write $`f_i \oplus f`$ into fresh bits (4 gates a bit, made and cleared). A chain from the lowest bit carries $`[f_i \ge f]`$ at 18 gates a bit and $`[f_i = f]`$ at 17, each made and cleared. Step 1 takes both chains and step 3 the first, which gives $`74b + 40b`$, and the gates on single bits stay under 160. The chains of all slots run side by side. The swap of bit $`r`$ in slot $`i`$ waits only for bit $`r - 1`$ of this slot and bit $`r`$ of the slot before, so the swaps have depth $`17(B + W)`$. The gates that share *hit*, a bit of $`f`$ or a neighbour's bit add $`85B`$, and clearing the register $`15(b + w)`$. The script builds this circuit gate by gate, runs it on all small buckets, and checks both counts.

*Networks.* A comparator forms *less* and *equal* for each bit and joins them along a tree, at 51 gates a bit each way and depth $`62\lceil \log_2 h \rceil + 41`$. It spreads its bit by a tree to control the swap. The counts of comparators follow from Batcher's recursion, by induction.

*Placing.* A linear map from $`m`$ to $`m'`$ bits takes at most $`mm'`$ gates in depth $`\max(m, m')`$. A product in the field takes $`2^{20}`$ Toffoli gates in depth $`30 \cdot 2^{10}`$ and one linear map. The powers of $`u(x)`$ come from a tree of depth $`\lceil \log_2 K \rceil`$, each is multiplied by its coefficient in a linear map of its own, a tree adds the results, and the bucket takes at most 192 additions. The matrices of these maps are computed once. For $`F`$, apply Hadamard gates to the value if the cell is present, flip the bit *present* if the value is zero and the control is set, and apply them again.

*The sum.* Put $`Y = \lceil \log_2 k_0 \rceil`$ and $`h = 200`$, the length of a key in a merge. A sub-layer takes and puts $`a`$ items in each bucket, and makes eight passes of a merge, four on fingerprint and point and four on cell contents. After each of the four forward passes it tests neighbours for equal keys, at $`34h + 60`$ gates, and acts. So each of the $`N \le (M + L)/L`$ buckets costs $`cL`$ gates, where

```math
c = \frac{a}{L}\Big(2(Bx + x_0) + \big(\tfrac{Y}{2} + 1\big)g_1 + g_2\Big), \quad g_1 = 816h + 76(2h + b + w + v + 3), \quad g_2 = 144h + 240 + 34(b + w + 1) + 38(v + 2) .
```

A slot pays for $`\varphi`$, two passes of the sort on keys of 577 bits, its part $`Yg_1/2 + g_2`$ of the merges, the marks, two scans and two turns. The depth of a sub-layer is the sum of the depths of these parts. A recorded call pays two passes over a bucket, one turn, $`\varphi`$ in bit operations, and searches in the program's lists.

A level compares the mark in a slot with each named mark, at $`32\tau + 1`$ gates made and as many cleared, and adds to a counter of 13 bits at 416. A pass for one match makes the same comparisons. It runs the count up to the measured counter, which then clears it, tests it against $`r`$ at each slot, at under 1,300 gates for both, and adds point and mark at 15 gates a bit. The sixteenth gate pays for a search on the list. A level that sorts runs the circuit for the table twice on all $`BN`$ slots. The fresh qubits of a slot take one gate a bit and the test of equality 19, each made and cleared, and the program sorts the named marks in under $`t_1`$ steps for each. [The script's module](../code/calc/methods/_database_costs.py) sums these parts. All sums are affine in $`w`$ and $`v`$, and the script checks the closed bounds on their coefficients.

## 7. What a solver pays

**Corollary 2.** Let a game hold one database with the record as a list, and meet the counts of section 1 with $`D \le D^\ast`$. Put $`\mathsf{Sim}`$ in place of the machine. Then the root of the chance of a win moves by at most the error of Theorem 1. A solver that plays this game, for a search problem or a decision problem, keeps its calls and layers on all oracles. Its gates grow by at most the rate times $`D^\ast`$ for each query, beside the look-ups, the draw of $`\varphi`$ and the terms for recorded calls, levels and the end.<sup>proof</sup>

*Proof.* The game with its adversary is a player, and a win is an event. $`\mathsf{Sim}`$ calls no oracle. In a layer that also has slots on other oracles, serve these in one layer, and then the sub-layers. $`\square`$

In view of this, a proof makes the replacement once, in the last game preceding its reductions to the problems, and $`\mathsf{Sim}`$ runs in both games of such a reduction. A later step that needs the machine again can return to it through a second replacement. Squared, the first error term is less than $`Q2^{-194}`$. That is 23 bits lower than the probability $`Q2^{-171}`$ at which a stock ML-DSA-65 key is priced. If the squared term were the only contribution, it would correspond to a level of 215 bits. Where the other terms are priced higher, as with ML-DSA-87's format, this term dominates. There, the factor and power of a Rényi step can take it below the level of a stock key. With $`D^\ast = 2^{30}`$, the third row of Table 1 lowers it to less than $`Q2^{-232}`$. The last term is at most twice the square root of Binding with depth. When $`\delta' \le \delta`$ and $`\ell \ge 2.5D + n`$, it is also below the corresponding quantity for Gentle. Labels go into one table whose width is that of the longest point, and a second database's rate is added to the total. The four points that follow relate to [the margins](../security/margins.md#quantum-queries) that price a database as a circuit.

*The rate.* Such a row scales the adversary's work of $`2^{21}`$ gates on a query by $`2^{C - 22.7}D`$. The resulting charge is $`2^{C - 1.7}`$ gates on each stored query in each layer. This is enough to pay for the circuit if $`C`$ is not below the value in Table 3. According to the first two columns of Table 3, $`C = 27.51`$ covers entries of up to 79,000 bits, 27.11 up to 59,000 and 26.7 up to 44,000. With two tables holding entries of 74,219 and 1,167 bits, the value needed is 27.48. [Rime with earned responses](rime-earned-properties.md#7-quantum-queries) uses the third row of Table 1. On that row the first column grows by at most 0.21, and $`C = 27.11`$ is enough for up to 51,000 bits and 26.73 for up to 38,000.

| $`w + v`$ | $`D^\ast = 2^{30}`$ | $`2^{54}`$ | $`2^{24}`$ | $`2^{48}`$ |
|-|-|-|-|-|
| 2,496 | 23.6 | 22.8 | | |
| 5,200 | 24.2 | 23.3 | | |
| 33,280 | 26.4 | 25.5 | 26.9 | 25.7 |
| 37,136 | 26.5 | 25.6 | 27.1 | 25.8 |
| 49,520 | 26.9 | 26.0 | 27.4 | 26.2 |
| 65,296 | 27.3 | 26.4 | 27.8 | 26.6 |
| 76,800 | 27.5 | 26.6 | | |

**Table 3.** The least $`C`$, for values of 512 bits and rounded up. The first two columns are for an adversary that pays one permutation for a query, at the depths $`2^{40}`$ and $`2^{64}`$. The last two are for one that absorbs its whole input of 30 to 64 blocks, and so makes fewer layers.<sup>[computed](../code/calc/methods/quantum_database.py)</sup>

*The price affected.* Under [premise (P6)](counted-premises.md#5-searches-and-calls), gate counts are set against the lattice prices. The search among challenges is measured in calls and layers on the hash, which Corollary 2 preserves. This confines the database's effect to the lattice prices, and a row that also charges the search gives lower figures than (P6) does. The premise models the hash as an oracle. It does not extend to a game where a circuit computes the hash, as happens in Moraine.

*Calls of honest parties.* If the record is a list, these calls add nothing to a layer except the look-up, which these rows count as free. With the record under a flag, each costs $`c`$ in each sub-layer, like a stored query. In either form, each call carries a one-off cost $`c_{\rm call}`$, which is $`2^{32}`$ to $`2^{34}`$ gates at the lengths of Table 1. That cost is independent of $`Q`$ and adds to [a reduction's own work](../security/margins.md#the-work-of-the-reductions). For $`2^{96}`$ to $`2^{104}`$ calls under the labels of the database, it totals $`2^{128}`$ to $`2^{138}`$ gates.

*Walks.* If every slot is compared with every mark, the levels jointly cost $`(B/L)(64\tau + 2)\ell`$ gates for each entry. Take entries of 8 kB. A level then costs no more than a sub-layer if it names at most 461 marks of 1,024 bits at $`D^\ast = 2^{30}`$, or 248 at $`2^{54}`$. A list longer than that is sorted. Sorting costs $`2^{27.3}`$ gates for each entry with $`2^{25}`$ such marks, and $`2^{30.4}`$ with $`2^{80}`$. At the two caps, this is as much as 4 and 8 sub-layers, or 34 and 62. At these costs, a handful of long levels, for example those of one walk at each corruption, need no look-up: $`2^{10}`$ of them cost less than $`2^{16}`$ sub-layers. A row that counts many long levels as one layer each must either pay these factors or fall back on the look-up with $`(B/L)(g_{\rm L} + 416) \le c`$. At this length, that condition means $`g_{\rm L} \le 2^{23.9}`$. Each mark also needs one pass over a bucket. The pass costs less than $`2^{34}`$ gates when a level has 16 marks or sorts, and these passes also add to the reduction's own work.<sup>[computed](../code/calc/methods/quantum_database.py)</sup>

**Limitations.** At these lengths, and for a call of depth $`2^{10}`$, the circuit is 15 to 17 bits deeper in the layers than the adversary it works for. The depths of successive recorded calls are summed. Corollary 2 therefore quotes the lattice prices without a depth cap, as the margins do, and cannot be applied to a problem priced at the adversary's depth cap. [Theorem 9 on Moraine](aggregate-quantum.md#8-with-no-free-record) keeps the record under a flag, includes the added depth in its count, and prices such problems to match. Values are of fixed length. Marks that need to be computed, and slots that add another map of the value, lie outside the count. The classical program is given random-access memory, and idle qubits cost nothing. The table alone holds $`BNW`$ qubits, $`2^{12}`$ to $`2^{16.5}`$ for each stored query at the lengths of Table 1, and no cap on qubits is set. Jaques and Schanck give a second count, depth times width, which pays for idle qubits. At the caps $`2^{30}`$ and $`2^{54}`$ the table and the depth of a sub-layer give about $`2^{37}`$ to $`2^{43}`$ in that count for each stored query and layer, before work qubits, which is 16 to 18 bits above the rate.<sup>[estimated](../code/calc/terms/product_form.py)</sup>

*Background.* The database is the compressed oracle from [Zhandry, 2019](https://eprint.iacr.org/2018/276). [Don, Fehr, Majenz and Schaffner, 2022](https://eprint.iacr.org/2021/280) give a simulation of it on a sorted list in time quadratic in the number of queries. Parallel access to quantum memory by means of reversible sorting networks was proposed by Beals et al. The sub-layers on this page develop that idea together with Batcher's networks. [A second layout](rime-wider-quantum.md#5-what-the-database-costs) is meant for machines that do have quantum memory at quantum addresses.
