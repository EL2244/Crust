# Frazil for large groups with absent holders

In [Frazil for large groups](frazil-large.md) ("the base"), one absent holder is enough to stall preparation. Here preparation goes ahead with any $`2f + 1`$ or more of the $`N`$ holders, on as many slots as that many holders support, and a batch of attempts takes any $`T`$ or more preparers. By Theorem 4, the forgery bound of the base also covers this form under static corruption and classical queries, whether the holders generate the key or a dealer does, with a term added for repairs. With seats (section 5) it is a sketch. The form aborts without naming a cheater, and it offers no refresh. The pieces below are defined in this file, and [the engine for large groups](seed-engine-large.md) ("the engine"), [its specification](../specs/large-engine.md), [the robust form](tables-large-robust.md), [the form for few signers](tables-large-alone.md) and [the proof of the variants as specified](frazil-variants-as-specified.md) all build on them:

- the engine on any set of preparers (section 1);
- the stored key, its load and the items (section 2);
- key generation (section 2 and Table A);
- the steps after the message, with their lemma (section 3);
- the bound on forgery (section 4);
- repair of a holder that was absent (section 5);
- a third form for absent holders, which [the crate](../code/frazil-large/README.md) implements (section 7).

Symbols are as in the base and the engine, and only the changes are stated. Tables A to D pair each input of a party with the test applied to it.

In the base, the wires that hold the key have a degree suited to one number of slots. Here the key is stored on single wires, which suit any number of slots, and each batch loads it onto the batch's slots with one masked opening. A new shape of wires (section 2) puts a block of coefficients of the key on each wire, which shortens this load. Bytes are saved by two other changes. Each signer tests the point it holds, which is why the number of the test carries no MACs. No test is applied to the masks of the response.

## 1. The engine on any set of preparers

**Setting.** The profile fixes $`N`$, $`f`$, the points of all holders and slots $`a_1, \dots, a_{\kappa_{\max}}`$, with $`N + \kappa_{\max} \le 2^w`$. A request names a set $`L`$ of $`M`$ holders, its preparers, and a number $`\kappa`$ with $`M \ge 2f' + 1`$ for $`f' = f + \kappa - 1`$. Its slots are the first $`\kappa`$, and $`\mathsf{rid}`$ hashes both. Public rules give codes, information sets, dealers, the mix, aims, panels and turns from $`L`$, $`\kappa`$ and $`\mathsf{rid}`$. A wire keeps the $`L`$ and $`\kappa`$ of its batch. **A program reads a carried or lasting wire only if all preparers hold it, its degree is at most $`f'`$, and the slots that it reads are among those of the wire.**

**Inputs.** Tables A to D list the steps of this file, and those of the base and the engine whose inputs change, in the readings of [the definitions](../specs/definitions.md). All other steps read as there, with $`L`$ for all holders. The *description* of a party is the profile, which names one dealer or none, with the holders and their authentic ML-KEM keys. Sets stand in the order of the holders' numbers. Each message after a request also names its run, batch, list or repair, which the party picks among those that are open in its memory. **A refusal ends this run, batch or repair and drops its values from memory, and it closes a list as in the base. What a party has written to its store stays.** The coordinator holds no secret, and gives out only a signature that Verify accepts.

Pair keys come from [runs](cores-joined.md#1-the-joined-protocol) on sets of holders. In a *star run* only the pairs that meet a named set get keys, and its name hashes this set. A request names a list of runs, which stands for the set-up. For each peer a party *chooses* one run of the list by Table B, **in the act in which it forms $`\mathsf{rid}`$ or $`d_1`$, and keeps it for the batch, its Commit or the list.** The engine's tests are read with $`\kappa \ge 1`$ under (e) below, and Table B replaces its test on the holders of the run. **The label of a layer key names the run of its pair in place of the set-up,** so a pair has one layer key for each run and $`\mathsf{kid}`$. Two ends that read different runs hold independent keys, so their MACs fail and their pads do not cancel. A set-up of group keys serves the sets $`L`$ inside its list.

The proof picks one set $`C^+ \supseteq C`$ of $`f`$ holders for all batches. Its members outside $`L`$ get no point, and we read each wire at their points all the same. Put $`n' = \lvert L \setminus C^+\rvert \ge M - f`$. A word *vanishes on* $`C^+`$ if its columns in $`L \cap C^+`$ are zero and its wires are zero at all points of $`C^+`$.

**New forms.**
- (e) *One slot.* At $`\kappa = 1`$ a program has drawn sources only, and no input, link or tie.
- (f) *Low wires.* A wire on the first $`\kappa' \le \kappa`$ slots has degree $`f + \kappa' - 1`$.
- (g) *Lifts by values.* Both messages of a lift may go by values, under pads, from a panel of $`2f' + 1`$: $`\mathsf{out}_b(L_{j,s}(\varphi + \varrho)(j))`$ over $`\mathbb{E}`$, and $`\mathsf{out}_b(L_{j,s}(\varrho^2 + \varrho)(j))`$ modulo $`2^m`$. Then $`\varrho`$ is a drawn source, and there is no cover.
- (h) *Any trace.* A term of a place by values and of a row may be $`\mathrm{Tr}(\eta xy)`$ for any public $`\eta \in \mathcal{P}`$, and one value may sum such terms over several slots, each with its weight $`L_{j,s}`$.
- (i) *Untested wires.* A drawn source of residues on $`\kappa'`$ slots may have any degree $`f + \kappa' - 1 \lt M`$, on pair keys, **if no place reads it.** It has no row and stands in no test of form that a party makes. A list that sums such wires under a blind of their degree may leave with Form, for the coordinator only. The functionality draws its $`h`$, and the adversary names any $`\mathsf{o}(j)`$ for each honest $`j`$.
- (j) *No row.* If all wires of a batch are drawn sources whose domain is the whole module, the batch ends with Form. A party passes when this list passes, and keeps the digest of the second echo as the last one. The test of form may also sum lasting wires, **if the keys of the batch never show.**
- (k) *Whole codes.* A code of sources whose domain is a module over $`\mathcal{P}`$ may mix single words, by a lift of $`[\mathbf{I} \mid \mathbf{V}]`$ to $`\mathcal{P}`$.

**Proposition 1.** Theorem 6 of the engine, with its forms (a) to (d) and layouts, holds over all batches on all such $`L`$, $`\kappa`$ and lists of runs, under (e) to (k), with the same error.<sup>proof</sup>

*Proof. The supply.* Fix a dealer outside $`C^+`$, its list and the streams of $`L \cap C^+`$. As in Lemma 2 there, the word is uniform in a coset of the words that are zero on these columns. A wire has $`f`$ free values beside its slots, so on this coset its values at $`C^+ \setminus L`$ are uniform. Draw them and count them as known. The word is then uniform in a coset of the words that vanish on $`C^+`$, and these have the three properties in (K), with $`n'`$ as above. The lemmas on the wedge read $`L \cap C^+`$ only. At least $`M - f`$ dealers lie outside $`C^+`$. So Lemma 2 stands.

*The rest* reads $`n'`$ through $`n' \ge f' + \kappa`$ only, and panels lie in $`L`$. A batch that fits gives each $`\mathsf{o}`$ as a polynomial, whose values at $`C^+`$ are the points that the simulator names. Those of lasting wires are given on all of $`C^+`$, so forms are known on $`L \cap C^+`$. Each honest pair has a hidden key in each run, by [Lemma 1 on pair keys](cores-joined.md#4-the-theorem), and $`\mathsf{rid}`$ fixes the list of runs. The simulator is told which run each end reads, and (P1) is read for ends on one run.

(e) The bound $`\kappa \ge 2`$ serves only the count of an owner's honest peers in Lemma 4. (f) Such a wire enters the test of form with a raised entry, as the engine says, and its code has (K). (g) The honest terms for a bit sum to the parity of the piece plus values that do not read it, by Lemma 3 (b). Those for the square sum to the vector in the proof of Lemma 3 (d). Rows and the order of matched places do not change. (h) Put $`\omega \otimes \eta`$ into $`\Omega_s`$. No lemma reads the form of $`\eta`$, or that the terms of a value lie in one slot. (i) Lemma 2 is all that is claimed. The list is uniform by its blind, on one view, as in Lemma 4, and nothing else reads these wires. (j) A view is true if it fits. By Lemma 4 a pass needs fit and the points of all honest parties under one digest. Lasting wires fit by (P3), and $`b_y`$ hides them. (k) The minors of the lift are units. □

## 2. The key, its load and the items

The profile has $`T \ge 2f + 1`$ and $`2T - N \gt f`$, and a signer set $`S`$ is any set of $`T`$ holders. It admits $`M = T`$, **and lists there, for some $`\kappa`$, a $`\kappa_z \le \kappa`$.** For each $`M`$ and $`\kappa`$ that it admits, it fixes the forms of gates, of lifts and of turns, $`\lambda`$, the panels $`T_1, T_2 \le M`$, the digits $`r_{\rm w}`$ and the variances, under the conditions of the base. Write $`\mathcal{P} = \mathsf{A}[\mathsf{Y}]`$ modulo a polynomial of degree $`w`$, and $`\mathsf{co}_i`$ for the coefficient of $`\mathsf{Y}^i`$, which is a trace. A *whole* wire holds $`w`$ values, one in each coefficient.

**The stored key** has single wires only: $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$ on whole wires over $`\mathcal{R}_{17}`$, $`\Gamma`$ on whole wires over $`\mathcal{R}_{64}`$, and $`\mathbf{s}_1`$ modulo $`q`$. These take 10.7 kB. The ideal step of the base gives these points in place of its own. In [the run of key generation](frazil-large.md#5-key-generation-and-the-joined-bound) the places for turns go, and three places by values are new. The first batch also keeps $`s + 4`$ and $`\Gamma`$ on single whole wires over $`\mathcal{R}_{64}`$, and the second also keeps $`e - 4 - r`$ for $`\mathbf{s}_1`$ on single wires. The party takes 4 off the first and cuts it to 17 bits, stores these three with a fresh own key and all public values and names that the base stores, and erases the rest. The run may have any $`L`$ with $`\kappa \ge 2`$, and both batches and all four lists have one $`L`$, one $`\kappa`$ and one list of runs. $`\mathsf{kid}`$ fixes all $`N`$ holders. Proposition 6 there stands, since the new places are kept under masks of their own and have true rows at a pass. A dealer draws one polynomial of degree $`f`$ for each wire. With the key it may give sets of turns, each bundle uniform of degree $`d_z`$ given its slots, under the name $`H'(\mathsf{turns}, \mathsf{kid}, \kappa_z)`$.

**A set of turns** is an output of a batch under $`\mathsf{kid}`$, and one such batch follows key generation. The request names $`\kappa_z \le \kappa`$, a power of 2 with $`d_z = f + \kappa_z - 1 \lt T`$. Each value of each turn is kept by values, from the stored $`\mathbf{s}_1`$ modulo $`q`$ and a panel of $`d_z + 1`$, under drawn low masks on $`\kappa_z`$ slots. Its name is the last digest of the batch, and a party may store several sets. The batch may also load $`\mathbf{s}_1`$ on equal slots and then keep the turns by elements, as step 3 of key generation in the base does, with bundles that aim at low wires. **In both forms a set has degree $`d_z`$.** With turns of degree $`f'`$ beside a low $`\pmb\mu`$, 4, 8 and 16 ordinary releases give the key at 17 of 25, 34 of 50 and 67 of 100, beside $`f`$ cheaters, by linear algebra alone on points modulo $`q`$; turns of degree $`d_z`$ give none.<sup>[measured](../code/calc/security/attacks-tables-absent-turns.py)</sup>

**The polynomial shape.** Let $`\mathsf{D}_m`$ be the span of $`1, \mathsf{Y}, \dots, \mathsf{Y}^{m-1}`$, and put $`\lambda' = w + 1 - \lambda`$. A product of elements of $`\mathsf{D}_\lambda`$ and $`\mathsf{D}_{\lambda'}`$ has degree under $`w`$, so it needs no reduction and holds a piece of a convolution. Cut each polynomial of $`\mathbf{x}_1`$ and $`2\mathbf{x}_2`$ into blocks of $`\lambda`$ coefficients, $`X_A = \sum_ix_{\lambda A + i}\mathsf{Y}^i`$, and each polynomial of the key into blocks of $`\lambda'`$ in reverse order, $`K_B = \sum_is_{\lambda'B + \lambda' - 1 - i}\mathsf{Y}^i`$, with zeros past coefficient 255. **The domain of a last block is the span of the powers that hold coefficients up to 255.** Then $`\mathsf{co}_m(X_A K_B)`$ sums the terms $`x_as_b`$ of these blocks with $`a - b = \lambda A - \lambda'B - \lambda' + 1 + m`$. So each coefficient $`u_t`$ is a sum of values $`\pm\mathsf{co}_m(X_A K_B)`$, over all blocks with $`a - b \equiv t`$ modulo 256, and with the minus sign for $`a \lt b`$. The key fills $`11\lceil 256/\lambda'\rceil`$ wires in place of 2,816, which is 572 at $`w = 8`$ and $`\lambda = 4`$.

**A batch of attempts** runs the program of the base, with four changes.
1. *Load,* in round 2. Each coefficient of the key is kept by values, from the stored wires and a panel of $`f' + 1`$, under drawn masks with equal slots in $`\mathsf{D}_{\lambda'}`$. This gives the wires $`K_B`$.
2. The place that keeps $`\mathbf{x}_1`$ and $`2\mathbf{x}_2`$ aims at $`\mathsf{D}_\lambda`$ in each slot, so that each slot holds one block $`X_A`$. Read $`\mathsf{co}_i`$ for $`\mathsf{out}_b`$ in Commit.
3. Each $`u_t`$ is kept by values, from a panel of $`2f' + 1`$, in a coefficient of a single whole mask.
4. $`\pmb\mu`$ lies on untested wires with $`\kappa_z`$ slots, for a power of 2 that the request names, with $`d_z \lt T`$ and $`d_z \lt T_1, T_2`$. It may exceed $`\kappa`$, up to $`\kappa_{\max}`$.

*With public lifts* the lifts take public replies, $`\mathbf{x}`$ is not kept, and the load gives plain wires with equal slots. The places for $`u`$ and the centres $`a_j`$ of Commit then read the lifted values as terms in the wires $`\varrho`$, with the public factors of their slot and lane. Kits may take public lifts too. The gates of attempts and of kits, and the place that keeps $`\mathbf{x}`$, may also go by values, from a panel of $`2f' + 1`$ and under drawn masks of their own. The rest of a kit is that of the base. A load may be kept for later batches under this $`\mathsf{kid}`$ with the same $`\kappa`$ and form. **It is then an item, each wire has the address (load, polynomial, block, shape, $`\kappa`$), and a program names it.** It may cross lists of runs. A kept load is the one kind of item that later batches read, any number of times, so its wires and turns are lasting from their pass on. It lies in memory, takes no mark and stands in no list.

An item keeps its $`L`$, $`\kappa`$ and $`\kappa_z`$ with its addresses. Under public lifts the rule on erasing $`\mathbf{x}`$ reads on the wires $`\varrho`$. A holder outside $`L`$ does not hold the item, and so counts it as spent. So the honest members of $`S`$ lie among the preparers of each item and among the holders of the set of turns that a list names. In $`\varpi`$ the factors of the whole wires of $`u`$ and $`\Gamma`$ pick their coefficients.

**Table A.** Keys, runs, the first key and the store. Seats and ranks are those of section 5. Echo and mark give a first key its marks, which a report needs.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| draw a key | number and rank | trusted | from the operator; they form the label; the key is shown only after it is written |
| take a description | all fields | trusted | once; from outside the protocol; the profile meets all conditions of this file, the base and the engine; at rank 1 its own keys stand at its number; its rank is at most the cap $`r_{\rm key}`$ of the profile, which is 1 where it admits no seat |
| admit a seat | number, rank, key | trusted | authentic for this label; the rank lies above the one that it holds for this number and is at most $`r_{\rm key}`$; written at once |
| join a run | members; the set of a star run | picked | holders, itself among them; the set lies among the members |
| | keys of the members, name | formed | the key of the highest rank that it holds for each; the name hashes members, keys, set and salts |
| | salts | free | one for each member; its newest stands at its place, as in the base |
| | ciphertexts, MACs | as the base | from the members with which it gets a key |
| join a set-up of group keys | members and one run | picked | holders, itself among them; it has stored the run, which holds its pair with each member and lists no lower rank than it holds; all else as the base |
| take a dealt run or set-up | all fields | as the base | (S2), from the dealer whom the profile names; it keeps the ranks **that the deal names** |
| admit a run or set-up | name, origin and use | trusted | its caller, by (S1), for one $`\mathsf{kid}`$, or ahead for **one key generation or one deal,** or a repair of one $`\mathsf{kid}`$; a set-up with the run that it names; stored |
| key generation | salt, first request | picked | as in Table B, where the description stands for $`\mathsf{kid}`$, so the profile admits $`M`$ and $`\kappa`$; $`\kappa \ge 2`$ |
| | $`L`$, $`\kappa`$, runs and keys of the second batch and the lists | formed | those of the first batch |
| | all other fields and replies | as the base | with dealers of rows and listed points from $`L`$ |
| store a generated key | none | formed | after list 4; what section 2 names, $`L`$, and the runs that it chose, in their order, with the set-up, **which are now admitted for this** $`\mathsf{kid}`$ |
| take a deal | the dealer | tested | the far end of the link, by (S2), is the dealer whom the profile names |
| | salt, $`\rho`$, $`\mathbf{t}`$, $`L`$, points, sets of turns | trusted | one message, as the base; $`L`$ holds it; it forms $`\mathsf{kid}`$, which also hashes $`L`$ and the list of runs, and the names of the sets; **no set of turns comes later** |
| | list of runs | picked; free | as in Table B, for the peers in $`L`$; it then stores what it stores for a generated key, and the runs that it chose are admitted for this $`\mathsf{kid}`$ in the same way |
| deal, at a dealer | description, $`L`$, list of runs, links | trusted | as the base; each $`\kappa_z`$ once, a power of 2 up to $`\kappa_{\max}`$ with $`d_z \lt T`$ |
| deal a run or set-up, at a dealer | description, members with their ranks, links | trusted | as the base; each link ends at the machine with this number and rank |
| start | its store | trusted | nobody else writes it, and digests are tested as in the base. It holds keys, label, links, description, seats, runs and set-ups with origin and admissions, stored keys, sets of turns, counts, notes of echoes, marks and, by (S2), the names of keys that its caller has erased. **It holds no salt, load or item, and no open run, batch, list or repair** |
| echo | $`\mathsf{kid}`$ | picked | written to disk with a set $`L`$, and a note of the echo too; a MAC on (*stored*, $`\mathsf{kid}`$, sender, receiver) toward each other member of $`L`$, under keys as at the mark; a repaired holder stores no set $`L`$, so it sends no echo and takes no mark |
| mark | $`\mathsf{kid}`$ | picked | stored with a set $`L`$, and its echo is noted |
| | sum | tested | the MACs of all others in $`L`$; **set and runs come from the store,** and keys are chosen as in Table B |
| report a key | $`\mathsf{kid}`$ | picked | stored from a key generation or a deal, and marked; its caller may refuse; it forms the report: $`\mathsf{kid}`$, $`\rho`$, $`\mathbf{t}`$, $`L`$, its description, and whether the holders or the dealer made the key |
| publish, at an outsider | a report | tested | **equal reports of $`f + 1`$ distinct holders,** on authentic links; description and maker are those of its own record, as in [limit 3 on seeds](seed-engine.md#10-what-dropped-rules-give-away-and-limits); **if the profile names a dealer, this record trusts it with the key whoever made it, since a report does not give the origin of runs and set-ups; $`L`$ is as large as this record asks** |

**Table B.** Batches and Commit.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| salt | $`\mathsf{kid}`$ | picked | stored; it keeps the newest salt only |
| request | $`\mathsf{kid}`$ | formed | that of its newest salt, which it forgets in this act |
| | kind and count | picked | attempts, kits or turns, up to the largest batch; for attempts its count under this key, over all restarts, stays within $`2^{64}/r_{\rm key}`$, and the new count is written in this act |
| | $`L`$, $`\kappa`$ | picked | holders, itself among them; $`1 \le \kappa \le \kappa_{\max}`$, $`M \ge 2f' + 1`$, and the profile admits both; $`M \ge T`$ for attempts |
| | list of runs | picked; free | for each peer the first run in the list that holds the pair and *may serve:* the party has stored it itself, it is admitted for this key or step, and it lists no lower rank on either number than the party holds. **If there is none, it refuses.** Other names are only hashed |
| | a set-up of group keys, or none | picked | stored and admitted; $`L`$ lies inside its list; no lower rank on a number of $`L`$; $`\mathsf{g} \le M - f'`$ |
| | $`\kappa_z`$ | picked | a power of 2; for attempts the profile lists it for $`M`$ and $`\kappa`$, and $`d_z \lt \min(T, T_1, T_2)`$; for turns $`\kappa_z \le \kappa`$ and $`d_z \lt T`$ |
| | a kept load, or none | picked | held under this $`\mathsf{kid}`$, by the last digest of its batch; the $`\kappa`$, shape and form of this request; $`L`$ lies inside its set |
| | salts | free | one for each member of $`L`$; its own stands at its place |
| | points, codes, dealers, mix, aims, panels, turns, degrees, forms, $`\lambda`$ | formed | from profile, $`L`$, $`\kappa`$, $`\kappa_z`$ and $`\mathsf{rid}`$, under the conditions of section 2 of the engine; points and labels read the holders' numbers |
| | stored wires | formed | its store under $`\mathsf{kid}`$ |
| Deal and rounds | sums of Join and echoes, slices, replies | as the base | MACs of all other members of $`L`$, under the chosen keys; slices of $`\pmb\mu`$ are free, by (i) |
| a public lift | bits; squares | free; tested | no square is odd; they enter the chain; the factors come from its own view, and an item keeps them |
| the check | notes, sums, lists | as the base | its own note stands; a list gives the points of the first members of $`L`$; with no row it passes at Form, by (j) |
| pass | none | formed | it holds items and a load with $`L`$, $`\kappa`$, $`\kappa_z`$ and addresses, and stores a set of turns with $`\mathsf{kid}`$ and $`\kappa_z`$ |
| Commit | none | formed | once, after its own pass; panels lie in $`L`$, follow from $`L`$, index and place, and exceed $`f'`$ and $`d_z`$; digits and variances are those of $`M`$ and $`\kappa`$ |
| take $`\mathbf{w}^\ast`$; spend | a value; names | as the base | |
| drop | name of a load; of a set of turns | free; trusted | the second from its caller; it ends each batch and list that reads it |

**Lemma 2 (programs).** All these programs are sealed and meet the rules of Proposition 1. After a pass Lemma 1 of the base holds for all values but $`\pmb\mu`$, and turns are true. For $`\pmb\mu`$ an honest party holds $`h(j) + \mathsf{o}(j)`$, where the slots of $`h`$ are uniform and unread, and the adversary knows $`\mathsf{o}(j)`$.<sup>proof</sup>

*Proof.* Load and turns are kept places that read lasting wires, as (W5) admits, each under a mask of its own whose values serve one round. Selectors count as lasting wires with known points. The wires that the masks of the load give are read by the places for $`u`$ or for turns only, in a later round. At a pass all wires lie in their domains, so $`X_A \in \mathsf{D}_\lambda`$ and $`K_B \in \mathsf{D}_{\lambda'}`$ in each slot, with zeros past coefficient 255, and the rows make $`u`$ true. With public lifts a kept place reads lifted values, as (W1) admits in a sealed program, and at a pass each is its bit. A refusal of an odd square reads the reply only. Kept loads meet (P3) by their pass. The last claim is form (i). □

## 3. After the message

Marks, keys, blinds, pads and steps 1 to 3 are those of the base, with these changes. There are no keepers and no MACs.
1. *List.* The request also names a list of runs and a set of turns, and $`d_1`$ also hashes both names.
2. *Number.* The wrap holds the point of $`\mathsf{z} + \varpi`$ only. The reply to $`j`$ holds a key $`\xi^\ast`$ and a polynomial $`P^\ast`$ of degree $`f`$ over $`\mathcal{R}_{64}`$, as its values at $`a_1`$ and at the first $`f`$ members of $`S`$. Each signer takes *true* only if $`\xi^\ast`$ is its own $`\xi_j`$ and $`P^\ast(\mathsf{p}_j)`$ is its own point.
3. *Release,* **only after *true*.** Put $`D^\ast = \mathrm{Tr}(P^\ast(a_1))`$ and $`d_3 = \mathsf{Hash}(\mathsf{release}, d_2, \text{all values of } P^\ast)`$.

In a chain the reply holds $`\xi^\ast`$ and one polynomial for each position, and $`d_3`$ hashes them all.

**Table C.** After the message.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| approve | $`\mathsf{kid}`$, context, message | trusted | its caller, for one list |
| List | $`\mathsf{kid}`$, $`S`$, message, coin, attempts, kits | as the base | stored; $`T`$ holders, itself among them; approved; free, distinct, of their kind and of this $`\mathsf{kid}`$ |
| | list of runs | picked; free | as in Table B, for the peers in $`S`$ |
| | set of turns | picked | stored under this $`\mathsf{kid}`$; its $`\kappa_z`$, and so its degree, is that of **each** attempt of the list |
| Number | $`\kappa^\ast`$ | free | one form in bytes |
| Release | $`\xi^\ast`$ | tested | equal to its own $`\xi_j`$ under $`d_2`$; compared first, in constant time |
| | $`P^\ast`$ | tested | $`f + 1`$ values for each position, at nodes that it forms; its own point from memory lies on each, before any body leaves |
| Release and later steps of a chain | count of bodies; a showing; close | as the base | |

**What a corrupt coordinator can do,** beside the moves of the base. It picks $`L`$, $`\kappa`$ and $`S`$, and can leave honest holders out of each batch. It can hand out any points of $`\pmb\mu`$, which spoils releases. It can show different polynomials to different signers, and then no sum of step 3 completes.

**Lemma 3 (messages).** Lemma 2 and Proposition 5 of the base hold for these steps, where $`\pmb\mu`$ stands for the slots of $`h`$ and $`\mathsf{B}`$ holds a showing of a shut key in place of a sum of MACs.<sup>proof</sup>

*Proof. One use.* Two sets $`S`$ share $`2T - N \gt f`$ holders, so an honest one, which lists an item once or does not hold it. A list is complete only if each honest pair reads one run. *Commit.* Panels exceed the degrees of $`\mathbf{x}`$ and $`\pmb\mu`$, so the honest terms sum to the values of the ideal step plus offsets, which now also read the $`\mathsf{o}(j)`$. *Number* is as there.

*Release.* Off $`\mathsf{B}`$ an honest $`j`$ takes *true* only after its $`\xi_j`$ has shown. Then all honest members have sent step 2 under its $`d_2`$, the list is complete, $`\delta = 0`$, and the simulator has the true polynomial $`P`$. So it knows how each test of a point ends, and before this time each test fails at the key. The terms of step 3 complete only if all honest members send under one $`d_3`$. They then hold one $`P^\ast`$, which meets $`P`$ at $`f + 1`$ points, so $`P^\ast = P`$ and $`D^\ast = D`$. The digest also fixes one set of turns. A bundle of $`\pmb\mu + c\mathbf{s}_1`$, with $`h`$ for $`\pmb\mu`$, has degree $`d_z`$, and its slots and the points of $`C^+`$ fix it. An honest point is its value plus $`\mathsf{o}(j)`$. In a chain, read *on one view* for *with the body of an honest keeper*. □

$`\xi_j`$ has to be shown. A holder absent from a complete list still regards its kit as free. On a second list, its point differs from the opened one by terms in $`u`$ and $`\Gamma`$. Because those terms are not uniform, a test that looked only at the point would answer guesses on them. When the guess was correct, the test passed in 3 runs out of 3 at full size.<sup>measured: [first toy](../code/calc/variants/tables_absent_toy.py), [second toy](../code/calc/variants/tables_absent_inputs.py)</sup>

## 4. The theorem

The joined protocol and the real game are those of [section 5 of the base](frazil-large.md#5-key-generation-and-the-joined-bound), with lists of runs for the set-up, with requests that name any $`L`$, $`\kappa`$ and $`\kappa_z`$ that the profile admits, and with the repairs of section 5 below, with no seat. All keys of a party have the profile of its description. $`Q_t`$ also counts the lists of repairs. A batch of attempts has $`M \ge T`$, by the test of Table B. $`Q`$ counts the attempts of all sets $`L`$. Each has $`T - \lvert C\rvert`$ or more honest preparers among $`N - \lvert C\rvert`$ honest holders, which is more than half since $`2T - N \gt f`$. So the premise $`Q \le 2^{65}`$ of the base holds if **a holder joins at most $`2^{64}`$ attempts under one key, over all restarts,** which it keeps by a stored count (Table B) or a rate.

**Theorem 4.** Theorem 7 of the base holds in this game, with $`N`$ for $`M`$ in $`\varepsilon_{\mathsf{keys}}`$, with $`\Lambda_{\rm n} = QN2^{-88.4}`$, and with $`2(N - 2f - 1)Q_h\sum1/\mathsf{k} \lt NQ_h2^{-251}`$ added for repairs. The terms of ML-KEM and the PRF terms count over all runs. A signature needs $`T - f`$ honest approvals. The loss and the rungs do not change.<sup>proof</sup>

*Proof.* Follow the seven steps there, with one set $`C^+`$ for all runs, batches and keys. Step 2 takes Proposition 1 and Lemma 2. (P3) holds for stored wires by induction over the times at which an honest holder stores them, by a pass, the dealer or Lemma 5. Step 4 takes Lemmas 3 and 5. In step 5 the simulator names the points of $`C^+`$ on each stored wire once, and those on loads and turns at first passes. In hop 3 the centres of a panel sum to $`k_1x`$ or $`2k_2x`$ modulo $`2^{17}`$ in both forms of lifts, and a panel has $`T_a - f`$ honest members or more. The variances depend on the batch, and $`(T_a - f)V_a`$ does not. No later hop reads $`L`$ or $`\kappa`$.

*Free fields.* Salts of others and names of runs that a party does not choose enter digests only, beside a fresh salt or item of the party. Slices, sums and public replies are free in the engine too, and $`\mathbf{w}^\ast`$ and $`\kappa^\ast`$ in the base. A drop only ends batches and lists. A set of turns comes from a pass or with the key, so it meets (P3). Lemma 5 treats the fields of a repair. □

## 5. Repair

A holder that missed key generation has an authentic ML-KEM key, the profile, and pair keys from a star run. It gets its points of the stored key from a polynomial that anyone may see.
1. *Masks.* The request names $`\mathsf{kid}`$, the profile, $`\rho`$, $`\mathbf{t}`$, a set $`O`$ of $`2f + 1`$ or more *givers* and a set $`R`$ of *takers*, with $`L = O \cup R`$. A batch with $`\kappa = 1`$ and no row draws one single wire $`\varrho`$ for each stored wire $`s`$, in the same ring and whole. Let $`g`$ be its last digest.
2. *Open.* Each giver forms its bare points of $`V = s - \varrho`$, and $`f + 1`$ of them send these. A taker $`l`$ is given $`V^\ast(l)`$. All are given one hash for each taker, by $`H'`$ on a word of its own, $`g`$ and the points, and $`g_1 = H'(\mathsf{repair}, g, \text{hashes})`$ gives a pair of weights for each wire, as in the test of form.
3. *Test.* Each giver lists its point of $`W = \sum\alpha_a\alpha'_bV`$ in each check ring, at degree $`f`$ and on $`g_1`$, with a MAC toward each taker. A taker that passes stores $`V^\ast(l) + \varrho(l)`$. It gets turns from the next batch of turns.

The batch reads pair keys under a name that begins with a word of its own, and the MACs of step 3 read them too.

**Table D.** Repair. The role follows from the set that holds the party.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| salt | $`\mathsf{kid}`$ | free | the salt serves a repair of this $`\mathsf{kid}`$ only |
| request | $`\mathsf{kid}`$, profile | formed | that of its newest salt; its own, which gives $`f`$, sizes and rings |
| | $`O`$, $`R`$ | picked | disjoint sets of holders, one of which holds it; $`\lvert O\rvert \ge 2f + 1`$ |
| | $`\rho`$, $`\mathbf{t}`$ | formed; free | a giver has stored $`\mathsf{kid}`$, and they are those that it stores with it; free at a taker |
| | list of runs, salts | picked; free | as in Table B; a taker reads runs that are admitted for this repair |
| the batch | all replies | as the base | Table B, with no row |
| Open, at a giver | whether to send | free | once, after its own pass |
| Open, at a taker | $`V^\ast(l)`$ | free | once, after its own pass; one element for each stored wire |
| | hashes | tested; free | one for each taker; its own is that of $`V^\ast(l)`$ |
| Test, at a giver | hashes | free | once, after Open; one for each taker; it then erases $`\varrho`$ |
| Test, at a taker | points, sum | tested | points of the first $`f + 1`$ givers, from which it computes the rest; the sum of the MACs of all givers, on $`g_1`$; $`W(\mathsf{p}_l) = \sum\alpha_a\alpha'_bV^\ast(l)`$ |
| store | none | formed | **it has never stored this $`\mathsf{kid}`$;** points, $`\mathsf{kid}`$, profile, $`\rho`$, $`\mathbf{t}`$, the runs that it chose, in their order and now admitted for $`\mathsf{kid}`$, and a fresh own key, with no set $`L`$; it erases the rest |

**Lemma 5 (repair).** Let the stored wires meet (P3). Then these steps show uniform values, an honest taker stores the true points of the key that the honest givers hold, and (P3) stands. Beside the error of Proposition 1, which holds $`\mathsf{B}_1`$, and the terms for keys, the error is $`2\lvert R\rvert\sum1/\mathsf{k}`$ for each call and $`2^{-256}`$ for each tested list.<sup>proof</sup>

*Proof.* A mask serves one stored wire, since the name holds $`\mathsf{kid}`$. After a pass its value is uniform and unread, so the value of $`V`$ is uniform. With the points of $`C^+`$ it fixes $`V`$, and so each point of $`V`$ and of $`W`$ under any weights. An honest taker has passed, so $`\varrho(l)`$ is true, and $`f + 1`$ honest givers have joined on its name, so the fields $`\mathsf{kid}`$, $`\rho`$ and $`\mathbf{t}`$, which it takes as free, are theirs. Their points fix $`W`$. The call for the weights holds the hash of $`V^\ast(l)`$, so a false point at one taker passes as in the test of form. The hashes of other takers enter $`g_1`$ only. □

**A seat.** A holder whose store is lost comes back as a taker, with a replacement ML-KEM key that is authentic for its number. Every key on a number has a *rank,* carried by its authentic label. A party admits no rank at or below the one it holds, and later requests read no run or set-up of a lower rank (Tables A and B). With nothing renewed, $`f`$ is counted by number, and a number is corrupt when either of its machines is. Only the process whose salt is in the name of an item's batch holds that item, so two machines on one number do not break *one use*. Because a seat starts with no count of its attempts, a cap of $`2^{64}`$ on each machine no longer ensures $`Q \le 2^{65}`$. So seats take three rules: **for each label only one key is authentic, ranks never exceed the cap $`r_{\rm key}`$ of the profile, and no machine joins more than $`2^{64}/r_{\rm key}`$ attempts under one key.** A rate that is counted by number also works. Under these rules Theorem 4 holds with seats present, and its ML-KEM terms are multiplied by the largest number of keys on one number, which is at most $`r_{\rm key}`$.<sup>sketch</sup>

## 6. What dropped rules give away

[A first toy](../code/calc/variants/tables_absent_toy.py) runs the engine on real dealings among a set $`L`$. It signs at full size under the stock verifier among 7, 25 and 100, with up to $`f`$ holders absent and with holders repaired.<sup>measured</sup>

**Table 1.** What a move shows or passes with the rule of its row dropped. The first toy plays the first three rows and the row on $`M \ge 2f' + 1`$. A second toy plays the others, among seven with $`f = 2`$ (eight, or nine with $`f = 1`$, where a move needs room). At the small size of this toy a key has four coefficients and one further value, in a field of 32,003 elements. Each value is a form, and the rank of the view decides what shows. In the second toy hashes, ML-KEM, links, the check of rows, the values of attempts, kits and a generated key are ideal, and so is the verifier, except in the one play that its row marks as at full size. Where a row names the key, the view fixed all four coefficients, in each win; rows that name sums showed one or two of the five values. The plays on a refusal, the echo and the mark run on a key after [a refresh](../ideas/across/large-robust.md#repair-and-refresh), which is stored and marked by the same steps. A plus sign joins two tests that were dropped together, where the move fails with either one kept.<sup>measured: [first toy](../code/calc/variants/tables_absent_toy.py), [second toy](../code/calc/variants/tables_absent_inputs.py)</sup>

| Table | Rule dropped | What showed or passed |
|-|-|-|
| engine | the row of the load; its domain (a coefficient above the shape, or slots that differ); the domain of $`x`$; a kept load on its own slots | a false $`u`$ |
| | the row of a public square | false outputs |
| | the wire in the label of a pad; the domain of a last block | differences of bare terms, under four sums; coefficient 255 of the key, where the mask of the last block takes the low powers |
| A | $`2T - N \gt f`$; keys of members from the record | the key |
| | one $`L`$, and one $`\kappa`$, in key generation; turns with the key only + the dealer of the profile | sums on the key |
| | a higher rank only; a $`\kappa_z \le \kappa`$ at $`M = T`$ | no five givers repaired the higher seat until it was offered again; five sound holders could not sign |
| | the kind in an admission ahead | the dealer of a run read a key that the holders made |
| | the dealer of the profile | a false key was stored |
| | turns with the key only | under a key that the holders made, the dealer of the profile opened a response on turns of its own |
| | a refusal leaves the store | a key was lost |
| | the cap on ranks | with each key held to one run, more than $`N - 1`$ ciphertexts went to one key |
| | the write before the echo; the set from the store; the MACs of the mark | marks passed, and fewer than $`T`$ sound holders stored the key |
| | $`f + 1`$ reports; distinct holders; the mark before a report; the size of $`L`$ | a key was published: one of the cheaters, twice; one that one honest holder stored; one that five honest holders could neither use nor repair |
| B | the own salt; each number once; no pair without a run; turns of degree $`d_z`$ | the key |
| | admitted runs | the key, to the dealer of the profile as the dealer of a run that is admitted for another key |
| | the bound on $`d_z`$, at the request and at Commit, where the profile lists four slots beside panels of two; this bound + $`\kappa_z`$ from the profile; panels of Commit | one short key was left after 20 releases |
| | the second echo | a sum on the key |
| | a load of this key; on these slots | a false $`u`$, twice |
| | $`M \ge 2f' + 1`$ | on a real check of rows no batch on two slots passed among five or six; on one slot among four, with $`M \ge T`$ also dropped for attempts, two cheaters bent the last list and false values passed at two honest holders |
| | $`\kappa_z \le \kappa`$ for turns | a false set passed the ideal check of rows, which passes wherever the honest points do not fix a wire |
| | $`M \ge T`$; the cap on attempts; the count on disk | more attempts than the cap allows |
| | the own note; the MACs of Form; the own point in Form | a taker stored a false point |
| C | the approval; free items | a signature with none, under the stock verifier in [2 of 2 runs at full size](../code/calc/variants/tables_absent_inputs.py); the key |
| | items of this key; turns of this key | a response opened on a test for another key |
| | $`\kappa_z`$ of the set; at each position | sums on the key |
| | the blind on the coin; the showing of $`\xi_j`$ | a response on a false coin; an absent holder distinguished a true guess of the number from a false one |
| | the own point; at each position; $`f + 1`$ values; $`P^\ast`$ in $`d_3`$ | a refused response opened on a false number |
| D | the own profile; $`2f + 1`$ givers; each once; apart from takers; the own hash; hashes in $`g_1`$; the MACs; the test of $`W`$; the pass of givers + that of takers | a taker stored a false point |
| | $`\rho`$ and $`\mathbf{t}`$ at a giver; a stored name stays | a taker stored under another key; a reader of a holder's keys replaced its true point |

Four of these tests are not used by the proofs: $`\kappa_z`$ from the profile, $`L`$ inside the set of a load, $`d_z \lt T`$ for turns, and a single $`V^\ast`$. The only property of the list of $`\kappa_z`$ that they need is $`\kappa_z \le \kappa_{\max}`$. Together, $`\kappa_z \le \kappa`$, $`M \ge 2f' + 1`$ and $`2T - N \gt f`$ imply the bound for turns. A second $`V^\ast`$ would repeat the step with all its tests. With any one of these four dropped, the [second toy](../code/calc/variants/tables_absent_inputs.py) found no move. It also came up empty when any one of four tests that the proofs do use was dropped: one list of runs in key generation, the rank of a run that is read, and each of the two names in $`d_1`$.

Two variants fail on the first toy when all parties are honest: a panel of $`f + 1`$ for a load on two slots, and two slots among six.

**The crate.** For the form of limit 8, tests of [the signer](../code/frazil-large/README.md) and [the engine](../code/large-engine/README.md) exercise rows of Tables A to C, as described below.<sup>measured</sup> In the crate, one set-up represents the list of runs, and a party holds one key.

| Row | Tests |
|-|-|
| profile; deal; start | `two_signer_sets_share_an_honest_holder`; `a_holder_forms_kid_and_refuses_a_stored_one`; `a_share_keeps_its_keys_its_group_and_its_ranges` |
| salt; $`L`$ and $`\kappa`$; $`M \ge T`$ | `a_party_joins_one_batch_on_its_salt_and_holds_64`; `parts_are_rising_lists_of_holders`, `parts_and_loads_keep_their_bounds`; `loads_lists_and_seats_keep_their_bounds` |
| a kept load; drop | `requests_name_preparers_slots_and_a_held_load`; `unload_and_prune_leave_nothing_behind` |
| rounds and check | `a_load_has_equal_slots`, `false_gates_and_lifts_by_values_fail`, and the moves on whole lists in `tests/moves.rs` |
| degree of turns; Commit; $`\mathbf{w}^\ast`$ | `turns_vanish_in_the_other_slots`; `the_noise_of_commit_has_its_widths`; `a_commitment_is_taken_once_and_frees_no_spent_attempt` |
| List; its turns | `a_list_needs_its_signers_its_approval_and_free_items`; `real_batches_read_the_named_load_of_two` |
| Release | `a_signer_tests_the_key_that_it_is_shown`, `a_signer_tests_its_own_point`, `each_byte_and_each_position_of_release_is_tested`, `terms_of_release_read_the_polynomial` |

Deal, start, salt, $`\mathbf{w}^\ast`$ and the signers of a list are tested on the form of the base. For the degree of turns, the noise and the turns of a list, the tests are honest runs in which nothing is refused. The moves on lists named in the signer's README, except those on MACs, are also run with absent holders, on batches and loads from a trusted party, and its random play is run the same way. In these runs, the move on split numbers shows each signer a different polynomial. All holders prepare in the moves on turns, on a second set of signers and on $`2T - N \gt f`$. The crate disregards a second $`\mathbf{w}^\ast`$. The cap on attempts over all restarts and the reports on a key are duties of its caller. The test `a_release_with_a_value_more_or_less_is_refused` sends Releases that have one value too many or one too few.

## 7. Limits

[Limits 1, 3 and 4 of the base](frazil-large.md#8-limits) are not lifted here, and the figure in limit 4 refers to batches prepared by all holders. For one run of key generation, the parties that pass it store one key, and a key is published on the reports of Table A only. An application keeps its approvals under $`\mathsf{kid}`$ and not by public key, as in limit 5 of the base.

1\. **Any $`f + 1`$ holders can reconstruct the key** until they erase, and their pair keys together with the record are also enough. With $`f`$ cheaters beside it, one copy in a batch still gives the key up after one resumption, since false slices shift its term for $`u`$ by its points of the loaded key.<sup>sketch, as [in the base](../security/randomness-seeds.md#other-forms)</sup> A giver in a [repair](#5-repair) reveals nothing more when cloned. A giver uses no fresh random bytes after the batch (Table D, the rows Open and Test at a giver). With nothing fresh, its messages depend only on its store and the batch, and a clone repeats them up to offsets that the coordinator knows. On pair keys, every word is fixed by the columns of $`f + 1`$ peers, and the clone ends up sending the same lists under one name. In the test of form, its list waits for the second echo, for which the MAC of an honest party with no clone is needed, and the list consequently goes out on one digest. The only change to its points there and to its points of $`V`$ is by slices, chosen by the coordinator. $`W`$ follows from $`V`$, and [Lemma 5](#5-repair) permits showing $`V`$. When the clone's note repeats too, false slices get through the test of form, and with $`f`$ cheaters among $`2f + 1`$ givers a taker stores a false point. It happens because offsets at the clone and at the taker, in the ratio of the polynomial that vanishes at the other $`f`$ honest givers, pass any weights of step 3.<sup>sketch</sup>

2\. **Each round of a batch waits for all members of $`L`$,** and one cheater can still make it fail anonymously. The coordinator's only option is then to try another $`L`$. It may also exclude honest holders as it pleases. That adds cost but, in the model, harms no secret. Outside the model, the counts of limit 1 of the base are taken at the worst set. Added to $`f`$ cheaters, each of two things is enough to lose the key. One is a known source at $`M - f - f'`$ honest preparers, for the smallest admitted count, which is one at 17 of 25 and 67 of 100 and two at 34 of 50 and 134 of 200. The other is one release under a known own key. Into its notes the specification hashes a digest of the pair keys, and this [bars the move on a known source](frazil-large-resets.md#5-a-known-source) while no salt repeats, and ML-KEM seeds, the keys and coins of links and reports, the key of a store and the bytes of a dealer are uniform and unseen. When the notes could be foreseen, false values passed on one slot among $`M = T`$ preparers at these four counts and at one note at 5 of 7, and failed at one less.<sup>[measured](../code/experiments/attacks-frazil/tests/large_faults.rs)</sup> At 34 of 50 and 134 of 200 the step from false values to the key is a sketch. At 5 of 7, 17 of 25 and 67 of 100, the own key was enough to obtain the key after one release and one approval.<sup>[measured](../code/experiments/attacks-frazil/tests/large_faults.rs)</sup> For notes that leave the pair keys out, one known source revealed the key after 17 and 16 approved chains at 5 of 7 and 9 of 13, and the crate as built refuses this move.<sup>[measured](../code/experiments/attacks-frazil/variants/large-known-notes.toml)</sup>

If the record of a few loads is at hand, the key is also lost to $`f + 2`$ ML-KEM seeds, or to two seeds beside $`f`$ stores, because each load opens the same key under different masks. Using only linear algebra, this took 2, 5 and 6 loads at 5 of 7, 9 of 13 and 17 of 25; adding a search over the range brought it to 2, 5 and 4 loads.<sup>[measured](../code/experiments/attacks-frazil/tests/large_seeds.rs)</sup> No key came out of 16 loads with $`f + 1`$ seeds, or with one seed beside $`f`$ stores. With the search, the record of key generation suffices where few of these holders deal its masks last (4 seeds of 7, 10 of 25).<sup>[measured](../code/experiments/attacks-frazil/tests/large_seeds.rs)</sup>

A reader of a seed can also take part in a star run and a repair in the role of the seed's holder. That way, once callers admit these runs, $`f + 1`$ seeds, or one seed beside $`f`$ cheaters, break the key. Among seven, this happened in every one of 3 runs, and in none with $`f`$ seeds or when the runs were not admitted.<sup>[measured](../code/calc/security/attacks-tables-absent-seed-reader.py)</sup> For key generation, $`2f + 3`$ holders are needed.

3\. **Absences close to $`f`$ are costly.** At $`N = 3f + 1`$ with $`f`$ absent, the holders present support only one slot; for the gates of this engine that is [forced](lower-bounds/robust.md#5-silence-limits-packing), on four lanes too, if secrecy needs no clock. In the 67-of-100 setting the crate sends, not counting the load, 59 kB for a later signature when every holder prepares, and 57, 86 and 417 kB when 4, 16 and 33 are absent. The pass rates of these runs were 0.52, 0.59, 0.55 and 0.58, and at the computed rate of 0.56 the figures are 55, 59, 84 and 429 kB.<sup>[measured](../benchmarks/designs/frazil-large.md)</sup> Only the holders that prepared an item can use it, so if $`N - T`$ are absent, every other holder must sign.

4\. **Keys held by small sets can freeze.** A coordinator can omit honest holders from key generation, and the cheaters in $`L`$ can then stop. If fewer than $`2f + 1`$ of the key's holders answer, neither preparation nor repair is possible. So a caller should let a report go out, and an outsider should publish a key, only if $`L`$ is large enough for the faults that it expects. When there are $`3f + 1`$ members, the honest ones alone are enough for a repair.

5\. **The key has no refresh.** The bound $`f`$ counts each number whose machine is corrupt or read at any time in the life of the key. [The page](../ideas/across/large-robust.md#repair-and-refresh) sketches a refresh.

6\. **A taker accepts its list on trust.** Told the wrong holders, or too small an $`f`$, a taker ends up with a false key. That key may be recorded under the true $`\mathsf{kid}`$ and lock the holder out. A seat renews nothing.

7\. **Sets of turns pile up on disk** unless a caller drops them. A false set cannot pass its batch. False points of $`\pmb\mu`$ are not tested, and they spoil releases with nobody identified.

8\. The bounds here are static and classical, and they concern the ordinary form of forgery. They take as a premise that a run of pair keys serves this design only. The theorem makes no claim about a party on [a second list](second-committees.md) under another key. For the form below as [specified](../specs/frazil-large.md#7-absent-holders), [a further file](large-second-committees.md) allows for second lists, keys of corrupt dealers and other designs on the run, on the strength of duties that no step tests.

[A crate](../code/frazil-large/README.md) builds a third form that skips repair. In it, a kept load is placed on plain wires with equal slots, and $`\mathbf{x}`$ and $`u`$ are as in the base. The turns of this form arise from the batch of the load. They and $`\pmb\mu`$ have its degree $`f'`$, with zeros in the other slots. [Theorem 1 (b) of the variants as specified](frazil-variants-as-specified.md#1-the-theorem) proves Theorem 7 of the base for parties that run this form as specified, on any sets of preparers that the profile admits. It takes the premises (A1), (A2) and (A3′) there and a cap of $`2^{64}`$ attempts at a holder under one key, and adds $`Q_h2^{-420}`$. All holders run one set-up and key generation, and no bound extends to the code of the crate.<sup>proof</sup> Lemma 2 holds there, given that the load is a kept place and everything else is the program of the base, with gates and lifts by values on one slot. In Lemma 3, $`f'`$ takes the role of $`d_z`$: a load fixes one set of turns through the last digest, and equal $`\kappa`$ gives one degree. The bounds on $`f'`$ are true at all admitted sizes. From $`M \ge 2f' + 1`$ we get $`f' \lt M/2`$, and so $`f' \lt M`$. Combined with $`M \le N \lt 2T`$, a consequence of $`2T - N \gt f`$, this leads to $`f' \lt T`$. The bound $`f' \lt T_a`$ can be read directly from the rows of the profile.

The Lean development is confined to the steps of section 3, on messages, in [the theorem on the robust form](../lean/LargeRobust/Main.lean#L17 "LargeRobust.Main.translates"). Its setting is a forgery with $`T \le N - f`$, lists of one attempt, one run of pair keys, one set of turns and an ideal key, in [the model described there](tables-large-robust.md#4-the-theorems), where batches, Commit and digests are ideal too, noise is exact, and values with a corrupt end are set aside by an argument that is not proved. Because one pair of panel sizes and widths is used for all attempts there, it has to fit $`T`$ preparers. Second panels of 17, 34 and 67 do so at 17 of 25, 34 of 50 and 67 of 100 ([`absent_met`](../lean/LargeRobust/Witness/Absent.lean "LargeRobust.Witness.absent_met")). A profile whose panels follow $`M`$, for example the specified one with up to 19, 36 and 68, is not an instance at these sizes ([`absent_needs_fit`](../lean/LargeRobust/Witness/Absent.lean "LargeRobust.Witness.absent_needs_fit")).

## Credit

[Packed Moulin](../ideas/test-hidden/moulin-packed.md) and robust packed signing tailor their slots to the parties that answer, and [Benhamouda et al.](../references.md#gprss) leave stragglers behind. [Le Mans and Fluid MPC](../references.md#le-mans) and [Phoenix](https://eprint.iacr.org/2021/1376) accommodate parties that join and leave. Holders that do not prepare have their points read as in [the engine on dealt values](seed-engine-dealt.md#1-wires-and-the-supply).

We borrow from [Moulin](../ideas/test-hidden/moulin-unaided.md) both the loading of a key under a mask of the batch and [a resharing that opens key less mask](../ideas/test-hidden/moulin-keys.md#resharing). The inner-product encoding of [Dalskov, Lee and Soria-Vazquez, 2020](https://eprint.iacr.org/2020/1053) (section 4.3) places blocks in the coefficients of a Galois ring element, one block in reverse order. That work reads one coefficient of the product, and [Cheetah](https://eprint.iacr.org/2022/207) (section 3) reads many, under encryption. We read them all, in each slot of a packed wire.

Testing one's own point under pads that read the view is the technique of [the engine on seeds](../ideas/across/seed-engine.md#view-dependent-pads-and-coins), and the coordinator in robust packed signing tests in the same way. [Herzberg et al.](../references.md#proactive-resharing) give the recovery of lost shares. [Yurek et al.](../references.md#yurek22) describe resharing by one opening under a mask that old and new holders share, and derive it from a classic MPC technique. Our repair makes the same opening between givers and takers. [Majority Moulin for changing committees](../ideas/chain/moulin-majority-ahead.md) repairs from rows of a symmetric polynomial and involves no coordinator.
