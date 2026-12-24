# Glaze on vector OLE: chains of any length and messages in sequence

This file gives proofs of two steps of [Glaze with proofs by vector OLE](glaze-vole.md), abbreviated VO. One is Lemma P4 for a chain of arbitrarily many runs. The other is Lemma P6 (b) in the case where witnesses and keys depend on earlier messages. Without restating them, the proofs use [the stores](glaze-vole.md#stores-of-correlations) and Tables A and B of VO. Corruption is static, the adversary is classical, and hash functions are treated as random oracles.

Theorem C and its Corollary are stated for chains of arbitrary length. When a chain has one honest end, the steps of the ideal game $`\mathcal{G}_1`$ access the key of a run held by that end in three ways and no others. Two of them are verdicts on sets, each of which is empty or fixes some bits of the key. The last is whatever a failed check discloses, possibly the key of that run. Hidden strings outside the rows are hit with probability bounded by $`Q_h2^{-255}`$, and hashes collide with probability bounded by $`Q_h^22^{-512}`$. The flag Key has two bounds. The game on keys in Lean gives $`5Q_h2^{-8m}`$ for one chain, and its count includes tests on the key of a run that failed; Theorem C (c) gives $`3Q_pQ_h2^{-8m}`$ over all $`Q_p`$ chains. Theorem C (d) takes care of the flag Fit. Lemma P4 then follows by the argument given in Section 4.

Lemma Z extends Lemma P6 (b) to the case where the statement, the witness, the rule for the weights and the keys of corrupt verifiers depend arbitrarily on earlier messages.

## 1. Model

Steps, rules, tables and counts are VO's. *Honest* means outside $`U^\ast`$, and $`Q_h`$ counts the calls of the adversary and of honest parties. As in the proof of Lemma P5, links between honest parties are ideal, and base transfers are ideal by [Theorem 3](nunatak-ot.md#3-the-base-ot-and-the-whole-bound). Call this game $`\mathcal{G}_0`$.

A run has $`m`$ trees of depth 8. VO takes $`m = 32`$, and the proofs read $`m`$ only in the bounds. Run $`r`$ has the key $`\Delta^{\mathsf{ot}}_r`$ of $`8m`$ bits, with bytes $`\Delta^{\mathsf{ot}}_{r,i}`$. *Layer* 0 is the base transfers, and layer $`r`$ is the outputs of run $`r`$. In transfer $`j`$ of a layer the sender has seeds $`s^0_j`$ and $`s^1_j`$, and the receiver has a choice $`y_j`$ and the seed $`s^{y_j}_j`$. Run $`r + 1`$ stands on $`8m`$ transfers of layer $`r`$. Their sender is its chooser, and the complement of the choices is the key of its holder. In layer $`r \ge 1`$ the seeds are the hashes of $`q_j`$ and $`q_j + \Delta^{\mathsf{ot}}_r`$ under the tweak of $`(r, j)`$, where $`q_j`$ is row $`j`$ of the holder's columns $`\mathsf{q}_i`$.

Trees are those of [Nunatak's specification](../specs/nunatak-ot.md#5-extension-and-macs). One call on a node gives its two children in 64 bytes, and one call on a leaf gives a check value of 64 bytes and a seed of 32. For each level $`l`$ and side $`\sigma`$ the grower sends $`T_{l,\sigma}`$, the sum of the nodes of this level and side plus a pad. Then it sends the sum $`X`$ of all check values and the hash $`\mathsf{h}`$ of their list. The pad is the seed of side $`\sigma`$ in the transfer of this level, or its hash under a tweak that names tree, level and side. Where the two nodes of level 1 are the seeds themselves, as in Roy's Figure 13, read $`T_{1,\sigma} = 0`$ with the seed as the pad.

The proofs read these rules of VO.
- (K1) The tweak of an honest call names $`\mathsf{sid}`$, direction, use, the number of the step and the place in it, and each end takes a number once. A draw names the party and its index.
- (K2) A transfer serves one bit or level. Each end takes each message once and in order, and a chooser answers one seed.
- (K3) A step takes transfers at an end only from a run that has ended there. The holder sends its seed after the corrections and the check of the trees, and hashes no row before both checks have passed.
- (K4) No step of a chain follows a failed check (S2), and no chain is copied (S1).
- (K5) The time of a step reads no secret (a duty in the premises of VO's theorems), so a check that passes shows only its pass. A check of a run that fails may show which trees or columns failed, and even the key of this run.

## 2. The check of a tree

Take a tree of a corrupt grower, with both seeds of each level given, and let $`\tau`$ be the time at which the honest holder takes its message. Read the calls before $`\tau`$, and take the first where several fit. Let $`c_0, \dots, c_{255}`$ be the list whose hash is $`\mathsf{h}`$, if a call gave it. The *label* of leaf $`x`$ is the input of a call under its tweak that gave $`c_x`$. The label of an inner node is the input of a call under its tweak that gave the labels of both children. The *target* of a tweak is $`\mathsf{h}`$, or $`c_x`$, or the pair of labels of the children, where these exist. The target of the tweak of a commitment in step 3 is the string that a corrupt verifier sent, with $`\tau`$ the time at which the prover took it.

The event **Col** occurs if two calls with different inputs give the same 64 bytes, among the hashes for $`\mathsf{sid}`$, children, check values, lists and commitments, or if a call after $`\tau`$ gives the target of its tweak at an input that no call held before $`\tau`$. Off Col each label is unique.

Let $`J_l`$ hold the bit $`1 - \sigma`$ if all nodes of level $`l`$ on side $`\sigma`$ have labels and these sum to $`T_{l,\sigma}`$ less its pad. Let $`I`$ hold the digits whose bit $`l`$ from the top lies in $`J_l`$ for $`l = 1, \dots, 8`$. Put $`I = \emptyset`$ if there is no list or if it does not sum to $`X`$.

**Lemma C1.** Off Col, a holder with the digit $`x`$ passes exactly if $`x \in I`$, and then its 255 leaves are the labels. If $`I`$ has two digits, all 256 leaves have labels.<sup>proof</sup>

*Proof.* Let $`x`$ pass. The holder's call on its list gives $`\mathsf{h}`$, so off Col this list is $`c_0, \dots, c_{255}`$, and it sums to $`X`$ by the way the holder forms $`c_x`$. Its call on each other leaf gives the target there, so these leaves are the labels. Going up, its call on an inner node off the path to $`x`$ gives the labels of both children, so this node is the label too. At level $`l`$ all nodes on the side $`\sigma = 1 - x_l`$ lie off the path, and the holder formed the sibling of the path so that they sum to $`T_{l,\sigma}`$ less the pad. So $`x_l \in J_l`$.

Now let $`x \in I`$. From the top, let the holder's nodes of level $`l - 1`$ off the path be the labels. Their calls give the labels of their children. The sibling of the path is $`T_{l,\sigma}`$ less the pad and less the other labels on this side, which is its label. So the holder gets all leaves but $`x`$ as labels, forms $`c_x`$ from $`X`$, and its list has the hash $`\mathsf{h}`$. With two digits in $`I`$, each leaf differs from one of them. $`\square`$

The set $`I_r`$ formed by the keys that pass the check of all $`m`$ trees is therefore either empty or a set that fixes some bits and leaves the rest free.

## 3. The ideal game

The oracles are one random function $`F`$. An honest call is *set apart* if the game answers it with a fresh uniform value, which it keeps for repeats, and does not read $`F`$. The game $`\mathcal{G}_1`$ sets apart each call of an honest party at a *hidden string* of Table 1. When a seed or salt goes to a corrupt party, the cell of $`F`$ at this string takes the kept value, and the string is no longer hidden.

| Hidden string of an honest party $`h`$ | Tweak | What else reads it in $`\mathcal{G}_0`$ |
|-|-|-|
| bytes of a step | each of its draws | nothing |
| seed for weights or for the map, salt | its own | nothing before it is sent |
| seed that the partner did not choose, if the step hashes it | pad or column | nothing |
| node on the path to the missing leaf, in a tree of a run (levels 0 to 8) or of a batch (levels 0 to 11) | children, or leaf | one sum on the side that the partner did not choose |
| seed of the missing leaf in a run | expansion | nothing |
| $`t_j + \Delta^{\mathsf{ot}}_r`$, with $`t_j`$ defined below | row $`j`$ of run $`r`$ | nothing but through the key |

**Table 1.** Hidden strings toward a corrupt partner. Each tweak has at most one, and all but the last have 256 bits. A seed that is not hashed is the pad of one sum, and it is no input of a call.

**One honest end.** Let $`h`$ be honest and its partner corrupt. Call a value *known* if the game computes it from the messages, from $`F`$ and from verdicts. Call it a *free coin* if it is uniform, independent of $`F`$ and of all other coins, and read by no step but the one that its transfer serves. Each layer has one of two forms.
- (R) $`h`$ sends. The choice $`y_j`$ and the seed $`s^{y_j}_j`$ are known, and the other seed is a free coin.
- (S) $`h`$ receives. Both seeds are known, and the choice is a free coin.

Layer 0 has one of these forms, since seeds and choices of $`h`$ are draws that are set apart. The steps of $`\mathcal{G}_1`$ are these.

*A run over* (R). Here $`h`$ is the chooser and the key is known. For each tree the game draws the eight siblings of the path to the missing leaf, expands them by $`F`$, and forms the sums on the chosen sides. (In the form of Figure 13 the first sibling is the known seed, and the first node on the path is the other one.) It draws the sums on the other sides and the missing check value. It draws the corrections, and computes the columns $`\mathsf{q}_i`$ as a holder does. At the seed it draws $`x`$ and sends $`z_i = \bar{\mathsf{q}}_i + \Delta^{\mathsf{ot}}_{r,i}x`$. The seeds of layer $`r`$ are $`F`$ at $`q_j`$ and at $`q_j + \Delta^{\mathsf{ot}}_r`$, and the choices are new coins. This is form (S).

*A run over* (S). Here $`h`$ is the holder, and its key is the complement of $`8m`$ free coins. The verdict on the trees is $`[\Delta^{\mathsf{ot}}_r \in I_r]`$. The game forms the columns $`\mathsf{r}_i`$ and $`\mathsf{y}_i`$ from labels and corrections, with the expansion zero for a leaf that has no label, and draws the weights. The verdict on the call is $`[\Delta^{\mathsf{ot}}_r \in B_r]`$, where $`B_r`$ is the set in the proof of Lemma P2 (b), which fixes some bytes or is empty. On a pass take $`\mathsf{y}`$ and $`\mathsf{r}'_i`$ from that proof, and let $`t_j`$ be row $`j`$ of the $`\mathsf{r}'_i`$. (If not exactly one value fits, take $`\mathsf{y} = 0`$ and $`\mathsf{r}'_i = \mathsf{r}_i`$.) The seed on side $`y_j`$ is $`F`$ at $`t_j`$, and the other seed is a new coin. This is form (R). After a failure the game shows the key and, from the sets of single trees and columns, which of them failed.

*Starts and batches.* Over (S) the bits that turn the choices are drawn, and $`h`$ takes the seed on the side that it wants. Over (R) the turned choice is known. Starts, and batches of corrupt provers, run the simulators of Lemmas P2 (a) and P3. (If columns with the sent sum differ in a start, take the first.) Batches of honest provers run on real noise, with the verdict on the commitment read from the log as in Lemma P3.

**Two honest ends.** Both run their code. All their calls under the tweaks of the chain are set apart, in one table for both that files a value under the tweak and the side of its string. All these strings are hidden. A tweak has two of them for a row or a column, and one otherwise.

**Flags.** **Hit:** a call that is not set apart holds, at any time, a string under its tweak that is hidden then or later, or the two strings of a tweak are equal, for all tweaks but those of rows. **Key:** the same for the tweaks of rows. **Col** as above. **Fit:** an event that the proof of Lemma P2 (a) or (b) excludes. **Rep:** an honest party draws one fresh value in two set-ups, which the last term of Lemma P5 prices. To test the flags the game also draws the hidden strings and makes the calls that honest parties make in $`\mathcal{G}_0`$. No step reads a flag.

**Lemma C2.** $`\mathcal{G}_0`$ and $`\mathcal{G}_1`$ can run on common coins so that the view and the outputs of all starts and batches agree until a flag is raised.<sup>proof</sup>

*Proof.* The label $`\mathsf{sid}`$ hashes both parties and their fresh values. So off Col and Rep no two set-ups with an honest end share it, and by (K1) no two steps share a tweak. A cell of $`F`$ that only one honest call and its repeats read is uniform and apart from all else, so to set this call apart changes nothing before Hit or Key. We show by induction over the steps, in the order of time, that each hidden string is defined when $`h`$ calls it, that the messages have the stated distribution, and that each layer has its form when its run ends at $`h`$. By (K2) and (K3) a step reads only transfers of such a layer, and no other step reads them.

*A run over* (R). The known choices fix the paths. From the top, the call at a node on the path is set apart, so the next node on the path and its sibling are uniform. The sum on the side of the path has a pad that is a free coin, or a value set apart at one, and that serves nothing else. So this sum is uniform and apart from the node. At the missing leaf the check value, the seed and its expansion $`G_i`$ are uniform and independent. The sum $`u_i`$ of all expansions of tree $`i`$ is $`G_i`$ plus known bits. So $`(G_0, \dots, G_{m-1})`$ maps one to one onto the choices $`\mathsf{y} = u_0`$ and the corrections $`u_i + u_0`$. In $`\mathsf{q}_i`$ each expansion has the factor of its leaf plus $`\Delta^{\mathsf{ot}}_{r,i}`$, which is zero for $`G_i`$. So $`\mathsf{q}_i`$ is known, and $`\mathsf{r}_i = \mathsf{q}_i + \Delta^{\mathsf{ot}}_{r,i}\mathsf{y}`$ gives $`z_i`$. For each seed the 160 masks map one to one onto the values of $`x`$, and $`h`$ answers once. So no message reads $`\mathsf{y}`$ on the rows in use. The string of $`h`$ in row $`j`$ is $`q_j + y_j\Delta^{\mathsf{ot}}_r`$, so its seed is $`s^{y_j}_j`$.

*A run over* (S). Lemma C1 gives the first verdict and the leaves. On a pass $`\mathsf{q}_i = \mathsf{r}_i + \Delta^{\mathsf{ot}}_{r,i}\mathsf{y}_i`$, since the missing leaf has the factor zero. The columns are fixed before the seed leaves, and off Hit the weights are fresh. The proof of Lemma P2 (b) gives the second verdict and, off Fit, $`\mathsf{q}_i = \mathsf{r}'_i + \Delta^{\mathsf{ot}}_{r,i}\mathsf{y}`$. So the strings of $`h`$ in row $`j`$ are $`t_j`$ on side $`y_j`$ and $`t_j + \Delta^{\mathsf{ot}}_r`$ on the other. By (K3) it calls them only now.

*Starts and batches.* A turning bit is a free coin plus the wanted choice, so it is uniform. Over (R) a column at the seed that was not chosen is set apart. The nodes on a path of a batch and their sums go as in a run, and at the last level the pad in $`\mathbb{K}`$ is set apart. These are the ideal transfers and hidden values that Lemmas P2 (a) and P3 take, and off Fit and Col their simulators are exact.

*Two honest ends.* A link delivers only what the partner sent for this step, so both ends hold equal strings where the protocol says so, and no check fails. To file a value by the side of its string and not by the string changes nothing while the two strings of a tweak differ. $`\square`$

## 4. The bounds

**Theorem C.** Stop $`\mathcal{G}_1`$ when two set-ups with an honest end share $`\mathsf{sid}`$, which raises Rep or Col. In this game, for chains with any number of runs:
- (a) Hit has chance at most $`Q_h2^{-255}`$.
- (b) Col has chance at most $`Q_h^22^{-512}`$.
- (c) Key has chance at most $`3Q_pQ_h2^{-8m}`$.
- (d) Fit has chance at most $`2^{-160} + 2^{-8m} + \binom{m}{3}2^{-320}`$ for each run and $`\binom{220}{2}P^{-5}`$ for each start.
- (e) On a chain with one honest end, the steps of the game read the key of a run that this end holds only through two verdicts, on sets that fix some bits or are empty, and through what a failure of one of them shows.

With Lemma C2 and the term $`Q_h^22^{-512}`$ of Theorem 3 at 64 bytes, Lemma P4 holds with the bounds that VO states, and its part (c) speaks of runs that have ended at the holder and of the strings of rows between two honest ends. The step from $`\mathcal{G}_0`$ to $`\mathcal{G}_1`$ is the second hop in the proof of Lemma P5, and the later hops read no flag.<sup>proof</sup>

*Proof.* The stop reads sent values only, and before it no two steps share a tweak. (e) The key of a run that $`h`$ holds is the complement of free coins. In the list of steps it occurs only at the two verdicts and after a failure.

(a) *One honest end.* No step of $`\mathcal{G}_1`$ reads a hidden string: seeds and salts can be drawn when they are sent, and all others serve the flags only. So each is uniform and independent of the input of each call. *Two honest ends.* What leaves the chain is the time of its steps and the outputs of starts and batches. These read the draws of $`\Delta`$, $`\mathsf{u}`$, $`\alpha`$ and $`\beta`$ and the values of calls on columns, on nodes of the last level of a batch and on seeds of maps. None of these values is a hidden string or a part of one. After the turning bits they do not depend on the choices of a run, since both sides of a transfer give fresh values. Each hidden string outside the rows holds 256 bits that are fresh bytes or a part of another value that was set apart, so these bits are uniform given all that leaves the chain.

A call names one tweak and meets at most two strings of 256 bits or more. Count the second honest call under a tweak as the test of whether its two strings are equal. The draws of base transfers are set apart before Theorem 3 is applied. Its distinguisher holds their bytes and carries the flag along, so this count covers them too.

(b) Two of $`Q_h`$ calls collide with chance at most $`\binom{Q_h}{2}2^{-512}`$. By (K2) a tweak has one target, which is fixed at $`\tau`$, so a later call at a new input gives it with chance $`2^{-512}`$. The sum is at most $`Q_h^22^{-512}`$. The calls that only the game makes, on pads, expansions, rows and columns of a corrupt party, are not of these kinds, and their tweaks have no hidden string.

(c) *One honest end.* Take one chain and fix all coins but the keys of the runs that $`h`$ holds. These keys are independent and uniform. By (e) the game is now fixed along the path on which all checks pass. By (K3) the checks of a run come after those of all earlier runs that $`h`$ holds. Let $`A_r`$ be the intersection of the sets that are tested on the key of run $`r`$ along this path, and call the run *proper* if $`A_r`$ does not hold all keys. Then $`A_r`$ holds at most half of them. Let $`r_1 \lt \dots \lt r_n`$ be the proper runs. Outcome $`i \le n`$ is a failure in run $`r_i`$, and outcome $`n + 1`$ is no failure.

In outcome $`i \le n`$ fix also the key of run $`r_i`$. By (K4) no check follows, so the whole game is fixed, with at most $`Q_h`$ calls. A call under the tweak of row $`j`$ of run $`r`$ raises Key only if this run has ended at $`h`$, so $`r \ne r_i`$, and only if the key of run $`r`$ is its input plus $`t_j`$, which is a fixed value. (The call of $`h`$ at $`t_j`$ tests the value zero.) This value, and passes of the other proper runs before $`r_i`$, which number $`i - 2`$ or more, have chance at most $`2^{-8m}\min(1, 2^{2-i})`$. The sum over $`i \ge 1`$ is under $`3 \cdot 2^{-8m}`$ for each of $`Q_h`$ calls.

*Two honest ends.* Byte $`i`$ of $`q_j`$ holds the sum of $`(x + \Delta^{\mathsf{ot}}_{r,i})`$ times bit $`j`$ of the expansion of leaf $`x`$, over the 255 leaves $`x \ne \Delta^{\mathsf{ot}}_{r,i}`$. The factors span $`\mathrm{GF}(2^8)`$, and the expansion of the missing leaf keeps the sum apart from choices and corrections. So $`q_j`$ and $`q_j + \Delta^{\mathsf{ot}}_r`$ are uniform given the key and all that leaves the chain, and they are equal only at the key zero, which the second honest call tests. All such chains together add at most $`2Q_h2^{-8m}`$. Each set-up gives one chain of one kind.

(d) In $`\mathcal{G}_1`$ the weights are fresh draws after the columns. By (e), with all other coins fixed, the partner's messages on the path where the check of the trees passes do not read the key. These are the two facts that the counts in the proof of Lemma P2 take.

*The later hops* replace the batches of honest provers and keep the stop. They could not test Col, since such a prover's calls on a cheater's tree read the places $`\alpha`$, which the reduction to LPN does not hold. They need no flag. In $`\mathcal{G}_1`$ the noise, the weights and the map are values set apart, and the last two overwrite the cell of $`F`$ when their seed leaves. So the weights are fresh once the sums of the trees are fixed, and a reduction can set the map. The verdict on the commitment comes from the log. The proof of Lemma P3 toward a corrupt verifier reads its premises on queries and openings for these facts only, so it runs in $`\mathcal{G}_1`$ without them. Between two honest ends columns and leaves are fresh values and no check fails. So a start is already ideal there, and a batch takes the step to LPN with full sets. $`\square`$

**Corollary (runs under other steps).** Put in place of starts and batches any environment that may end a chain, and may use or show the seeds and choices of a row, outside the masks and the rows under the next run, once its run has ended at that end. Let the runs keep (K1) to (K5), with a label for $`\mathsf{sid}`$ that no two chains with an honest end share. Let layer 0 have the form (R) or (S), or uniform seeds and choices between two honest ends, where the receiver's seeds may be false on an event that reads no choice and no seed. Then Lemma C2 and Theorem C hold for the runs, with Hit and Col read on their tweaks and the calls of the environment among the $`Q_h`$. Until a flag each row has the form (R) or (S), or uniform seeds and choices between two honest ends.<sup>proof</sup>

*Proof.* The steps on runs read no start or batch. In $`\mathcal{G}_1`$ a seed or choice of such a row is known, a free coin or a value set apart. No run reads it, and it is no part of a hidden string or of a key. So it joins the coins that the proofs of (a), (c) and (d) fix, or what leaves the chain. Now let a seed of layer 0 be false between two honest ends. Then $`\mathcal{G}_1`$ fails each tree of run 1 that stands on a false seed, which ends the chain. For the flags it answers a call of the holder from the table if the grower holds the same string under this tweak, and from $`F`$ otherwise. The first half of the proof of Lemma C1 holds for each grower, so off Col a tree passes only if the holder's nodes are those of the grower and its eight pads are true. A false seed gives the true pad only through the hash, with chance $`2^{-256}`$. Add this event to Hit, as the test of that call. $`\square`$

With $`m = 27`$, the Corollary takes in the two runs in [the set-up of a lasting engine key](glaze-lasting-pool-setup.md#4-what-a-store-is), whose first seeds may be false. Their labels each name the pair and include a fresh value of each of the two ends.

Section 7 connects (c) with the game on keys that Lean checks.

*The shared form.* The name of a shared batch stands for $`\mathsf{sid}`$ and number in the tweaks of its noise and its map. The game also stops at two equal names of honest provers, which Theorem 2 prices. All honest parties that expand the seed of the map share one kept value, and the seed is hidden until it goes to a corrupt verifier. Each run of step 3 on the batch has a slot of its own. So Table 1 and the proofs hold as they stand.

*The key of a store.* In VO a failed test of a start or a batch may also show which columns or trees failed. Let $`\mathcal{F}_{\rm V}`$ hand $`\Delta`$ to the adversary at a failed guess, so that the simulators can form this from known values. By S2 no check on the chain follows, and the proof of Lemma P6 (c) reads only the path on which all guesses pass.

The proof needs three things.

- *One game for all runs.* A hybrid over runs bounds the calls of each hybrid by $`Q_h`$ and loses the number of runs. In $`\mathcal{G}_1`$ a call counts once, since it names one tweak.
- *The number of the run in each tweak* (K1), *and a label for each chain.* Without the number one call tests a hidden node of each run, and (a) takes the factor $`Q_b`$. Under one label for several honest growers, a holder that picks one path toward all tests a node of each in one call.
- *No row before both checks, and the end at a failure* (K3, K4). Without them the key of a run shows, in [the moves of VO's Table 2](glaze-vole.md#what-dropped-rules-give-away).

## 5. Messages in sequence

Take the hybrid with $`\mathcal{F}_{\rm V}`$, and let honest leaves be uniform strings that are set at their opening, as in the proof of Lemma P7. A *sending* is $`\mathsf{d}_\kappa`$ at List or a message at Prove, from an honest prover to one verifier. In the shared form the common differences are a sending of their own, before the coefficients. On the positions of $`\kappa`$ the witness of a message holds the digits whose differences were sent at List, and tags between honest parties are ideal, as after Game 2 in the proof of Theorem 1.

**Lemma Z.** Let positions and masks serve as in Lemma P6 (b). Let the statement, the witness with all $`f_l(\mathsf{w}) = 0`$, the rule for the weights and the keys of corrupt verifiers follow in any way all earlier sendings, all witnesses and all coins outside $`\mathcal{F}_{\rm V}`$. Then the joint distribution of all these is unchanged if each sending is replaced by uniform differences, uniform $`U_1, \dots, U_{18}`$, and $`U_0`$ from the equation of Answer toward a corrupt verifier, or uniform toward an honest one.<sup>proof</sup>

*Proof.* Nothing reads $`\mathsf{u}_\nu`$ before its position is used. A corrupt verifier chooses $`\mathsf{k}_\nu`$ with no sight of it, and an honest verifier takes only what the prover sent under its tag, which passes by Lemma P6 (a) whatever the keys are. So let $`\mathcal{F}_{\rm V}`$ draw $`\mathsf{u}_\nu`$, and toward an honest verifier $`\mathsf{m}_\nu`$, at first use. Take the sendings in order, and condition on all that was drawn before sending $`t`$, with the values at all used positions. The witness is now fixed and the values at the new positions are uniform, so the new differences are uniform. Fix them and the MACs at these positions, and so the weights and all $`g_l`$, which read these positions and those of $`\kappa`$. Toward a corrupt verifier the $`U^\ast_s`$ are fresh, so the triangular map in the proof of Lemma P6 (b) makes $`U_1, \dots, U_{18}`$ uniform, and the equation fixes $`U_0`$ from its keys, $`\Delta`$ and sent values.

Toward an honest verifier, fix the $`M^\ast_s`$ with $`s \ge 2`$ as well. The coefficient of $`x^e`$ in $`A^\ast`$ is $`U^\ast_e + M^\ast_{e+1}`$ for $`1 \le e \lt 18`$, $`U^\ast_{18}`$ at the top and $`M^\ast_1`$ at $`e = 0`$, so all 19 coefficients are uniform. In each case the distribution of sending $`t`$ given the past is that of the replaced sending, which reads only earlier sendings and chosen keys. Induction on $`t`$ ends the proof. $`\square`$

[Lean](../lean/Glaze/Vole/Statement/Check.lean "hides") has the step of this induction, for fixed witnesses and keys.

## 6. Limits

Lemma C1 extracts the adversary's calls from the log: the labels of a tree are the inputs to calls issued before $`\tau`$. The more set-ups there are, the larger the bound (c), since in each new chain a cheater can guess bits of a key and search where its guesses passed. Writing out or resuming a chain breaks (K4), and these results say nothing about such chains.

The game takes each value in $`\mathbb{F}_P`$ that a start or a batch reads from a hash as exactly uniform, and by (K5) and VO's duties no count of rejected values may show. A program of fixed time meets both only up to a term, which Theorem C leaves out. Only values that are set apart need to be uniform, since all others are known, so this term does not read $`Q_h`$. With the places of the noise, a batch has under $`2^{22.5}`$ of them (leaves, weights, map, pads and noise), a start under $`2^{18.5}`$, and a run none. If each value is 29 bytes reduced modulo the size of its range, it lies within $`2^{-188}`$ of uniform. The step to exact values then costs under $`2^{-165}`$ for each start or batch, which fits in the $`2^{-159}`$ that Lemma P5 charges for each. Rejection on words of 44 bits fits there at a fixed 46 tries for each value, with a fixed value and no verdict if all tries fail.<sup>[computed](../code/calc/terms/glaze_strong.py)</sup>

## 7. The model in Lean

The Lean bound on key guessing for one chain, proved in [the game on keys](../lean/Glaze/Vole/Statement/Chain.lean "keys"), is $`5Q_h2^{-8m}`$. If all other coins are fixed and each check gives one bit, Theorem C (e) makes $`\mathcal{G}_1`$ an adversary in that game, a game in which a call becomes a test from the moment $`t_j`$ is defined. Bound (c) has the smaller constant because its proof leaves out tests on the key of a failed run, which the Lean game counts. A key like that guards nothing, because its run outputs nothing and the rows that fixed it serve this run only.

## Credit

In Lemma C1, the form of the passing set is Proposition 6.2 of [Roy 2022](../references.md#softspokenot), in the numbers of its first ePrint version, read for random oracles off the log of calls at $`\tau`$. Roy proves it for the check of [Boyle et al. 2019](../references.md#bcgikrs19). Roy's Figure 13 is the source of the trees whose level-1 nodes are the seeds themselves. The trees are as defined in [Nunatak's specification](../specs/nunatak-ot.md#5-extension-and-macs).
