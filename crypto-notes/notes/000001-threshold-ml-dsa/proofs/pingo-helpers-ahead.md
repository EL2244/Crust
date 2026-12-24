# Pingo with helpers ahead: protocol and proof

Here we give the protocol and a classical proof for $`f + 1`$ signers who complete [Pingo](pingo.md), Glaze with a check on shares, after $`f`$ helpers have prepared with them and left. In the proof the adversary may statically corrupt the coordinator and as many as $`f`$ of the $`N`$ key holders. [Another file](pingo-helpers-ahead-as-specified.md) brings the theorem to the specified form, to adaptive corruption by guessing the corrupt set and to several descriptions sharing one long-term seed. Nothing is proved against quantum adversaries. A Lean development verifies the engine for the powers of section 5, and the limits are given toward the end of section 7. The key comes from key generation with no dealer, and security reduces to the assumptions of the base: MLWE (rung 3 on a ramp, rung 2 on stock pieces) and SelfTargetMSIS for the core, and ML-KEM-1024 and ML-DSA-87 in key generation, in the random oracle model for SHAKE, cSHAKE and SHA3. The proof covers both forms on the ramp rows 3 of 5, 3 of 9 and 4 of 10 of Table 1 and on [the rows of a further file](glaze-helpers-whole.md#3-the-rows), which run from 3 of 5 to 9 of 17. The remaining rows of Table 1 get only a sketch. Throughout, "the base" means [the file on Pingo](pingo.md), and [the design's page](../ideas/test-hidden/pingo-helpers-ahead.md) explains the idea. Relations, lemmas, games and steps 1 to 7 are numbered as in the base, and Lemmas K and F and Theorem C are reused from it. The six new lemmas bear the letter H, Theorem P is about the powers of a secret coin, and Tables A to C give, for every input, its test.

[Serac's proof](serac.md), along with [its adaptive form](serac-adaptive.md) and [its joined variants](serac-variants-joined.md), and [the proof with one key generation for all kinds of key](glaze-helpers-whole.md) use, between them, these parts of this file: the protocol of section 2 (steps 1 to 10, with Open, Answer, the deposits and their hand pads), Tables B and C, Lemmas H1 to H3, the theorem of section 4, and the secret first coin of section 5 together with Theorem P.

## 1. Setting

At most $`f`$ of the $`N \ge 2f + 1`$ key holders are corrupt, statically, and so is the coordinator. A pool belongs to a set $`S`$ of $`T = 2f + 1`$ *holders*, numbered by their places, and to a set $`A \subset S`$ of $`f + 1`$ *signers*. The other $`f`$ holders are *helpers*. All signers approve the message, draw nonces and are keepers. Helpers send nothing after the pool, and all but one signer may be corrupt.

**The key** comes from [the base's key generation](pingo-keys.md), for $`T' = f + 1`$ of $`N`$. It takes one of three forms:

- on a ramp, with estimates held by groups below the size $`g = N - f`$ (core on rung 3);
- on stock pieces (rung 2);
- on a small family (rung 2), where only its worker sets can be $`A`$.

As the small family we take, for $`N = 2f + 1`$, [pairs and a triangle](pingo-wider-check.md#5-rows-and-costs). This is a covering design in the sense of [Rime in turns](rime-in-turns.md#1-setting-and-keys), with shares of squared length at most 5/4. Table A has the tests on the description.

*What Lemma K covers.* The lemma is stated for the base's rows, and our keys stand to it as follows.
- The ramp keys for 3 of 5, 3 of 9 and 4 of 10 and both stock keys for 3 of 5 are keys of the base. The stock keys have other deviations and another $`B`$ here, which only the key check reads. Pairs and a triangle are the four sets up to the numbers of the parties, with another rule for the carrier, and the proof reads of this rule only that one holder carries each piece. So (K1) to (K8) hold.
- On pairs and a triangle [Lemma 1 on keys with helpers](glaze-helpers-whole.md#2-the-lemma-on-keys) gives (K1) to (K8), on the same seeds, since $`g = f + 1`$ in both files. The stock key for 4 of 7 is of the base's kind on all sets of $`f`$, and [the proof there](pingo-keys.md#4-proof-views-seeds-and-order) reads of its counts only $`f \lt T' \lt N`$. Deviations and $`B`$ are read by the key check alone.<sup>proof</sup>
- The other ramp keys hold estimates in groups of all sizes below $`g`$, where the base takes one size. With the best single size, the variance of a rest would grow by 0.7% at 4 of 7, and by 2 to 27% on the larger rows (2.0 at 5 of 13, 3.8 at 6 of 11, 5.2 at 5 of 9, 9.3 at 7 of 13, 16.3 at 7 of 19, 27.46 at 9 of 17).<sup>[computed](../code/calc/variants/helpers_ahead_keys.py)</sup> There is one hidden piece, so the precisions of all estimates add, and the proof needs no other change. What is left are the numbers of each row: the variances and weights that keep the hidden piece as wide as a hard key, and the price of the sampler at them. The six of these ramp keys that Table 1 lists, all but 7 of 19, have no fixed numbers here, and [the file on whole proofs](glaze-helpers-whole.md#3-the-rows) fixes parameter sets for all their sizes.

*Recentring.* A response carries the whole share. On a ramp up to 7 of 13, the sum of all pieces is at most 130 times as wide as a hard key, which the format bears. At 9 of 17 it is about 570 times as wide, and $`c`$ times it takes a part of the verifier's bounds.<sup>[computed](../code/calc/variants/helpers_ahead_keys.py)</sup> The key for 9 of 17 is therefore recentred. It comes from [one key generation for ramps and for pairs and a triangle](glaze-helpers-whole.md#1-the-keys), which has a lemma and rows of its own, with estimates of several sizes and a centre $`\mathbf{u}_0`$ opened beside the fraction. Its [row for 9 of 17](glaze-helpers-whole.md#3-the-rows), with $`B = 0.1296`$, is proved. The key is the sum of the pieces less $`\mathbf{u}_0`$, and the coordinator subtracts $`c`$ times the first part of $`\mathbf{u}_0`$. A ramp key for 7 of 19 would need the same recentring, and no proved row gives it, so this file takes no ramp key at 7 of 19.

Pair keys, set seeds, streams, points over $`P = 2^{255} - 19`$, integer masks and Lemma 1 are the base's, with the holders in place of its signers. $`L_j`$ is the weight of point $`j`$ among all $`T`$ points, and $`L'_i`$ the weight of point $`i`$ among the points of $`A`$.

**The second field.** Put $`\mathbb{L} = \mathrm{GF}(2^{256})`$, with a fixed basis $`\omega_0, \dots, \omega_{255}`$ over $`\mathrm{GF}(2)`$. A bit that is the parity of bits $`b_U`$ has points over $`\mathrm{GF}(2^8) \subset \mathbb{L}`$, as in [the base's engine](pingo-coin.md#2-bits-on-points), and a value in $`\mathbb{L}`$ is a sum of pieces of 256 bits. A prime marks the twin in $`\mathbb{L}`$ of a value or message modulo $`P`$, but not in $`T'`$, $`L'_i`$, vw′ and $`z'`$. In $`\mathbb{L}`$ the weights $`L_j`$ and $`L'_i`$ are those of the same places over $`\mathrm{GF}(2^8)`$. We ask $`13(f + 1) \le 256`$.

**Series.** A *series* is a list of $`m`$ blocks. For each signer it has one root and one set of masks, with the label (pid, series, $`i`$). Blocks are numbered through the pool, so $`b`$ fixes its series. Only the nodes of its tree and the masks in $`\mathbf{r}_p`$ below, under the labels early and late, trade $`b`$, ct and $`k`$ for the series. Leaves, the bits of $`\rho_p`$, rotations, shifts, cm, ct and $`h_0`$ keep $`b`$. A signer proves once in a series and drops the rest of it. So helpers pay for each series, and not for each block.

**Shared values,** each with a label of its own that names pid. The letters $`a`$, $`e`$, $`z`$, $`\nu_i`$, $`\mu_u`$ and $`Y_k`$ are new here and are not the base's.
- The *blinds* $`\lambda`$ and $`\lambda'`$ serve the whole pool.
- Each series has the *screens* $`a`$ and $`a'`$, and for each $`i \in A`$ the *factors* $`\nu_i`$ and $`\nu'_i`$. These, like the blinds, are drawn over all sets, so nobody knows them. The labels are (pool blind, field, pid), (screen, field, pid, series) and (factor, field, pid, series, $`i`$).
- Each series has, for each $`p \in A`$, a vector $`\mathbf{r}_p`$ of 343 values known to $`p`$: the masks of the 311 entries, the 19 field values of the folding with $`x_\ast`$ among them, and 13 sums $`s^\circ_{p,l} = \sum_{U \not\ni p} b^\circ_U`$ of bits. The parity of $`s^\circ_{p,l}`$ is the *series bit* $`\beta^\circ_{p,l}`$. The bits $`b^\circ_U`$ have one label, (series bit, pid, series, $`p`$), with no field, so the sums and $`Y^\circ`$ below read the same bits.
- The masks $`\rho_p`$ of attempt $`k`$, with their bits $`\beta_{p,k,l}`$, and the masks $`\mathbf{r}^\kappa_p`$ of $`\kappa`$ are the base's. Put $`Y_k = \sum_{p,l}\omega_{13p + l}\beta_{p,k,l}`$ and $`Y^\circ = \sum_{p,l}\omega_{13p + l}\beta^\circ_{p,l}`$, with $`p`$ counted from 0 within $`A`$, so that all places differ. Here and below $`k`$ names block and attempt, also where we write $`(b, k)`$.

**The relation** is the base's, with one change. The bits of the called attempt enter through 13 public bits $`\chi_l = \beta_{p,k,l} \oplus \beta^\circ_{p,l}`$. The halves are $`t_l = \lfloor s^\circ_{p,l}/2 \rfloor`$, (R10) is asked of $`\beta^\circ_l = s^\circ_{p,l} - 2t_l`$, and $`n`$ in (R8) reads $`\beta_l = \beta^\circ_l + \chi_l - 2\chi_l\beta^\circ_l`$. The first call of the folding also reads the series and $`\chi`$. Lemmas 2 to 4 hold with two changes. Lemma 4 (a) asks for two honest signers under a view, and its proof needs only two honest runs on the name, which Lemma H1 (b′) gives for each view on which an honest signer opens. And in place of the claim $`n \equiv o_i + \rho_i`$, Lemma 2 (a) gives $`n \equiv o_i + \sum_l 2^l(\beta^\circ_l \oplus \chi_l)`$, and a second check value says that $`\chi`$ is true:

```math
\Delta' = Y_k + Y^\circ + \sum_{p,l}\omega_{13p + l}\chi_{p,l} .
```

Each coefficient is a bit whatever the seeds are, so $`\Delta' = 0`$ exactly if all $`\chi`$ are true.

**Linear forms.** In the base a point of the check value is affine in the points of the masks. So a view fixes weights $`\mathbf{w}`$ modulo $`P`$ with $`\Delta(j) = \langle\mathbf{w}, \mathbf{r}(j)\rangle`$, where $`\mathbf{r}`$ lists the vectors $`\mathbf{r}_p`$ of the series, the $`\mathbf{r}^\kappa_p`$ and the constant 1. In the same way $`\Delta'(j) = \langle\mathbf{w}', \mathbf{r}'(j)\rangle`$ for $`\mathbf{r}' = (Y_k, Y^\circ, 1)`$.

## 2. The protocol

The base's rules on digests, labels, encodings, own copies and states hold: a field value has one encoding and lies below $`P`$, a stream names its group, a step that fails a test sends nothing, steps run in order, and each takes its state at once and uses it up. Each label below names its use and, apart from those of bits and of Table P, its field, so a value and its twin never read the same bytes. A party reads each input as Tables A to C say, by [the rule on tables of inputs](../specs/definitions.md). There *as the base* means the file on Pingo, on its keys or on its engine. A refusal closes the pool or the block that the message picked.

*Pool, with no message.*
1. *Name.* As in the base, for all holders. The request also names $`A`$, the form (this one or that of section 5), the number of series and $`m`$, and pid hashes them.
2. *Coins.* The holders run the base's engine on pid, with $`A`$ as the active set of all blocks. A holder goes on only after it has passed.
3. *Roots.* Each signer sends its masked $`\kappa`$, as in the base, and one root for each series. Leaves are the base's, under the masks of their series, at fixed places that name series, block and attempt.
4. *Toss.* A signer gets all masked $`\kappa`$ and roots and hashes them to a digest. A helper gets only the digest. Each holder lets lst hash pid and the digest and sends its point of $`\tau`$, once for a pid. The coordinator returns $`f + 1`$ coefficients. Each holder tests its own point and forms tr as in the base.
   *Echo and deposit,* one more round. Each holder sends each other signer a MAC of 32 bytes under their pair key on (pid, sender, receiver, stage, tr). A signer marks the pool *ready* only if the MACs of all $`2f`$ other holders hold on its own tr. Helper $`j`$ also sends the coordinator its *deposits*, once for a pid:
   - $`L_j\lambda(j)x(j)`$ for each place $`x`$ of each $`\mathbf{r}_p`$ and $`\mathbf{r}^\kappa_p`$ and for $`x = 1`$;
   - $`L_j\lambda'(j)x(j)`$ for each $`Y_k`$, each $`Y^\circ`$ and $`x = 1`$;
   - $`L_j\nu_i(j)a(j)`$ and $`L_j\nu'_i(j)a'(j)`$ for each series and $`i \in A`$.

   Each deposit carries one *hand pad* for each signer $`l`$, a field value from the stream of $`k_{jl}`$ with the label (hand, field, pid, $`j`$, $`l`$, place), where the place names the kind, the series or the pair $`(b, k)`$, the owner and the index. The helper then drops the pool. The coordinator keeps the sum over the helpers at each place.

*Commit, Reveal and Score* are steps 5 to 7 with $`A`$ for the signers and no gates.

8. *Prove.* A signer first *takes the series*: in one act it tests that the series is not spent, marks it spent and drops its other blocks, committed or not, whatever follows. It then makes the base's tests of step 8 and sends the leaf's opening and path, $`\chi`$, the later entries and the folding, under the masks of the series.
9. *Open.* A signer gets $`k`$, $`\tilde{c}`$, the scores and one proof with its $`\chi`$ for each member of $`A`$. It makes the base's tests of step 9. The view vw also hashes all $`\chi`$, and gives $`\mathbf{w}`$ and $`\mathbf{w}'`$. Signer $`i`$ sends $`L_i\lambda(i)\Delta(i) - L'_ia(i)`$, less $`\mathbf{w}`$ applied to its hand pads, plus pads from its pair keys that sum to zero over $`A`$, with the label (pad, field, vw, open). It sends the twin in $`\mathbb{L}`$ alike. The coordinator adds $`\mathbf{w}`$ and $`\mathbf{w}'`$ applied to the deposits, and returns the sums $`e`$ and $`e'`$.
10. *Answer.* A signer answers only after its own Open, on its own vw, and vw′ hashes vw, $`e`$ and $`e'`$. Signer $`l`$ reads its keys $`\xi_l`$ and $`\xi'_l`$ from the stream on (key, field, vw′) of its *own key*, the base's seed $`\sigma_G`$ for the group $`G = \lbrace l \rbrace`$. Toward each $`i \in A`$ it sends $`eL'_l\nu_i(l) + L_l\nu_i(l)a(l)`$, less its hand pads at the place of $`\nu_ia`$, plus $`\xi_l`$ if $`i = l`$, plus pads that sum to zero over $`A`$ with the label (pad, field, vw′, $`i`$). It sends the twin alike. It sends $`\mathbf{y} + c\cdot\text{share}`$ modulo $`q`$ under Rime's pairwise masks among $`A`$ with the label (mask, vw′), plus its *lock*, a vector that $`\mathsf{H}(\mathsf{vw}', l, \xi_l, \xi'_l)`$ expands to.

The coordinator adds the deposits for $`\nu_ia`$ and $`\nu'_ia'`$ to the messages toward $`i`$, and on a true run gets $`\xi_i`$ and $`\xi'_i`$. It removes the locks and goes on as in the base. A block that signs takes five rounds after the message, and one in which no attempt passes takes two. Blocks that run side by side may both be called only if they lie in different series, and a block that waits is taken from another series, so that a call drops no commitment.

**State.** A holder keeps the key's seeds on disk. A signer keeps the base's pool in memory, with one mark for each series, and in section 5 its points of the powers. A helper keeps nothing after its deposits, and the coordinator keeps their sums. There is no counter, and a restart of a signer or of the coordinator drops the pool.

**Table A.** The description, the key and the store.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description | version, row, forms, lasting keys | trusted | the caller, as in the base; the version names this protocol, and the forms are this one, that of section 5 or both, so all enter kid; no step of another protocol runs under such a key; the tests of (V1) on keys |
| | numbers of the row | tested | a whole row of Table 1, from code, with $`T' = f + 1`$, in place of the keys' Table 3 and the design's Table 5; on a ramp the variances and weights of the keys' Table 2, and a ramp row with no entry there is refused |
| | pairs and a triangle | tested | $`f - 1`$ lists of two holders and then one of three, disjoint, covering all $`N`$ |
| key generation | all messages | as the base | (V2) to (V8); on pairs and a triangle the holder with the least number carries a piece, also at $`f = 2`$, where the base's four sets take another rule |
| | on a recentred key, the parts of $`\mathbf{u}_0`$ | free | 2,816 values of 32 bits in each opening, beside the fraction, as in [one key generation for ramps and for pairs and a triangle](glaze-helpers-whole.md#1-the-keys); the centred sum stands in the record |
| store; last delivery; a verifier of the key | none; certificate; record | as the base | step 18, (V9) and (V10), against the own description; the last delivery may come again, and a failure changes nothing |
| start of a process | store, kept values | trusted | its own disk; the tags hold and a certificate stands; pools are gone |

**Table B.** The pool. Each message after the request of step 1 picks a pool in memory, and from step 5 on a block $`b`$ of it whose next step this is. Lists follow places, and a residue lies below its modulus. The fresh bytes of steps 1, 3, 5 and 7 are trusted, from the caller, as in the base's Table A.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1. name | kid, sizes, list of bytes | as the base | a key under this protocol; each $`K_b`$ is 1 or more; one entry for each holder; the request may come again, and opens a new pool on fresh bytes |
| | $`S`$ | picked | $`2f + 1`$ distinct holders, itself among them, with $`f`$ from the row |
| | $`A`$ | picked | $`f + 1`$ distinct members of $`S`$, on a small family a worker set; its role is formed |
| | form | picked | one that the description names |
| | number of series, $`m`$ | tested | $`m \ge 1`$, and the blocks number $`m`$ times the series |
| 2. both engines | engine | picked | coins, or in the form of section 5 powers; each has a state of its own, the round is formed from that state, a copy of the round must be equal, and a refusal in either closes the pool |
| at the coordinator | messages of both engines | free | it returns sums |
| 2. coins | replies of the engine | as the base | $`A`$ is active in all blocks |
| 2. powers (section 5) | none, at the start | formed | in that form only, once, in the act that forms pid; places from the number of series |
| | reply of a round | free | one for each round from 1 to 31, in order; exactly one residue for each place |
| | digests, weights, masks, blinds, pads | formed | its own view and the labels of Table P; the weights after the reply of round 30 |
| | reply to Verdict | tested | one residue, which cancels its own term; one try |
| 3. roots | none | formed | at a signer; a holder goes on only after its pass of each engine |
| 4. toss, at a signer | masked $`\kappa`$, roots | as the base | one $`\kappa`$, and one root for each series, from each member of $`A`$; the digest is formed |
| at a helper | digest | free | 64 bytes |
| at both | coefficients | as the base | exactly $`f + 1`$ |
| echo, at a signer | MACs | tested | one from each of the $`2f`$ other holders, on its own pid and tr, the stage and both ends |
| deposit, at a helper | none | formed | in the act that forms tr; places and pads from pid; it then holds no pool |
| at the coordinator | messages of steps 1, 3 and 4, deposits | free | it holds no secret and keeps sums |

**Table C.** Blocks, with the steps of section 5.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 5 to 7 | $`b`$ | picked | a block of a ready pool, in a series that is not spent |
| | digests cm, padded sum, all sd | as the base | |
| | context, message, approval | trusted | its host; the approval names did, kid, $`S`$, $`A`$ and the party; the context has at most 255 bytes; $`\mu`$ is formed |
| 8, 8a | $`b`$ | picked | as above; the series is taken before all other tests |
| | $`k`$, scores | as the base | |
| 9 (plain), 8b | $`k`$, $`\tilde{c}`$, scores, proofs or first parts | as the base | on the block that it proved; exactly one for each member of $`A`$; a first part has 30 values in place of the folding, and none for a free place |
| | paths | tested | the place is formed from series, block and attempt; the root of the series from step 4 |
| | $`\chi`$ | tested | 13 bits in two bytes with three zero high bits; its own stands |
| 8c | $`z'`$ | free | one residue |
| 9 (section 5) | second parts | free | exactly one for each member of $`A`$, of 10 values and $`x`$; its own stands; $`\mathsf{vw}_1`$, $`z'`$ and the first parts from its memory |
| 9 | weights, hand pads | formed | the view; pid and the helpers $`S \setminus A`$ |
| 10 | $`e`$, $`e'`$ | free | one residue and 32 bytes; after its own Open |
| 5 to 10, at the coordinator | all messages of signers | free | it holds no secret; it adds them and goes on as in the base |

**Rules the proofs need.** The proofs in sections 3 to 5 use every rule and test stated above. [Section 7](#7-rules-and-attacks) pairs each rule with the attacks that succeed when it is dropped, collects in Table 3 the moves blocked by the tests of Tables A to C, and singles out the tests that are read only in the proofs.

## 3. Lemmas

Write $`H_A`$ for the honest signers, of which there is at least one, and $`H_S`$ for the honest holders, $`f + 1`$ or more.

**Lemma H1 (toss).** Lemma 5 holds with holders for signers, where a name is live if no honest holder has formed tr before its first opening. (b′) If an honest signer marks a pool ready, all honest holders hold its tr. So pid is live, and this is its true tr.<sup>proof</sup>

*Proof.* (a) and (b) are unchanged. For (c), the opener may be a helper, which holds only the digest of the list. A digest with no preimage in the log at the opening is formed by no honest signer later, by (P2). (b′) Each other honest holder sent a MAC on that tr, which names both ends and the stage, except at a forgery under a hidden pair key. Part (b) gives the rest. $`\square`$

**Lemma H2 (single use).** A signer proves, opens and answers at most once in a series, in this order. So a series opens at most one leaf of each signer, and each hidden piece of a mask in $`\mathbf{r}_p`$ is read through one sent value. Parts (a) to (c) of Lemma 6 hold, where a content is complete once all of $`H_A`$ have bound it, a state opens when it binds, and a view closes when it is opened (Lemma H3). The blinds, the screens and the hand pads serve several messages, and Lemma H3 treats them. For an honest $`p`$ the bits $`\chi`$ are uniform given $`\rho_p`$ and all else, once the halves are sent as in Game 5.<sup>proof</sup>

*Proof.* Prove takes the series before any test, and the later steps use up their states. The last honest signer to bind a content has not sent its sd. Each signer hashes the content that it bound and makes the tests of step 9. Each $`\beta^\circ_{p,l}`$ has a hidden bit on a label of its own, which enters one $`\chi_l`$ and one half. $`\square`$

**Copied state.** Lemma H2 holds for a signer that runs each step once. A signer whose state is copied does not, and with $`f`$ cheaters no co-signer stops it. Each repeated step reveals something:

- two responses on one nonce reveal its share;
- two proofs in one series reveal differences of entries;
- two Opens or Answers in one series reveal the blind or the screen;
- two runs of step 8b reveal $`z`$ before a first part, after which a false score passes.

The masks of a series cannot read the content, so a copy made at any time in the life of a pool does this. Each of the four moves works on a copy and fails without one.<sup>measured, in [one toy](../code/calc/variants/helpers_ahead_toy.py), [another](../code/calc/variants/helpers_ahead_repeat.py) and [a third](../code/calc/variants/helpers_ahead_inputs.py)</sup>

If the 32 bytes of step 1 repeat at one holder, a replay repeats pid and all streams there, as in the base's limit 3, and no gate stands in this form. If they repeat at all honest holders, the pool is a copy in both forms: both pools are ready, and two proofs show the difference of two honest directions, in both forms, and in neither on fresh bytes in step 1.<sup>[measured](../code/calc/variants/ahead_powers_toy.py)</sup> This holds even with fresh bytes in step 3, since the holders echo the new toss. Then one run of the engine for the powers on a false reply and one on the true replies reveal $`\lambda`$ and each $`z`$ of a pool that passes, with no message, and each false score passes there: in two runs of two, $`\lambda`$ and both coins showed before any message and a false score passed, and neither on fresh bytes.<sup>[measured](../code/calc/variants/ahead_powers_toy.py)</sup> With one honest holder that does not repeat, a changed reply reveals nothing.<sup>sketch</sup> A repeated deposit is the same message.

If the bytes of steps 1 and 3 both repeat at a signer, recorded replies and MACs make it ready again with no other holder alive. With fresh bytes in step 3, the echo stops this replay. If the bytes of step 5 repeat too, two signatures on one attempt give the key, with $`f`$ cheaters, in both forms.<sup>measured, in [a toy](../code/calc/variants/helpers_ahead_repeat.py) and [on the crate](../code/experiments/attacks-pingo/tests/helped_ahead.rs)</sup> With fresh bytes in step 5 two signatures do not show the key, but in the form of section 5 a false score passes on the folding coin that the first pool showed. With fresh bytes in step 3 the echo refuses, and with fresh bytes in step 1 the list of names is refused. Such a signer is a copy, so the base's count of releases for a repeat does not apply. The base's number in the bytes of step 1 stops these repeats.

**Lemma H3 (opening with absent helpers).** Fix a pool. Call a view *opened* once all of $`H_A`$ have sent Open under it, and a vw′ *answered* once all have sent Answer under it. A series has at most one of each.
- (a) The deposits of honest helpers and all messages of honest signers in Open are uniform and independent, given the past, all nonces, all shares, all masks and the blinds. At an opened view the adversary can compute $`e^\ast = \lambda\Delta - a`$ and its twin.
- (b) The messages of honest signers toward keys, and their responses under exact masks and locks, are uniform until the last Answer under a vw′. At that moment the adversary learns $`\xi_i + \nu_i(e + a)`$ for each honest $`i \in A`$ and $`\nu_i(e + a)`$ for each corrupt one, with their twins, and nothing else from the messages toward keys.
- (c) If $`\Delta \ne 0`$ or $`e \ne e^\ast`$, then $`e + a \ne 0`$, except with chance $`2^{-253}`$ for each series. The same holds in $`\mathbb{L}`$.
- (d) If $`e + a \ne 0`$ or $`e' + a' \ne 0`$, all values of (b) in that field are uniform, and the honest responses stay uniform, except at a foreign call that holds an unseen key or own key. Otherwise the locks show, and through them $`\sum_{i \in H_A}(\mathbf{y}_i + c\cdot\text{share}_i)`$ only.<sup>proof</sup>

*Proof.* Fix $`i_0 \in H_A`$. An honest signer opens and answers once, which gives the count.

(a) A deposit of an honest helper $`j`$ holds a hand pad under $`k_{ji_0}`$ with a label of its own, so deposits are uniform, and they fix these pads as differences. Under a view, the messages of $`H_A`$ carry pads of honest pairs, so they are uniform up to their sum, and until the last one is sent ([Rime's Lemma 5](rime.md#63-games-5-to-7-make-draws-lazy-and-exact)). Add $`\mathbf{w}`$ applied to the deposits of honest helpers. The hand pads between honest parties cancel and the others are known. What is left is $`\sum_{j \in H_S}L_j\lambda(j)\Delta(j) - \sum_{i \in H_A}L'_ia(i)`$. By Lemma 1 (a) the points are true, the products have degree $`2f`$ and $`a`$ has degree $`f`$. So this is $`\lambda\Delta - a`$ less the true terms of the corrupt holders, which follow from their seeds and the view. The screen $`a`$ has a hidden piece, for a set $`U \supseteq C \cap S`$, and nothing sent before reads it but deposits under their own pads and early Answers under pads of honest pairs. So the sum is uniform.

(b) In the same way the honest messages toward $`i`$ and the honest deposits sum to $`e\nu_i + \nu_ia`$, plus $`\xi_i`$ if $`i`$ is honest, less known terms. A signer answers only on a view on which it opened.

(c), (d) The factor $`\nu_i`$ has a hidden piece and serves one series. So if $`e + a \ne 0`$ the values of (b) are uniform and independent of $`\xi_{i_0}`$, and otherwise they are the keys or zero. An answered vw′ has an opened view. If its first honest Answer came before the view was opened, $`e`$ was fixed while $`a`$ was uniform, and $`e + a = 0`$ has chance $`2^{-254}`$. Otherwise $`e + a = \lambda\Delta + (e - e^\ast)`$, where $`\Delta`$ follows from masks and view, and $`e - e^\ast`$ from what the adversary saw. For $`\Delta = 0`$ this is the claim. For $`\Delta \ne 0`$ it vanishes at one value of $`\lambda`$. By (a) and (b) all that showed before reads $`\lambda`$ only through such events in other series of the pool, fewer than $`2^{16}`$. So $`\lambda`$ is uniform on all but $`2^{16}`$ values, given all masks. The own key of an honest signer is hidden by K3, and vw′ serves one Answer. The response of $`i_0`$ lies under a lock that reads both keys, and the other honest responses under their masks with $`i_0`$. Honest masks cancel in the sum. $`\square`$

A corrupt helper, or a coordinator that changes a deposit or applies other weights, only moves $`e`$ or a key by an amount that it knows. So deposits need no tag and no check.

## 4. The theorem

**Model.** The base's, with static corruption of at most $`f`$ of the $`N`$ key holders, in any roles. The adversary wins with a stock signature on a pair of context and message that no complete content holds. So a signature needs the approval of all honest signers of some pool, one or more.

**Counts.** The base's, where $`Q_n`$ counts runs of step 1 by honest holders, and $`Q_a \le 2^{72}`$ the attempts of all names on which an honest holder sends its point of $`\tau`$, dropped attempts included. $`Z`$ and $`c_0`$ are the base's at $`T' = f + 1`$.

**Theorem.** Take a row of Table 1 and a key with the properties (K1) to (K8) of Lemma K, with $`\mathbf{u}_0`$ among the estimates. Then the base's bound holds with

```math
\varepsilon_{\rm chk} = 2^{-219} + Q_h2^{-251} + Q_s(T'2^{-159} + 2^{-238}) + Q_a(f2^{-169.9} + 2^{-230}) + Q_nT2^{-256},
```

with $`\varepsilon_{\rm coin}`$ of Theorem C, and with $`Q_a2^{-228}`$ for $`Q_a2^{-350}`$ in $`\varepsilon_{\rm mid}`$. In the form of section 5, $`\varepsilon_{\rm pow}`$ of Theorem P stands beside $`\varepsilon_{\rm coin}`$.<sup>proof for both forms on the ramp rows 3 of 5, 3 of 9 and 4 of 10, and on [other rows](glaze-helpers-whole.md#4-the-theorems); sketch on the rest of Table 1, whose constants come from a model, and on whose ramp keys (K1) to (K8) are a premise</sup>

*Proof.* We follow the base's Table 3.
- *Game 1* also reads the calls that give the digest of step 4 and vw′, so (P2) covers them at the same cost. If a host writes over 16 of the 64 bytes of step 1 a number that no two runs on one store share, a call under fresh tests one run of each store, at most $`N`$ for each of the $`R`$ keys, so this stop costs $`NQ_h2^{-384}`$ inside $`\varepsilon_{\rm run}`$, in place of $`Q_h2^{-448}`$. *Game 2* is unchanged. Lemma K lets signing read [the seed of any group](pingo-keys.md#3-the-model-and-the-lemma), an own key is the seed of a group of one, and a call names its group.
- *Game 3.* The premises of [Theorem C](pingo-coin.md#6-the-theorem) hold. The seeds are those of the certified key, all rows have $`T' \gt f`$, $`n_E \le 21`$ and a coin of 13 bits, and no new label is one of the engine's. The bits $`b_U`$ are now also read in $`Y_k`$ and $`\chi`$, by deposits, Prove and Open, and these steps run only at holders that passed.
- *Game 4* makes the base's five changes in the base's order. Change 1 has no gates to stop at, its stop at a key reads both keys of a lock, and it aborts at a forged MAC of step 4, which costs $`Q_nT2^{-256}`$. Changes 2 and 3 stand. Change 4 reads the cheaters at the first opening of a live name by Lemma H1. A *release* is now an answered vw′ with $`e + a = 0`$ and $`e' + a' = 0`$. By Lemma H3 (c) it has $`\Delta = 0`$ and $`\Delta' = 0`$ on one view. This view lies on the true tr, by Lemma H1 (b′), and an honest signer tested lengths, paths, rotations and the window on it. So honest scores are true, each cheater's $`\chi`$ is true and its score obeys Lemma 2 (a), and the abort at a false release costs what it costs in the base.

  Change 5 draws deposits, messages of Open and messages toward keys uniformly, by Lemma H3 (a) and (b). At an opened view the game reads $`e^\ast`$ and its twin from these messages as the adversary does. It computes $`\Delta`$ with $`\Delta_p = 0`$ for honest provers, and $`\Delta'`$ from the cheaters' bits, whose seeds it knows. At an answered vw′ it sets the sums in a field to the keys if the view was opened before the first honest Answer, the check value is zero and the returned sum is the true one. Otherwise it leaves them uniform. This costs the exceptions of Lemma H3, and twice $`19 \cdot 2^{-255}`$ for each field value modulo $`P`$. A series has under $`2^{19}`$ of them, and there are at most $`Q_a`$ series. Then honest foldings are uniform as in the base. Blinds, screens, factors and the points of honest holders, apart from those of $`\tau`$, are read nowhere.
- *Game 5* also hands out all bits $`b^\circ_U`$ but those of one hidden set, and centres the halves on these bits. By Lemma H2 a hidden piece of a mask is read through one value. At most $`f + 1`$ provers are honest, as $`c_0`$ counts. Afterwards $`\chi`$ is uniform, and only $`d`$ and one score read each $`\rho_i`$, as Lemma 9 asks.
- *Games 6 and 7* take Lemma H3 (b) and (d) for Lemma 6 (e), and the tails of Table 1. On its rows no wrap reaches the window of Lemma 9 (c), and all meet the bound on $`\Sigma/2`$ for a good matrix. Lemma F asks for a ratio of the widths under 6.21, for $`\omega \gt 0.1`$ and for a price of at most $`2^{-81.8}`$ for [Rime's sampler](../code/calc/variants/shared_fixed_nonce.py). On all rows the ratio is at most 5.90 and $`\omega`$ at least 0.105, the sampler costs at most $`2^{-81.90}`$ for a nonce and $`2^{-81.78}`$ for a whole attempt, inside the $`2^{-81.6}`$ that Lemma F allows for a whole attempt, and half the variance of a nonce is 15.7 times the smoothing bound or more.<sup>[computed](../code/calc/variants/helpers_ahead_terms.py)</sup> The three ramp rows with a proof have the deviations and $`B`$ of rows of the base, and their last case lies 7.41 nats or more from the window.<sup>[computed](../code/calc/variants/helped_terms.py)</sup>
- *Game 8* tilts at the first opening of a live name, whose opener may be a helper. By Lemma H1 (b′) a pool is ready at an honest signer only on the true tr, which is what the proof of Lemma 10 asks of a sound completion. Lemmas 7 to 11 hold for each $`h \ge 1`$, with Lemmas H2 and H3 for the rule of release. An attempt that is dropped with its series shows at most its image and its score. *Game 9* is unchanged.
- *Game 10* changes on the recentred key only. There [the lemma of its key generation](glaze-helpers-whole.md#1-the-keys) reads the centre $`\mathbf{u}_0`$ as one more estimate of the hidden piece, beside the fraction that [the embedding](pingo-keys.md#5-proof-the-hidden-part-is-an-mlwe-secret) makes by its rounding. So the instance stays that of Lemma K. $`\square`$

*Free fields.* The digest at a helper enters lst only, and a signer forms its own from the roots, so Lemma H1 reads a digest with no preimage as a pool that no honest signer marks ready. Deposits, $`e`$ and $`e'`$ move sums by known amounts (Lemma H3), and Lemma H4 bears each $`z'`$ and the parts of cheaters. A false part of $`\mathbf{u}_0`$ moves the key by a known vector, as a false masked sum does. Lemmas H5 and H6 bear each reply of the engine for the powers.

**Premises and numbers.** Core: MLWE with continuous errors (rung 3), or ML-DSA-65's own MLWE on stock pieces (rung 2), and its SelfTargetMSIS. Machinery (rung 1): ML-KEM-1024 and ML-DSA-87 in key generation, and SHAKE, cSHAKE and SHA3 as random oracles. The base's key generation draws pieces and seeds from these oracles on all rows, so no PRF enters. Blinds, screens and factors add no assumption. The base's count on the integers gives $`Q_a(Z - 1)`$ between 0.11 and 0.22, below the convex estimate of Table 1 on each row, and by the base's terms the reduction loses 0.34 to 0.50 bit beside $`\log_2 R`$.<sup>[computed](../code/calc/variants/helpers_ahead_terms.py) by [the base's module](../code/calc/variants/_shared_lack.py)</sup> So the term of the core lies 0.3 to 0.4 bit over one stock ML-DSA-65 key in gates on a ramp key, and 0.4 to 0.5 bit under it on stock pieces, at an advantage of $`2^{-192}`$. [The margins](../security/margins.md#variants) read the loss at a larger advantage, where it is under 0.1 bit smaller.<sup>estimated</sup> A signature prepares 7 to 200 attempts, so $`2^{72}`$ attempts cover $`2^{64}`$ signatures on all rows, while $`Q_s`$ counts calls and $`Q_p`$ pools.

## 5. A secret first coin

Three quarters of the deposits are for the 257 masks of a direction. A dealer that fixes the verifier's coin ahead can apply it to the masks and leave one answer in place of many [[Boyle et al., 2021](../references.md#bgin21), section 3.1]. Here nobody may know the coin, so the holders make it in shares, as the parties do in section 4 there, for the first level of the folding only.

**Powers, as an ideal functionality.** Each series has a *folding coin* $`z`$ modulo $`P`$, drawn over all sets with the label (first coin, field, pid, series). Put $`\mu_0 = \lambda`$, and let $`U^\ast`$ be the base's, $`C \cap S`$ filled up with the first honest holders. $`\mathcal{F}_{\rm pow}`$ serves one pool beside $`\mathcal{F}_{\rm coin}`$ in step 2, and a holder goes on only after it has passed both. It keeps (D1) and (D5).
- *Read.* It reads the pieces of $`\lambda`$ and of each $`z`$ from their streams, and nothing else of the key.
- *Pass.* The adversary says who passes, and it can let a holder pass only if all honest holders of $`S`$ have started on pid. At the first pass it names values at the $`f`$ places of $`U^\ast`$, for each series and each $`u`$ from 1 to 30. A holder $`j`$ that passes gets its points $`\mu_u(j)`$ of the polynomials of degree $`f`$ through these values with $`\lambda z^u`$ at 0.

**The engine** is [the base's](pingo-coin.md#2-bits-on-points) with residues modulo $`P`$ in place of bits, and with no folding. A cheater can only add known errors to products, and the unknown $`\lambda`$ tests its own powers: true ones meet $`\mu_1\mu_{u-1} = \lambda\mu_u`$, and an error leaves a multiple of $`\lambda`$ that nobody can cancel. Wires, places, views, true replies and complete rounds are those of that file, with the points and weights $`L_j`$ of section 1. A value of a stream is 255 bits reduced modulo $`P`$, and a pad is added toward a higher place and subtracted toward a lower one.

**Table P.** Streams and the chain, beside those of $`\lambda`$ and $`z`$. No other step uses these labels. A stream names its group, $`g_0 = \mathsf{pid}`$ and $`g = g_{31}`$.

| Use | Seed | Label | Content |
|-|-|-|-|
| masks $`\mathsf{m}`$ | set seeds | (power-mask, pid, $`r`$) | one value for each place of round $`r`$, in the order of series |
| blind $`\mathsf{b}_v`$ | set seeds | (power-blind, $`g`$, $`v`$) | one value |
| pads | $`k_{jl}`$ | (power-pad, $`r`$, $`g_{r-1}`$) | one value for each place of round $`r`$ |
| pad toward $`v`$ | $`k_{jl}`$ | (power-verdict, $`g`$, $`v`$) | one value |
| chain | none | (power-chain, $`r`$, $`g_{r-1}`$, reply) | the digest $`g_r`$ in 64 bytes, and in round 30, after these bytes, the weights by series and then by $`u`$, read as values of a stream |

1. *Powers,* in rounds $`u = 1, \dots, 30`$. Each series has one place. Holder $`j`$ sends $`L_j(\mu_{u-1}(j)z(j) - \mathsf{m}(j))`$ plus pads, the coordinator returns the sum $`\mathsf{e}`$, and the holder keeps the wire $`\mu_u = \mathsf{e} + \mathsf{m}`$.
2. *Sum,* in round 31. The call of round 30 gives a weight $`\vartheta_u`$ for each series and each $`u`$ from 2 to 30. The round has one place, with a mask of its own and the form $`\Phi = \sum\vartheta_u(\mu_1\mu_{u-1} - \lambda\mu_u)`$ over all series and these $`u`$. Its wire is $`\mathsf{D}`$.
3. *Verdict.* For each $`v \in S`$ let $`\mathsf{y}^v_j`$ be $`L_j\mathsf{b}_v(j)\mathsf{D}(j)`$ plus the pads toward $`v`$. In one step $`j`$ sends $`\mathsf{y}^v_j`$ for each $`v \ne j`$, and the coordinator returns to $`v`$ the sum toward it. Holder $`v`$ *passes* if this reply plus $`\mathsf{y}^v_v`$ is zero. It then keeps its points $`\mu_u(v)`$ and drops the rest. It tests one reply only.

**Lemma H5 (errors).** At each place of a view let $`\epsilon`$ be the reply less the true reply. Then $`\mathsf{D}`$ is a polynomial of degree at most 32 in $`\lambda`$ and the coins $`z`$, whose coefficients read only errors and weights. On a true view $`\mu_u = \lambda z^u`$ and $`\mathsf{D} = 0`$. If a reply before round 31 is false, the errors name a monomial other than 1 whose coefficient is a nonzero linear form in the weights.<sup>proof; [Lean](../lean/Pingo/Powers/Statement/Lemmas.lean "errors")</sup>

*Proof.* The values obey $`\mu_u = \mu_{u-1}z + \epsilon_u`$ and $`\mathsf{D} = \Phi + \epsilon_{31}`$, and $`\mu_u`$ has degree $`u + 1`$. Take a series with a false reply, first in round $`u`$. For $`u \ge 2`$ the factor of $`\vartheta_u`$ is $`-\epsilon_u\lambda`$. For $`u = 1`$ the factor of $`\vartheta_2`$ is $`\epsilon_1\lambda z + \epsilon_1^2 - \epsilon_2\lambda`$. $`\square`$

Take the premises (E1) to (E5) of [the engine's file](pingo-coin.md#1-setting-and-goal), with Table P for its Table 1 and the labels of $`\lambda`$ and $`z`$ for that of the bits. The environment gets all pieces of $`\lambda`$ and of each $`z`$ under a name of this form once a first honest holder has passed on it, the hidden ones never before, and the points of each holder that passes. Under a name of the plain form no holder starts this engine, since pid hashes the form, and the environment reads $`\lambda`$ there at any time. The event $`\mathsf{B}_1`$, *may pass* and the *middle game* are those of that file, with $`\mathsf{D}`$ for its $`\Delta`$, and in the middle game the pads of hidden pairs and the pieces of masks and blinds for $`U^\ast`$ are exactly uniform. Let $`\mathsf{B}_2`$ be the event that Verdict completes on a false view with $`\mathsf{D} = 0`$.

**Lemma H6 (the middle game).** (a) Lemmas C2 and C5 hold, with signs and with $`1/P`$ for $`2^{-256}`$. (b) Until an honest holder passes on pid, the true replies of each round that completes are uniform given the past, and the adversary's view is independent of the hidden pieces of $`\lambda`$ and $`z`$. (c) On a run that is complete and true, given that view up to a first pass, these pieces and those of the masks for hidden sets other than $`U^\ast`$ keep their distributions. (d) $`\Pr[\mathsf{B}_2] \le Q_h2^{-254} + Q_n2^{-249}`$.<sup>proof; most parts, for one pool and a fixed view, [in Lean](../lean/Pingo/Powers/Statement/Lemmas.lean "sums, pads, blinds, shows, keeps, lucky, roots"), and not C2 (a), C5 (b) or the sum in (d)</sup>

*Proof.* (a) The proofs read only that pads of hidden pairs cancel, that a product has degree $`2f = T - 1`$, that each blind has a hidden piece of its own, and that $`\mathsf{D} = 0`$ on a true view (Lemma H5). (b) Match each place to the piece of its mask for $`U^\ast`$. On any replies a true reply is this piece with a minus sign, plus a function of other pieces and of pieces matched in earlier rounds. So the proof of Lemma C3 (b) stands, for each value of all other pieces. By (a) and the second change, each message of Verdict is uniform or completes a sum of known values. (c) Exactly one value of the matched pieces makes all places true.

(d) Fix the seeds and all streams but the chain. Off $`\mathsf{B}_1`$ the view behind a complete Verdict has a chain of calls made in order, from a name that was hashed after the seeds were fixed. So its errors before round 31 are fixed when the call of round 30, which is new, draws the weights. Call it *lucky* if the coefficient of Lemma H5 is zero. A weight has masses of at most $`2^{-254}`$, which gives the first term. On any other false view $`\mathsf{D}`$ is a nonzero polynomial, a constant if only the last reply is false. All its rounds are complete, so its errors and weights follow from the adversary's view. By (b) the pieces of $`\lambda`$ and $`z`$ for $`U^\ast`$ are independent of that view, with masses of at most $`2^{-254}`$. So the lemma of Schwartz and Zippel gives $`32 \cdot 2^{-254}`$, and a name has one complete Verdict at most. $`\square`$

**Theorem P.** Let $`T \le 32`$. There is a simulator such that, over all runs under one key, failed and unfinished ones included, the environment's views with the engine and with $`\mathcal{F}_{\rm pow}`$ lie within statistical distance

```math
\varepsilon_{\rm pow} = Q_h2^{-254} + Q_n2^{-224} + Q_hQ_n^22^{-512} + Q_h^22^{-512} .
```

The simulator reads the known seeds, does no more work than the honest holders, sets no value of $`\mathsf{H}`$, adds no abort and does not rewind.<sup>proof; [Lean](../lean/Pingo/Powers/Statement/Game.lean "realizes, forwards"), on ideal streams, with work not counted; an honest first run [in Lean](../lean/Pingo/Powers/Statement/Lemmas.lean "passes")</sup> The engine [runs on a toy](../code/calc/variants/ahead_powers_toy.py): five honest runs give true powers, and none of 14 false or replayed replies passes.<sup>measured</sup>

*Proof.* The simulator is that of Theorem C, where each true reply is drawn uniformly. At the first pass it names $`\mathsf{e} + \mathsf{m}(j)`$ for $`j \in U^\ast`$. Such a point reads only sets without $`j`$, so it needs known seeds, and pieces of masks for hidden sets other than $`U^\ast`$, which the simulator draws itself. The last two terms are $`\mathsf{B}_1`$. A pool has at most $`2^{16}`$ attempts, [as in the base](pingo.md#3-the-protocol), and so at most $`2^{16}`$ series. So a run reads at most $`T(30 \cdot 2^{16} + T + 1)`$ values that the middle game makes uniform, at $`19 \cdot 2^{-255}`$ each. This is under $`2^{-224.8}`$, and the second term also holds the one test of a run and the second term of (d). The real and the middle game differ by these terms only. Before a first pass the middle and the ideal game agree by Lemma H6 (a) and (b). At a first pass the view is complete and true, so each wire $`\mu_u`$ has degree $`f`$, the value $`\lambda z^u`$ and the named points, and (c) gives all pieces their distribution. After it all honest holders have sent Verdict, and the remaining tests read known values only. $`\square`$

By Lemma H6 (b), outside these events a false view leaks nothing about $`\lambda`$ or $`z`$, even in a run that no one passes.<sup>proof; [Lean](../lean/Pingo/Powers/Statement/Game.lean "hides") bounds the distance between the real and the ideal view, both taken together with all hidden pieces, and the ideal view is [independent of them](../lean/Pingo/Powers/Witness/Unseen.lean "apart") for an environment that sends no reply to Verdict and does not read points or pieces</sup> If $`S`$ has fewer than $`f`$ cheaters, no bare point is shown, and the named points are independent of the hidden pieces of $`\lambda`$ and $`z`$. Once $`z^2, z^4, z^8, z^{16}`$ are added as four more places, five rounds of doubling give the thirty powers. Lemma H5 also holds for the form by doubling: an error in $`z^{2^k}`$ introduces a multiple of $`\lambda`$ into $`\mu_{2^k}`$, the least $`u \ge 2`$ with a false $`\mu_u`$ has the factor $`\lambda(\lambda z^u - \mu_u)`$, and a false $`\mu_1`$ leaves $`2\epsilon_1\lambda z`$. Because no description contains this form, no key runs it.

**The first level.** In [the base's places](pingo-fixed.md#2-the-relation) $`\mathbf{a}`$ stands in $`Y`$ only at its own places, with the one weight of (R1). Lay the places out in 29 rows of 16: $`\mathbf{a}`$ in the first 17, and the other 179 places but $`x_\ast`$ after it. All free places hold the constant 0, with no mask and no sent value. Let $`X_\iota`$ be column $`\iota`$, for $`0 \le \iota \lt 16`$, let $`X(\zeta)`$ have degree 15 with $`X(\iota) = X_\iota`$, and $`Y(\zeta)`$ alike, and put $`G(\zeta) = \langle X(\zeta), Y(\zeta)\rangle`$, of degree 30. The prover sends $`G(\iota)`$ less a field mask for the 30 points from 0 to 30 other than 15, and $`G(15)`$ is taken as $`Z`$ less the values at 0 to 14. At a coin $`z'`$ the claim becomes $`\langle X(z'), Y(z')\rangle = G(z')`$ on 29 places. With $`x_\ast`$ and zeros it fills 32, and five hashed levels and $`x`$ follow as in the base.

**Deposits.** For a polynomial $`\ell(\zeta) = \sum_u \ell_u\zeta^u`$ the point of $`\lambda\ell(z)`$ is $`\sum_u \ell_u\mu_u(j)`$. The masks of $`\mathbf{a}`$ enter the claim at $`z`$ through one sum for each row, and the 30 masks of $`G`$ through one sum, with fixed polynomials as weights. A helper deposits $`L_j`$ times the product of these points with its points of the masks, summed: 18 values. The other 54 entries, the 13 sums and the 11 later field values keep a deposit each. So $`\mathbf{r}_p`$, which now has 365 values with its 41 for the folding, takes 96 places.

**Steps.** Step 8 splits in three, and a block that signs takes seven rounds.
- 8a. *First part.* The signer takes the series, makes the tests of step 8, and sends leaf, path, $`\chi`$, the later entries and the 30 values.
- 8b. *Coin.* It gets $`k`$, $`\tilde{c}`$, the scores and all first parts, makes the tests of step 9 on them, and lets $`\mathsf{vw}_1`$ hash ct and all of these. It sends $`L'_iz(i)`$ plus pads over $`A`$ with the label (pad, field, $`\mathsf{vw}_1`$, coin). The coordinator returns a value $`z'`$.
- 8c. *Second part.* A call under fold, with a stage of its own, on ($`\mathsf{vw}_1`$, $`z'`$, $`i`$) gives the digest that starts the five levels, and the signer sends their 10 values and $`x`$.
- 9. *Open.* It gets all second parts. The view hashes the signer's own $`\mathsf{vw}_1`$, the $`z'`$ of its step 8c and these parts, and gives one more weight $`\gamma_0`$. The signer computes the weights at $`z'`$, reads its own products at the 18 summed places as a helper does, and adds $`\gamma_0L'_i(\mu_1(i) - z'\lambda(i))`$.

So Open sums to $`\lambda\tilde\Delta - a`$, where $`\tilde\Delta`$ is the check value at $`z'`$ with the summed masks taken at $`z`$, plus $`\gamma_0(z - z')`$. If $`z' = z`$ it is the check value $`\Delta`$ of this folding. Lemma H2 holds with steps 8a, 8b and 8c, each once in a series and in this order, and Lemma H4 treats the coin and the powers.

**Lemma H4 (secret coin).** (a) The messages of step 8b are uniform until all of $`H_A`$ have sent theirs under one $`\mathsf{vw}_1`$, and until then $`z`$ is uniform given the past, all masks and the blinds. Then $`z`$ shows, and nothing more. So a $`z'`$ that is given out earlier equals $`z`$ with chance $`2^{-254}`$ for each series. (b) If $`z' \ne z`$, then $`\tilde\Delta \ne 0`$, except with chance $`Q_h2^{-254}`$ in all, off the event on early names in (c). (c) At an opened view, if $`z' = z`$ and an equation of a cheater is false, then $`\Delta \ne 0`$, except with chance $`Q_h(2^{-253} + 2^{-384})`$ in all and $`2^{-249}`$ for each series. (d) For each $`z'`$ the 40 masked values and $`x`$ of an honest prover are uniform, up to $`2^{-244}`$ per proof and $`Q_h2^{-430}`$ in all, and at $`z' = z`$ its $`\Delta_p`$ is zero. (e) Lemma H3 holds with $`\tilde\Delta`$ for $`\Delta`$, and its part (a) also given all folding coins and powers.<sup>proof; [played on a toy](../code/calc/variants/helpers_ahead_coin.py)</sup>

*Proof.* (a) As for $`a`$ in Lemma H3 (a). The coin has a hidden piece, which $`\mathcal{F}_{\rm pow}`$ does not show. Nothing sent before reads it or the $`\mu_u`$ but deposits under hand pads, and messages of step 8b and early Opens under pads of honest pairs. (b) Fix all seeds, streams and points. The input of vw fixes all of $`\tilde\Delta`$ but the weights, and one value of $`\gamma_0`$ gives zero. (c) A view on which all of $`H_A`$ open has one $`\mathsf{vw}_1`$, under which all of them sent step 8b. By the proof of Lemma 4 (a) the batched claim is false, so the polynomial that the sent values define differs from $`G`$. For this step and for the calls of the later levels, draw ahead the values of all first calls of the folding, which are independent of $`z`$ and of the values at other stages. Then both are fixed by $`\mathsf{vw}_1`$, which an honest signer formed while $`z`$ was uniform, and a signer runs step 8b once in a series. They agree at 30 points at most. The later levels are the base's. (d) As Lemma 4 (b). (e) The points $`\mu_u(j)`$ are true and have degree $`f`$, so the products have degree $`2f`$. The proof reads of $`\Delta`$ only that it is free of $`\lambda`$, and $`\tilde\Delta`$ follows from masks, $`z`$ and view. The named points of the $`\mu_u`$ do not read $`\lambda`$, and those at corrupt places follow from their seeds and the replies of the engine. $`\square`$

In the theorem, Game 1 also reads the calls that give $`\mathsf{vw}_1`$ and the digest of step 8c. Game 3 drops the same aborts for the labels of Table P, of $`\lambda`$ and of $`z`$, and for honest code of this engine. A stream under these labels holds no digest but pid and those of the chain, so (P1) to (P3) stay for all other steps. It first puts $`\mathcal{F}_{\rm coin}`$ in place, where the engine for the powers is a part of the environment that reads no bit $`b_U`$ and no label of Theorem C. Then it puts $`\mathcal{F}_{\rm pow}`$ in each pool of this form. The premises of Theorem P hold as those of Theorem C do, and in pools of this form only deposits, step 8b and Open read $`\lambda`$, $`z`$ or the powers, at holders that passed both engines. A holder that passes one engine only does not go on. A refusal in one engine closes the pool, which the environment of the other plays by delivering nothing more, and neither engine shows a value that the other reads. All that pass hold points of the same polynomials, so tr needs no digest of this engine. At $`Q_n \le 2^{64}`$, $`\varepsilon_{\rm pow} \le Q_h2^{-253.9} + Q_h^22^{-512} + 2^{-160}`$.<sup>[Lean](../lean/Pingo/Powers/Statement/Game.lean "figure")</sup> Game 4 draws the messages of step 8b uniformly and reads $`z`$ from them. It sets the sums modulo $`P`$ to the keys only if also $`z' = z`$ and $`z'`$ was not given out before $`z`$ showed. The sums in $`\mathbb{L}`$ follow section 4, whatever $`z'`$ is. Folding coins and powers are then read nowhere else. The errors of Lemma H4 lie inside $`Q_h2^{-251}`$ and $`Q_a2^{-230}`$. The proof needs the check on the powers: with errors there, whether the locks open would depend on honest masks. We know no attack that uses false powers alone. The check itself must show nothing, since its value on a false view can be a known multiple of $`\lambda`$ (Table 4).

## 6. Rows

The theorem of section 4 is stated on the rows of Table 1. Costs are in [Table 5 of the file on keys](glaze-helpers-whole.md#5-costs).

**Table 1.** Parameters, with cells of 10 bits and no centred row. Variances and $`B`$ come from the model behind the base's Table 5, and $`\Lambda`$, $`n_E`$ and $`Q_a(Z - 1)`$ from a convex estimate and Chernoff's bound in place of its count on the integers. The last column is Chernoff's bound on a total of all scores beyond 7.3 nats, at the worst count of cheaters. The proof takes the count on the integers for $`Q_a(Z - 1)`$, which lies below the column of that name on each row, at 0.11 to 0.22 (section 4). A star marks a recentred key. Its $`B`$ and $`\Lambda`$ are those of the linked row, where the model gives 0.1298 and 3.71.<sup>[computed](../code/calc/variants/helpers_ahead_costs.py)</sup>

| Key | $`f + 1`$ of $`N`$ | variance of a rest | deviations | $`B`$ | $`\Lambda`$ | $`n_E`$ | format passes | attempts | $`Q_a(Z - 1)`$ | $`\log_2`$ of the tail |
|-|-|-|-|-|-|-|-|-|-|-|
| ramp | 3 of 5 | 1.516 | 115,000; 20,250 | 0.0658 | 1.08 | 12 | 0.972 | 3.0 | 0.176 | −2,946 |
| ramp | 3 of 9 | 1.761 | 115,000; 20,250 | 0.0716 | 1.17 | 13 | 0.972 | 3.3 | 0.256 | −2,484 |
| ramp | 4 of 7 | 1.716 | 115,000; 20,750 | 0.0805 | 1.53 | 14 | 0.963 | 4.8 | 0.187 | −1,409 |
| ramp | 4 of 10 | 1.892 | 117,500; 20,750 | 0.0845 | 1.60 | 14 | 0.960 | 5.2 | 0.255 | −1,234 |
| ramp | 5 of 9 | 1.871 | 120,000; 21,500 | 0.0914 | 1.94 | 15 | 0.936 | 7.5 | 0.250 | −727 |
| ramp | 5 of 13 | 2.049 | 120,000; 21,000 | 0.0981 | 2.08 | 15 | 0.949 | 8.5 | 0.265 | −627 |
| ramp | 6 of 11 | 1.994 | 120,000; 21,750 | 0.1037 | 2.42 | 17 | 0.928 | 12.2 | 0.201 | −488 |
| ramp | 7 of 13 | 2.096 | 125,000; 22,500 | 0.1116 | 2.81 | 18 | 0.879 | 18.9 | 0.237 | −392 |
| [ramp\*](glaze-helpers-whole.md#3-the-rows) | 9 of 17 | 2.257 | 127,500; 23,250 | 0.1296 | 3.69 | 20 | 0.823 | 49.8 | 0.218 | −239 |
| stock | 3 of 5 | 2.111 | 105,000; 21,500 | 0.1074 | 1.76 | 15 | 0.950 | 6.1 | 0.193 | −1,050 |
| stock | 4 of 7 | 4.312 | 110,000; 23,250 | 0.1660 | 3.13 | 19 | 0.864 | 26.6 | 0.268 | −293 |
| triangle | 3 of 5 | 1.250 | 105,000; 21,000 | 0.0838 | 1.37 | 13 | 0.964 | 4.1 | 0.244 | −1,813 |
| triangle | 4 of 7 | 1.250 | 107,500; 21,500 | 0.0953 | 1.81 | 15 | 0.950 | 6.4 | 0.189 | −902 |
| triangle | 5 of 9 | 1.250 | 107,500; 22,000 | 0.1050 | 2.23 | 16 | 0.932 | 10.0 | 0.221 | −548 |
| triangle | 7 of 13 | 1.250 | 110,000; 23,250 | 0.1191 | 3.00 | 18 | 0.864 | 23.3 | 0.216 | −351 |
| triangle | 9 of 17 | 1.250 | 112,500; 24,000 | 0.1324 | 3.78 | 21 | 0.804 | 54.6 | 0.235 | −229 |

The model omits the width of the whole key from the format. Without recentring, the rule of Table 1 gives the starred row 54.5 attempts rather than 49.8, and 7% more bytes at five rounds. The minimum number of attempts over pieces and deviations goes up by 7%. At 9 of 25 the same rule gives 389 attempts in place of 61, at $`B = 0.194`$ on a chain of 26, and 1.2 MB sent by each signer over eight rounds instead of 174 kB. The minimum there is 348 compared with 58, at $`B = 0.18`$, or 370 with $`B`$ at most 0.17, on a chain of 24. None of these points is covered by the proof, which requires $`B \le 0.17`$ and $`n_E \le 21`$, and the figures at 9 of 25 are rough.<sup>[computed](../code/calc/variants/helpers_ahead_keys.py)</sup> On pairs and a triangle, just $`3 \cdot 2^{f-1}`$ sets are able to sign.

## 7. Rules and attacks

The base's Table 9 and its rules apply, with series for blocks in the rule of one call and with two exceptions. The blinds are used across the whole pool, and blinds, screens, factors and hand pads cannot read the view. Screens and factors are each confined to one series, and keys, pads over $`A`$, masks and locks read vw or vw′, or $`\mathsf{vw}_1`$ in step 8b, as set out in the rules below.

**Table 2.** What a corrupt coordinator and $`f`$ holders get from the new messages.

| Move | What happens |
|-|-|
| Change, drop or swap a deposit, or apply other weights | $`e`$ or a key moves by a known amount, and the locks stay shut but for a guess of the blind. |
| Replay deposits or MACs of another pool | They name another pid. The sums are off, and the MACs fail. |
| Show a helper another digest | Its tr differs, so no honest signer is ready. |
| Return a false $`e`$ or $`z'`$, or one before all have sent | The factors turn $`e + a \ne 0`$ into uniform values. |
| Show signers different views, $`e`$ or $`z'`$ | Pads over $`A`$ do not cancel. |
| Call two blocks of one series | The first call takes the series, and the second is refused. |
| Send a false $`\chi`$ | $`\Delta' \ne 0`$. A changed honest $`\chi`$ is found by its owner. |
| Change, split or replay a reply of the engine for the powers | No honest holder passes on false powers, but for a root of a polynomial in $`\lambda`$, $`z`$ and the weights, and nothing shows (Theorem P). |
| Spend series on false proofs | Each tests one guess of $`\lambda`$ or $`\lambda'`$, or 30 of $`z`$, and uses up the pool. |

[A toy](../code/calc/variants/helpers_ahead_toy.py) runs some of these moves at real sizes and in both fields. In it, key generation, coin and window, commitments and responses are ideal or omitted, and a move is counted as passing when the honest signer's lock opens. With the helpers absent, true proofs open every lock. A claim of three nats, a shifted $`e`$, a false $`\chi`$ or a second call in a series leaves the honest lock shut.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>

**Required rules.** Every rule below protects a step of section 2 or section 5 from an attack that succeeds if the rule is omitted, and the proofs in sections 3 to 5 draw on it. Table 3 gives the tests of Tables A to C, each with the moves it stops. Each rule was run twice. The first run omitted the rule, and the false score or the named value got through. The second kept the rule as a control, and it did not get through. [The toy of Table 2](../code/calc/variants/helpers_ahead_toy.py) covers ten of them. [Another toy](../code/calc/variants/helpers_ahead_coin.py) simulates the coin and the free places on a variant of the base's relation with ideal powers and no check in $`\mathbb{L}`$. Several are also exercised by [the crate's tests](../code/glaze/helped/tests/ahead_cheats.rs), at real sizes under the feature lab.

- *The screen $`a`$.* If $`e = \lambda\Delta`$ is in the clear, the cheaters return $`e = 0`$ and a false score opens the honest key. A claim of three nats then passes, and with every rule in place it fails.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *The factors.* If key plus blind times check value opens, a corrupt signer recovers $`\lambda\Delta`$ from its own key and after that the honest key, and a claim of three nats then passes. With every rule in place, neither occurs.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *One series per factor.* Two series under one $`\nu_i`$ yield the blind $`\lambda`$, after which every lie passes. In two more series, for instance, a claim of three nats passes.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *Hand pads.* A bare deposit over the deposit of 1 is the helper's point of a mask. Combined with $`f`$ corrupt points, it reveals the honest direction, all 257 of its values.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *The echo of the toss.* A polynomial with a chosen value at 0 passes through the point of a lone honest signer, and the cheaters choose their rotations. A true proof then passes in a shell that a fair toss permits only once in $`2^{17}`$. With every rule in place the echo is refused.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *The series is taken in one act.* Two racing calls produce two proofs and two Opens under one screen, and hence the blind. A claim of three nats then passes in another series. With every rule in place the second call is refused.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *The coin opens after the first parts.* A prover knowing $`z`$ shifts one value of $`G`$, so that a score of three nats passes.<sup>[measured](../code/calc/variants/helpers_ahead_coin.py)</sup>
- *Free places are constants.* If those places hold free values, a direction thirty times too long passes. If they do not, it fails.<sup>[measured](../code/calc/variants/helpers_ahead_coin.py)</sup>
- *The rules of the engine for the powers* are given in Table 4. If $`z`$ is visible ahead of time or $`\lambda`$ is visible, every false score passes. So the duty of [the base's limit 4](pingo.md#8-rules-attacks-and-limits), which no toy runs, also covers this engine, the deposits and Open: time must show no secret there.
- *The check in $`\mathbb{L}`$.* A free $`\chi`$ shifts a score by any multiple of $`\delta`$, which turns the test off. Under a false $`\chi`$, a score shifted by three nats passes.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *Blocks are numbered through the pool, and places name $`(b, k)`$.* Otherwise a single mask of a score and a single rotation are reused over several attempts, and differences expose the honest scores. Twelve scores under one mask expose each to within 12 steps, while scores have a deviation of 40. Under one hand pad, the two deposits for $`Y`$ from each of the two helpers yield $`\lambda'`$, after which a false $`\chi`$ passes.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *No two deposits share a hand pad, so the place names the kind.* Builds that write 0 for the pool and a bare number for a series or a block need it. Without it, the coordinator and one corrupt signer at the first place, with no other cheater and no message, recover three things. They recover $`\lambda`$ in both forms, all 128 coefficients of an honest $`\kappa`$ in the plain form, and the folding coin $`z`$ of series 0 in the form of section 5.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>
- *Keys read the view.* A true run reveals them. If keys repeat, the keys from a true run open the lock on a claim of three nats.<sup>[measured](../code/calc/variants/helpers_ahead_toy.py)</sup>

**Effects of dropped tests.** [A toy](../code/calc/variants/helpers_ahead_inputs.py) runs the moves of Table 3 against the tests of Tables A to C. In it, key generation (without a key check) and both engines are ideal. The attempt is small, with a response that no stock verifier reads.

**Table 3.** Moves of a lying coordinator and two cheaters, and false values in the description. Each worked with the tests of its line dropped. The move on the carrier needs two builds among honest parties, which lie outside the model.<sup>[measured](../code/calc/variants/helpers_ahead_inputs.py)</sup>

| Table | Test dropped | What showed or passed |
|-|-|-|
| A | a row of the table; the row from the store | the key, or a release with no window |
| A | sizes of pairs and triangle; disjoint with covering; holders with covering; the carrier, under two builds | the key |
| B, C | a key under this protocol, with the form and with $`A`$ in the approval | one honest approval signed under a key of the base |
| B | the echo | the coordinator set the toss, and the pool signed on it |
| B | $`2f + 1`$ holders | the coordinator set the toss among four holders on ideal engines, and the pool did not sign; [the real engines](../code/calc/variants/ahead_powers_toy.py) passed no honest holder on true sums |
| B | both ends in a MAC | three honest signers were ready on three false polynomials, and no block signed |
| B | $`f + 1`$ signers; a worker set | a release on shares that no key check read |
| B | a signer forms the digest | the toss opened before the roots |
| C | the approval names $`A`$ | it was spent on other signers |
| C | the length of a context | a message that nobody approved was signed |
| C | the series is taken | the difference of two directions |
| C | the place of a leaf | a direction was picked after the toss |
| C | bits $`\chi`$, in a build that carries each as a number or adds the whole word in $`\mathbb{L}`$ | a false score, moved by 64 of 256 steps, or by four steps beside two cheaters at neighbouring places; where both fields read the low bits, as specified, the move fails |
| C | no value at a free place; one second part each | a false score |

A key of the base names no form of this protocol, nor do its approvals name any $`A`$, so the move on it failed whenever even one of its three tests was kept. Any two of *holders*, *disjoint* and *covering* imply the third, so a move drops two of them together. With both blinds set to zero, the moves on the form, the own $`\chi`$, the own second part, the $`z'`$ of the own step and $`e`$ in vw′ went through once their test was dropped, so they are stopped by the check. The proofs invoke these rules, plus $`A`$, form and series in pid and one first part each (step 9 reads it, so a signer that lacks one refuses that step).

**The engine for the powers.** [A toy](../code/calc/variants/ahead_powers_toy.py) carries out the moves of Table 4 on the engine of section 5 at its real size of thirty powers. The false scores, the move on the view in the pads of rounds and the move on a pass before step 3 are tried on six powers and on the small attempt behind Table 3. One of the false scores, with the round taken out of the places of masks, also runs at real sizes, on the relation of [the toy of Table 2](../code/calc/variants/helpers_ahead_toy.py), with no check in $`\mathbb{L}`$.

**Table 4.** Rules of the engine. Each move worked with the rule of its line dropped.<sup>[measured](../code/calc/variants/ahead_powers_toy.py)</sup>

| Rule dropped | What showed or passed |
|-|-|
| the test of the reply to Verdict; weights after round 30; each power in the sum | false powers passed, by the coordinator alone |
| the length of a reply, where a build leaves a missing place out of the sum | the same |
| products with $`\mu_1`$ and $`\lambda`$, where a build takes $`z`$ and 1 | the same, since the error of the sum is then known |
| a blind for each target | the same, beside one cheater |
| the target in blind and pads together | the same, by the coordinator alone |
| the mask of round 31 (also by the coordinator alone); the blind (beside one cheater); the target in the pads (beside two) | false powers passed in one series and $`\lambda`$ showed, and then a false score passed in another, for all three rules |
| one reply for each round; pads; round, series and name in the places of masks | $`z`$ showed in a run that passed, and then a false score passed, for all five rules; pads were played among seven holders beside three cheaters; series and name show two coins up to their order, so one of two calls passed; a second delivery in round 30 showed $`\lambda`$, which also passed a false score |
| the view in the pads of rounds | where a name repeats at one helper, a changed reply showed $`z`$, and then a false score passed |
| the view in the pads of Verdict | beside two cheaters, the three honest holders passed on three views of round 31, and the powers were true |
| the view in blinds and pads of Verdict together | all five holders passed on five views of round 31, by the coordinator alone, and the powers were true |
| labels of its own, where a mask reads the stream of $`z`$ | $`\lambda`$ showed once $`z`$ opened in step 8b, and the false score of that call passed |
| a pass before step 3 | a pool was ready on false powers |

The false score was tried for each rule whose omission revealed $`\lambda`$ or $`z`$. The view is an input to the weights. When it was in neither the labels nor the weights, moves on split views in round 1, 15 or 30 passed, and the coordinator made them unaided. The proof calls on further rules: one form for each value, the test on the length of a reply in a build that reads a missing value as zero, the view in all labels, the view in the blinds of Verdict, the test that the form has this engine, and the rule that a refusal closes the pool, so that there is one try at Verdict.

**Limits,** the worst first.

1. *Any $`f + 1`$ of the $`N`$ key holders possess the key,* whenever their stores leak, and signing needs only one honest approval. A small family is no exception, even for sets that cannot sign: key generation draws every piece from seeds that only sets of $`f`$ parties lack. Because the masked sums are not tested on a ramp, or on pairs and a triangle, one corrupt party can spoil the key undetected during key generation, or keep a veto on it, as in [the base's limit 2](pingo.md#8-rules-attacks-and-limits).
2. *Copied state and repeated bytes* lie outside the model. With $`f`$ cheaters no co-signer stops a copied signer, and [section 3](#3-lemmas) says what each repeat reveals.
3. *A false deposit* spoils its series or the pool, looks like any other failure and identifies nobody.
4. *A pool serves one set of signers,* needs all $`2f + 1`$ holders for [37 or 38 rounds](glaze-helpers-whole.md#5-costs), and is lost with any signer or the coordinator. A block that signs takes five rounds, or seven with the secret coin.
5. *The exponent is that of $`f + 1`$ signers with long rests,* seeds grow as $`\binom{2f}{f}`$, and with spare holders the estimates grow as $`2^N`$. This ends the design near nine signers.
6. *Models.* The theorem of section 4 covers static corruption and classical queries, with an adversary who sees only the replies, which means no secret may show in the timing. [Guessing the corrupt set](pingo-helpers-ahead-as-specified.md#2-other-descriptions-and-adaptive-corruption) lifts it to adaptive corruption in the specified form. Nothing is proved for strong unforgeability or for quantum queries. Limit 8 of the base also applies: an approval specifies no block and no count, so a host that keeps one can use it for many signatures of its message.

**Code and Lean.** [The crate](../code/glaze/helped/src/ahead/README.md) implements both forms. Among the steps this file adds, Lean covers [the engine for the powers](../lean/Pingo/Powers/Statement.lean): Theorem P on ideal streams (with no repeated bytes and no guessed seed, and without counting the simulator's work), Lemma H5 and most parts of Lemma H6. Lean does not cover how this engine enters the games of section 4, or the form by doubling. It also [relates the crate](../lean/TIES.md#pingo-with-helpers-ahead) to a text of [the specification](../specs/glaze-helped-ahead.md) on twelve of its rows, under premises that Lean does not prove and without any game or bound.

## 8. Credit

[Helped Moulin](../ideas/test-hidden/moulin-helped.md#macs-prepared-by-the-majority) already has unchecked products of degree $`2f`$ as MACs, deposits under pairwise masks, one key for a batch, a check value that opens under a one-time mask (there $`\phi`$, here the screen) and a fresh factor for each signer. These descend from [Dalskov and Escudero](../references.md#escudero-dalskov) (section 4), where $`2f + 1`$ parties prepare MACs so that $`f + 1`$ finish alone, and from [SPDZ](../references.md#spdz). Opening a value under a mask and multiplying by a prepared product is [Beaver's trick](../references.md#beaver). The test for zero by a fresh random factor is that of [Chida et al.](../references.md#chida18) (Protocol 3.7). Their section 5, on reactive computation, keeps the key unopened so that it can be used again, as does the second paper on SPDZ. [Helped Gyre](../ideas/test-opened/gyre-helped.md#conditional-release-of-the-mask) locks each signer's seed under that signer's own key. [Gordon, Starin and Yerukhimovich](../references.md#gsy21) let many parties with an honest majority prepare for a committee that may have a dishonest majority (sections 1 and 3), and the pool here has this shape. The check, its masks and the lock belong to the base, and [its credits](pingo.md#9-credit) name their sources.

Mac'n'Cheese ([Baum et al., 2021](https://eprint.iacr.org/2020/1410), sections 2.2 and 4.3) has one verifier check fully linear proofs on precomputed MACs for the prover's masks, and [Escudero et al., 2024](../references.md#epsw24) (sections 1.2 and 4.1) has many verifiers check them under a shared key, with a dishonest majority. There the MACs arise from vector OLE with no helper, as in [Glaze with proofs by vector OLE](../ideas/test-hidden/glaze-cheaper-parts.md). The trusted dealer of [Boyle et al., 2021](../references.md#bgin21) (sections 1.2 and 3.1) is a verifier that leaves before the inputs, and [Boyle et al., 2025](../references.md#bghin25) let this dealer be corrupt if no party is, beside any number of parties. With two parties this corresponds to the setting $`f = 1`$. The check in this note has several helpers that may be corrupt and leave, and a verdict that opens only as keys. The dealer of 2021 also draws the coins early, so besides masks and coins it leaves only one masked sum and its answers to the queries. Section 4 of that paper has the parties compute coins and answers by general MPC. Section 5 does the same for one coin, using 30 checked products on the base's engine, with [its credits](pingo-coin.md#9-credit), and after the message a hash draws the rest. The point that cheaters can only add known errors to products, which random factors reduce to a guess, is from [Genkin et al.](../references.md#gipst14). One secret factor shared by all wires stems from [Chida et al.](../references.md#chida18) (Protocol 4.1, Lemma 4.2), who run the circuit twice for it. The batched test of neighbouring powers derives from set-ups for powers of a secret, as in [Nikolaenko et al., 2022](https://eprint.iacr.org/2022/1592) (section 3), where it is done with pairings.
