# Glaze on a lasting engine key: chosen bytes, repeats and clones

The setting here is Glaze on a lasting engine key, where a party draws the secret values of a run by hashing its own key with bytes that its caller supplies. At issue is what happens when the adversary chooses those bytes, when they repeat, or when a clone replays them.

Theorem 1 settles the case of chosen bytes. Even if the adversary names every byte fed to starts and calls, the forgery bound of the closed bound BD continues to hold, provided that:

- each party's own key stays secret, as do the few draws that are not hedged;
- no start comes twice and no process is cloned;
- the salt before each list of marks is new.

All queries are classical. Outside section 5, which handles adaptive corruption, corruption is static. The theorem applies whether the key is dealt or generated. It adds the term $`RQ_h2^{-255}`$ to BD and, on a generated key, puts $`\varepsilon_{\rm call} + \varepsilon_0`$ under the factor $`R`$. Neither change moves a margin.

Theorem 1 does not cover repeats. Sections 3 and 4 give the attacks. A single repeat of a set-up reveals the party's share of the engine key to a corrupt partner. Repeated or cloned pools produce exact equations on that share even with good signers present. Consequently, a party that is hit counts as corrupt. These attacks motivate the duties of the host in section 5.

The present file depends on the files on [calls](glaze-lasting-calls.md), [the bound](glaze-lasting-bound.md) and [marks](glaze-lasting-marks.md). SP denotes [the specification](../specs/glaze-lasting.md). LP and LS denote the files on [sessions](glaze-lasting-pool.md) and [the set-up](glaze-lasting-pool-setup.md), and J6 and J7 denote sections of [the joined specification](../specs/glaze-joined.md). CL means [the file on calls](glaze-lasting-calls.md) together with its called game, BD means [the closed bound](glaze-lasting-bound.md#2-the-theorem), and LM means [the file on marks](glaze-lasting-marks.md). The notation is that of these files.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. The answer

A start *comes twice* if two starts of one party take equal task, count and bytes. All draws of a run follow from these, the own key, sid and the bytes of later calls. So a coordinator that lists the old nonces again gives the second run the old sid and all old draws, as a clone of the process has them. A party is *hit* by such a start, by a clone or by a restored disk, and it is *good* if it is honest and never hit.

| Event at an honest party $`j`$ | Result | Runs on one name |
|-|-|-|
| known, chosen or repeated bytes of starts and calls, with a secret own key and no start twice | the bound holds, also under crashes (Theorem 1) | |
| all bytes before the list of marks are chosen, on a disk that ends a write of an equal block sooner, or stuck, if it also drops the block of a cut write | [free bets on digits](glaze-lasting-marks.md#3-crashes), as after lost marks | |
| key generation twice, beside $`T - 1`$ cheaters | version 2: a planted signing key (Proposition 7); version 3: a verdict of the key check for each repeat | 2 |
| a set-up twice, beside one corrupt partner | its share of the engine key and its digits toward this partner (Proposition 3) | 2 |
| a pool, with $`j`$ as the only honest signer | the engine key (Proposition 4); the signing key (Proposition 6) | 3; 2, given two passes of one attempt |
| a pool, beside good signers, to the coordinator alone | $`\kappa`$ and single scores (Proposition 6); exact equations on its share of the engine key (Proposition 5), which fix it by Table 4 | 2; 5, tossed 7 |
| a pool on session keys, to the coordinator alone | [κ, from two proofs on one key block](glaze-joined.md#10-rules-that-must-not-be-dropped) | 2 |
| clones before a column test; a restored disk | lost marks, of which [about 9,200](glaze-lasting-marks.md#4-from-lost-marks-to-the-key), or 6,100 if 16 bet side by side, open the way to both keys for $`T - 1`$ cheaters; counts; on such a disk one restore makes bets free if no fresh bytes stand before the list | |

**Table 1.** The counts for pools take 8,192 slots in the fifth line and 18 blocks with 18 groups of row 142 in the sixth, where the step from equations to the share is computed on a model. Smaller pools take more names. One share beside $`T - 1`$ stores, or $`T`$ shares of parties that are hit one after another, give $`\mathsf{sk}`$.

With $`\mathsf{sk}`$ and their stores, $`T - 1`$ cheaters hold the share of each party. So in each session with one honest signer, recorded or new, they form its phase, its shares of all slots and its score. [The count on known scores](lower-bounds/coin-stores.md#1-one-coin-in-two-sets) then gives the signing key after $`2^{28.7}`$ releases on row 142, or fewer, since its variance $`V`$ is then $`B^2`$.<sup>[estimated](../code/calc/bounds/coin-stores.py)</sup> A play at 5 of 5, scaled to this row, takes $`2^{24.6}`$.<sup>[measured](../code/calc/security/attacks-glaze-lasting-known-coins.py), scaled</sup>

## 2. Chosen bytes

| Call | Hash | Its input beside the bytes | What makes the input new |
|-|-|-|-|
| start of a pool (SP 9; J6 for pools on session keys) | hedge, step 16 or 0 | own key, $`g`$, party, task, count | the premise below |
| start of a set-up (SP 5) | setup-start | own key, party, task, count | the premise below |
| Commit, Score, Prove or Fix (J7) | hedge, steps 2, 3, 4 | own key, $`g`$, party, sid, block, request | one draw for each step of a block; sid |
| run of key generation | run | long-term seed, did, party, count | the premise below |

**Table 2.** The calls of the crates that take bytes. Transfers, trees, links and the engine draw from the strings of a start, and a set-up uses no key of ML-KEM.

**The supplied game** is the game of BD without its premise (P4). The adversary names the bytes and the count of each call of Table 2, under this premise: no start of a pool, of a set-up or of key generation comes twice. Caps count starts, whatever the count says. No process is cloned. The own key is that of SP: drawn by the dealer, or a hash of the name of the record, the party and its $`N - 1`$ pair keys with $`N \gt T`$.

These draws take no hedge and stay uniform and unseen: long-term seeds, the bytes of a dealer, the keys and coins that [dealer and holders](glaze.md#the-deal-the-reservation-and-the-coordinator) draw for links, seals and signatures of a deal, the key of the host's tag on the string of a key, the bytes in the mark of a drop, and the string to which a party reports its store. One more draw lies on the path of each session: the fresh bytes in the *salt* before the list of marks. The salt serves premise (P3), which part (a) of the theorem keeps and part (b) replaces by the duties on disks that SP asks.

With a count that never repeats, a host keeps the premise on starts no matter what its source of bytes returns. A sound source keeps it too, barring a collision of 64 bytes. The code, however, checks the caps $`2^{10}`$ and $`2^{20}`$ against the count only, so a caller that relies on the source has to cap starts itself.

**Theorem 1 (the hedge).** (a) In the supplied game,

```math
\Pr[\text{win}] \le [{\rm g}]\,\varepsilon'_{\rm gen} + R'\,(\varepsilon_{\rm call} + \varepsilon_0) + R\,\big(\mathsf{B}_0 + Q_h2^{-255}\big),
```

with $`R' = 1`$ on a dealt key and $`R' = R`$ on a generated one. The same two changes, with $`\varepsilon_{\rm once} + \mathsf{Chan}`$ under $`R'`$, carry [Theorem A](glaze-joined.md#7-the-theorem) with Corollaries A1, A2 (b) and A3, [Corollary D2 (a)](glaze-narrower-key.md#2-the-levelled-map), Theorems [S](glaze-small-pool.md#4-lemmas-and-theorem), [H](glaze-groups.md#4-the-theorem) with Corollary H1 and [B](glaze-tossed-proof.md#4-the-theorem) with Corollary B6, and Theorems Q1 and Q6 and Corollaries Q7 and Q8 of LP (the last for pools on session keys), to steps that take their bytes by Table 2. Reductions, instances and counts stay. (b) Under the duties (D1) to (D7) of [section 3 of LM](glaze-lasting-marks.md#3-crashes), where a raised count lasts like a reported write, the bound holds in its crash game on supplied bytes. On a disk that shows equal blocks, with no restore, it holds so if each salt holds the numbers of opening and write of Corollary 4 (b) there, whatever bytes stand beside them. Where an equal block ends a write sooner, it fails if the adversary names the whole salt.<sup>proof, at the marks of these statements; (b) given Theorems 2 (a) and 3 and Corollary 4 of LM</sup>

*Proof.* (a) A call *draws* if it passes all tests that change nothing. A refused call shows nothing of its hash. To *carry* an event is to end the game there and count it as a win, until a later game prices it.

*Step 0, calls.* Make the first steps in [the proof of Theorem 1 of CL](glaze-lasting-calls.md#4-the-departures). Drop the tests of its line 6b, among them the tags on store and marks, and with them the host's tag and the digest of an entry. These values leave no process and no disk, and they pass on unchanged stores. The reduction of its Lemma 2 passes bytes and counts on, and the test on zero bytes now reads a public value. We are in the game of its Lemma 1, which is [game U](glaze-lasting-steps.md#2-the-plain-game-under-a-log) with further values in view.

*Step 1, the key.* On a generated key make steps 0 and 1 of [Lemma G′](glaze-keygen.md#2-the-model-and-the-lemma), or in version 3 of [Lemma 4 on groups](glaze-group-keys.md#3-what-stays-hidden) as Corollary H1 reads it. Step 0 there asks only that the inputs under the hidden seed differ. The test that seed and bytes differ tries one guess of the seed, and we count it as a call. Then split the win over the numbered names and make steps 2 to 4. They read runs of key generation and calls under its labels, and no step of signing, so they stand before the rest of Game 1, at their price inside $`\varepsilon_{\rm K}`$. They give the claim on pair keys in part (c): a key of two parties of $`H^\ast`$ under the counted name is uniform, equal at both ends, independent of all other values and read by no message of key generation. From here on *honest* speaks of the processes of $`H^\ast`$ under this name. All others hold no such key, and the game runs them on their code. Step 3 counts their calls as queries. On a dealt key take the deal that is handed out.

*Step 2, tests on keys.* The own key has two readers left beside Table 2: the tests that keys are not zero and differ, and the digest of the $`N`$ keys at a load and a start. Carry each failure of the first that reads a hidden key, and each pass of the second on unequal inputs. [Lemma 1 (ii) of CL](glaze-lasting-calls.md#2-refused-calls-and-the-owed-write) prices both in Game 2. Off them the verdicts follow from the names of key and load and from keys that meet $`U^\ast`$, which the game knows.

*Step 3, the own key is hidden.* Carry each query, other than by the dealer or the processes of its holders, that holds (i) a pair key of two parties of $`H^\ast`$, (ii) a hidden string of the deal, that is its bytes, seed or key or a seed or root inside $`H^\ast`$, or (iii) the own key of $`i \in H^\ast`$ under hedge, setup-start or the digest of keys, beside the number $`i`$. Honest code reads these strings only as inputs of hashes, so answer its calls on them from private tables. The two games agree up to such a query. In the second one a derived own key is a value of a private table, since $`m \ge 2`$ puts a key of (i) into its input, and a drawn one is uniform by itself or by (ii). All later reductions hold these strings and test the events. In Game 2, after the step to one deal, (i) is the stop of [Lemma F](glaze.md#the-pool-on-the-engine) and (ii) that behind $`\varepsilon_{\rm run}`$, so $`R\,\varepsilon_{\rm K}`$ pays both once. There own keys are independent of the view, and a query of (iii) names one party, so it costs $`RQ_h2^{-256}`$, inside the new term.

*Step 4, fresh values.* The hashes of Table 2 are now private random functions at honest parties. A count has eight bytes at the end of its part. So by the premise all starts have distinct inputs, and their values are uniform, independent and unseen. A block takes each of its steps once, so two calls on blocks that draw have one input only if two runs of a party have one sid. Carry this event. Up to it each such call gets a fresh value too.

*Step 5, the rest.* The proofs behind BD get these fresh values by stops at a query that holds the bytes of a caller. Leave these stops out. They stand in the paragraph *Coins* of Lemma F, in [the paragraph on Game 1 of the joined form](glaze-joined.md#4-the-pool), in the lines on starts in Tables 2 and 3 of CL, in the first stop in the proof of Lemma T, and in the paragraphs on counts in the proof of Theorem LT1 (a) and on families in that of Lemma 1 of CL. Step 4 stands for the last two. The stops at the outputs stay, at their counts: $`\mathsf{Chan}`$ keeps the strings of a start, Lemma T its third string with keys and seeds of draws, and $`\varepsilon_1`$ the 32 hedged bytes of a call, seeds and secrets. The event of step 4 needs two equal nonces or a collision under sid, which $`\mathsf{Chan}`$ prices. No other step reads the bytes of a caller, so the proof of BD runs on unchanged, with Game 1 after the split on a generated key.

For the other theorems keep of step 0 the dropped tags and digests, and read $`\mathsf{Pair}`$ and $`\varepsilon_{\rm run}`$ for $`\varepsilon_{\rm K}`$, with the tests on keys as Corollary A2 and Table 1 under Theorem H price them.

(b) Theorem 3 of LM changes the reduction in step 0 only, and this reads no byte of a call. A start follows a reported raise of its count, so no count repeats. The reduction of Corollary 4 reads no byte of a call either. By its part (b) no two salts agree, so it leads to $`\mathsf{U}_0`$, where steps 1 to 5 run by the proof of Theorem 2 (a) there. For the failure, name a new salt for each life and repeat it in the test act. Then a pass repeats the block of the load and a failure is new, so a crash between the two times makes the bet free. $`\square`$

For $`Q_h = 2^{128}`$ the added term equals $`R\,2^{-127}`$. At $`Q_{\rm run} = 2^{64}`$ the sum $`\varepsilon_{\rm call} + \varepsilon_0`$ is $`2\,\mathsf{PRF}`$ plus terms that add to under $`2^{-125}`$. On a generated key it takes the factor $`R`$. Under this factor $`\mathsf{B}_0`$ already holds $`Q_h2^{-192.6}`$, $`2Q_h^22^{-384}`$ and $`Q_{\rm run}2^{-131.2}`$, each over $`2^{60}`$ times the added terms of its form.<sup>[computed](../code/calc/terms/glaze_lasting_b.py)</sup> The term in $`\mathsf{PRF}`$, a search on keys of 32 bytes or more, at most doubles. So no margin changes.

The secret own key, the count and the sound bytes of a deal each stop an attack. If the own key and the bytes are both known, any observer can compute every draw of a run. In a set-up, a corrupt partner can then compute the roots of all of the party's trees, and the differences that the party sends then reveal its share immediately. At the sole honest signer, $`\mathsf{z} - \mathsf{y} = \mathsf{G}\,\mathsf{ph}`$ supplies 48 exact equations on the share per session, and [known latents](../security/randomness-joint-test.md#glaze) recover the remainder from releases. Corollary A2 (c) permits a key derived at $`N = T`$. The other $`T - 1`$ parties know such a key, and SP excludes it. Without the count, repeated bytes cause a start to occur twice. Since a deal is unhedged, known bytes mean a known key.

## 3. What a second run sends

Let $`j`$ make two runs on one sid, by a start that comes twice or by a clone. A signer refuses the sid of its last pool, which a restart or one pool in between clears. Let $`h_0 \in S`$ be good, and call its digests *the chain*. The lemma speaks of messages. A clone also holds the list of marks in its memory, so clones from before a column test bet on digits with no mark that lasts.

**Lemma 2.** Off collisions, forged tags and queries at keys of honest pairs, each message of $`j`$ up to the last opening has one value over all its runs, or differs from another run's by a shift that the coordinator knows, or lies under a pad with $`h_0`$ at an input that $`h_0`$ never reads, or is a tag on a digest off the chain, which no party on the chain accepts. A response of $`j`$ on a block has one value. The messages of Score, Prove, Fix, Weigh, Call toss and Open wait for no tag that $`h_0`$ makes after round 5.<sup>proof</sup>

*Proof.* Table 3 reads [Table 4 of SP](../specs/glaze-lasting.md#9-pool-and-signing) and the steps under it. $`\square`$

| Step | What its message reads | Beside $`h_0`$ | With no good signer |
|-|-|-|-|
| rounds 0, 1, 2, 4 | start, sid, store; tags on the digest | one value; tags off the chain pass no echo | the same |
| 3, 5 | the totals of tosses, after an echo with the tag of $`h_0`$ | one value, since commitments stand in the chain | other totals: $`\mathsf{z} - \mathsf{z}' = (\mathsf{G} - \mathsf{G}')\mathsf{ph}`$ gives 48 equations on the share, and two openings under one cover 22 more |
| 3, tossed: List | the early seed, on the digest after Roots and secrets that open after the echo | one value | other coefficients on one tree, so a second test at Open |
| 6 | $`\mathsf{ct}`$ and the digest after toss 2 | one value | another $`\mathsf{ct}`$: Proposition 4 |
| 7 to $`7 + R`$ | shares, returned slots, the digest | on one digest a shift; off the chain a new pad with $`h_0`$ | other sums under one mask |
| Commit, Reveal | toss seed, bytes | the old nonces, or new ones on the old directions | also another toss seed: other rotations, shifts and $`\lambda'`$ on the old directions and masks |
| Score | any challenges | a second score under one $`\tilde{E}_a`$, so the difference of two single scores | the same |
| Prove; Fix with Open | a view that the coordinator forms; at Open the recorded call secrets | a second proof: Proposition 6 | the same |
| the share $`l`$ of the link, at Prove or Fix | $`\tilde\mu_b`$ and the called attempt | a second value under one $`\tilde\mu_b`$: Proposition 6 | the same |
| the differences df, at Prove or Fix | $`V_1`$ | one value on one $`V_1`$, else a new pad with $`h_0`$ | two views on one spare slot |
| Call toss | the seed of the block and List | one secret and one half | the secret is known before the view, so cheaters search positions and lanes |
| Weigh; Open | free shares and sums | a second Check on one group: Proposition 5 | the same |
| Answer | the message of Check of $`h_0`$, tagged on cx | cx fixes the view, with the own seed and score, so nonce, challenge and label | Proposition 6 |

**Table 3.** A pool becomes ready at $`j`$ on the recorded replies. From there the requests hold the own seed, score, share and string at the own place, and all other fields are free or recorded. A good party sends one Check and one call secret for a block.

Hence, next to a good signer, no mask, cover or pad of the early test, of the products or of the response is applied to a second value. Check, the link and the proofs are sent with no echo, and so no such bound follows for them.

## 4. Attacks

Cheaters follow the code but where a proof says otherwise, so each column test passes and no mark is written. $`\mathsf{x}_j`$ is the share of $`j`$ in $`\mathsf{sk}`$, with 8,192 values.

**Proposition 3 (a set-up).** Let a start of $`j`$ in a set-up come twice, or let $`j`$ be cloned before round 11, and let all other honest parties be good. Then a corrupt $`h`$ learns $`\mathsf{x}_j`$ and the 31 digits of $`j`$ toward $`h`$, and all parties store under one name.<sup>proof; [measured](../code/experiments/attacks-glaze/tests/lasting_rows.rs) on the crate at 2 of 4</sup>

*Proof.* Run the set-up with the first run of $`j`$ until all have sent round 19. Give the second run the recorded replies, but for the messages on [the link](../specs/glaze-lasting.md#51-links-and-transfers) of $`j`$ and $`h`$, which enter no digest. On it $`h`$ draws new roots for the run in which it chooses and, as holder, new bits for the base transfers. All other messages of $`j`$ are the old ones, so all tags pass, and from the reply to round 19 on the second run serves the live ones. A tree grows from a drawn root by hashes on its names, so the trees of $`j`$ keep their leaves, and two punctures at different leaves show all leaves.

(a) As prover $`j`$ grows 31 trees, and the choices of $`h`$ come from its own roots. It draws them until the missing leaf moves in twelve columns. There it forms $`u(c, p)`$, so the differences give twelve values of each row, which has degree below 12. The first 683 rows hold $`\mathsf{x}_j`$. (b) As chooser $`j`$ grows 27 trees, which $`h`$ punctures at its bits or at choices from its own roots, drawn so that the missing leaf of tree 0 moves. All leaves of this tree give $`u_0`$, whose first 341 bits fix the digits. $`\square`$

**Proposition 4 (the only honest signer).** Let $`S`$ hold $`j`$ and $`T - 1`$ cheaters. Three runs of $`j`$ on one sid that reach round 6 show its phase at all $`n`$ coefficients. Phases of 32 samples give $`\mathsf{x}_j`$, but for $`2^{-123.9}`$. No message is approved.<sup>proof; [measured](../code/calc/variants/glaze_lasting_repeats.py) at 17 signers on the constants of SP</sup>

*Proof.* The cheaters keep their commitments, so $`\mathsf{G}`$ and the own $`\mathsf{z}`$ of $`j`$ return with their verdicts and are known after the first run. In a later run the coordinator adds an integer $`\mu`$ to the first sum of each sample (or takes it off, if the range asks), which moves $`\mathsf{ct}`$ by the vector $`\pmb\delta`$ with $`2^{57}\mu`$ there. A cheater hands over rows on $`\mathsf{y} - \mathsf{G}\pmb\delta \bmod Q`$, and the coordinator returns the old $`\mathsf{z}`$. K3 sees the old values, all claims are true on the new rows, and K4 holds as an identity.

All pads of $`j`$ are known, the term near returns, and $`\mathsf{ax}`$ is the sample less pad and phase. So the new $`\mathsf{pf}`$ less the first is $`2^{58}\mu\,\mathsf{ph}`$ plus a known value modulo $`Q`$, and the two messages give $`2^{58}\mu\,\mathsf{ph}\,P^{-1} \bmod Q`$ within $`Q/2^{\mathsf{bt}}`$, where $`\mathsf{bt} \ge 46`$. The table of the sampler ends at 155, so $`\lvert\mathsf{ph}\rvert \lt 2^{57.7}`$ for all draws. At $`\mu = 1`$ the value is $`(2^{58}\mathsf{ph} + kQ)/P`$ with $`kQ \equiv -2^{58}\mathsf{ph} \pmod P`$, and the error with the term $`2^{58}\mathsf{ph}/P`$ stays under half of $`Q/P`$. This gives $`k`$, and so $`\mathsf{ph} \bmod P`$. At $`\mu = P`$ the value is $`2^{58}\mathsf{ph}`$ with no wrap, which gives $`\mathsf{ph}`$ within $`2^{28}`$. Together they fix it. So $`\mathsf{ax} = \lambda_j\langle\mathsf{a}, \mathsf{x}_j\rangle`$ is known. At each of 256 roots, 32 uniform vectors are dependent with chance under $`1/(Q - 1)`$. $`\square`$

A pool of 5 blocks and 2 groups on row 142 has 15 samples with the tree and 13 without, so three such names serve. The run at $`\mu = 1`$ alone shows all shares of slots, and so all coins of this pool. On the crate one repeat gave the engine key, on a pool with 32 samples on coins that ran to its end.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_pool.rs) at 5 of 5</sup>

**Proposition 5 (Check beside good signers).** Let $`\lvert S\rvert \gt \ell`$, let $`j`$ run a ready pool $`k \ge 2`$ times, and let each run call all $`g \le B`$ groups, on an approved message and in the tossed form on blocks whose call secrets have left. Then the coordinator alone learns, for each call and lane, the 23 coefficients of the sum of weighted rows on $`\mathsf{x}_j`$, up to one unknown vector of $`2\ell g`$ residues, but for $`kg\,2^{-130}`$. These are $`g(23\ell k - 2\ell)`$ exact equations.<sup>proof; [measured](../code/calc/variants/glaze_lasting_repeats.py) on the true $`Q`$</sup>

*Proof.* The coordinator forms each view by Table 3, with other sums of differences in each run, so cx is new. Messages of Check travel in the clear. Toward a receiver $`h`$ the covers and the fresh values $`\mathsf{f}_h`$, which are $`Y + \zeta`$ and $`\zeta'`$, are those of Upload in all runs. Write $`O_{\rho,l}`$ for the polynomial on lasting rows in run $`\rho`$ and lane $`l`$ of a group, which is the same for all $`h`$, and $`F_{\rho,l}\mathsf{f}_h`$ for that on fresh rows. The view gives $`\omega`$, the sum of $`O_{\rho,l} + F_{\rho,l}\mathsf{f}_h`$ over the 12 points, and $`\mathsf{R}_e`$ of run $`\rho`$ less that of run 1, where the cover cancels.

Take two solutions, and let $`O`$ and $`\mathsf{f}_h`$ be their difference. The sums in runs 1 and 2 give $`(\beta_1 - \beta_2)\zeta'_h`$ as a value that reads $`O`$ alone, and $`\beta_1 - \beta_2`$ is a unit of the field but for $`Q^{-\ell}`$. So $`\mathsf{f}_h = \mathsf{f}`$ for all $`h`$, in each group. Put $`O' = O + F\mathsf{f}`$. It meets $`\sum_l\xi_{\rho,e,l}O'_{\rho,l} = \sum_l\xi_{1,e,l}O'_{1,l}`$ for each $`h`$ and $`e`$. The weights $`\xi`$ are values of a hash at inputs that name $`h`$ and cx, so they are uniform given the lanes. On $`\ell`$ receivers the matrix for $`\rho = 2`$ has $`2\ell`$ rows and columns and is regular but for $`1/(Q - 1)`$, and then so are the later ones. Hence $`O = -F\mathsf{f}`$. $`\square`$

| Row 142, with the tree | equations after one repeat | pools with one repeat each | runs on one pool |
|-|-|-|-|
| plain, 5 blocks and 2 groups; 18 and 18 | 440; 3,960 | 19; 3 | 36; 5 |
| tossed, 5 and 2; 18 and 18 | 264; 2,376 | 32; 4 | 60; 7 |

**Table 4.** Counts for 8,192 equations. On a model with primes of 13 and 14 bits in place of $`P`$ and $`Q`$, on this layout, the equations have full rank in all eight cases.<sup>[computed](../code/calc/variants/glaze_lasting_repeats.py)</sup> So these counts give the share on the model, and Proposition 5 gives the equations alone. Smaller sets leak too. With fewer than $`\ell`$ receivers of Check, one repeat leaves 44 equations for each receiver and called group, so 176 for a group at 5 of 5 under the plain proof.<sup>[measured](../code/calc/variants/glaze_lasting_repeats.py) at one and four receivers</sup>

**Proposition 6 (proofs, responses and links).** Let the runs reveal on one approved message. (a) Two proofs of $`j`$ on one block and two statements show $`\kappa`$ to their reader, but for $`2^{-39}`$. (b) Let $`j`$ be the only honest signer, let the bytes of Commit return, and let one attempt pass in two runs on picks $`c \ne c'`$. Then the two responses give the signing key. (c) Calls on two attempts of one block, in two runs on one toss seed, show both single scores of $`j`$ to the coordinator, but for $`2^{-42}`$, under the tossed proof at Fix.<sup>proof; (b) [measured](../code/calc/variants/lasting_copies_run.py) at 17 of 25; (c) [measured](../code/calc/variants/glaze_lasting_repeats.py)</sup>

*Proof.* (a) A row of width $`w`$ (25, tossed 26) is a polynomial of degree $`w + 4`$ that List or Roots has fixed, and a proof sends its values at five points, which hash the statement. Two sets of points meet with chance under $`2^{-39.2}`$. In [section 8 of SP](../specs/glaze-lasting.md#8-the-merged-block) each row with a bit of $`\kappa`$ holds bits only, but for the last one. Take another list of $`w`$ bits and the five random values that fit the first points. The difference is a nonzero polynomial with $`w - 1`$ further roots at most, so it vanishes at five new points with chance under $`(w/(P - 2^{21}))^5`$. A search over $`2^w`$ lists finds the one that fits. The last row holds bits of $`\kappa_{125}`$ to $`\kappa_{127}`$ at most. A change of these moves $`\hat\kappa_i`$ by $`\zeta_i^{125}`$ times a nonzero polynomial of degree 6 in $`\zeta_i`$, so it changes row 0, where the same count applies. All rows fail with under $`2^{-164}`$.

(b) All masks are known and the nonce returns, so the responses differ by $`c - c'`$ times the share modulo $`p'`$. This factor is a unit. As $`p' \equiv 5 \pmod 8`$, $`X^{256} + 1`$ has the two irreducible factors $`X^{128} \pm r`$ with $`r^2 = -1`$. If one divides $`d_0 + d_1X^{128}`$, then $`d_{0,i}^2 + d_{1,i}^2 \equiv 0`$ at each place, and for entries within 2 this sum is under $`p'`$, so zero. With $`T - 1`$ further shares this gives $`\mathbf{s}_1`$, and $`\mathbf{t}`$ gives $`\mathbf{s}_2`$. (c) The shares of the link differ by $`\lambda'_a\tilde{E}_a - \lambda'_{a'}\tilde{E}_{a'}`$. Two of these four equations have a determinant that vanishes with chance at most $`2/P`$. A score less $`\tilde{E}_a`$ is the single score. $`\square`$

**Proposition 7 (key generation, version 2).** Let $`m \le T - 1`$, as on all listed rows with $`N \gt T`$. Let a start of $`j`$ come twice, or let $`j`$ be cloned after round 3, beside $`T - 1`$ cheaters and good parties. Then all parties certify a key that the cheaters know.<sup>proof; [measured](../code/calc/variants/glaze_keygen_inputs.py) for a stock verifier, on a model with ideal hashes and links at 5 of 7, a size that no row of version 2 has</sup>

*Proof.* Run [the rounds](../specs/glaze-keygen.md#4-the-rounds) until all honest parties have sent round 3. Test (G6) reads the own commitment and the values agree, which cover no list. So the first run of $`j`$ opens on a side list. Its point and the true points of the cheaters fix the polynomial $`F`$ of all true points. Each holder set but $`H^\ast`$ holds a cheater, so $`F(0)`$ less known images is the image $`\mathbf{t}^\ast`$ of the one hidden piece. Let $`Z`$ have degree $`m`$, vanish on $`H^\ast`$ and take 1 at 0. The cheaters commit to $`F(x_c) - Z(x_c)\mathbf{t}^\ast`$. The second run of $`j`$ repeats its commitment on the recorded replies, and all honest runs take the new list. The points lie on $`F - Z\mathbf{t}^\ast`$, of degree $`T - 1`$ or less, so (G7) passes. The key is the sum of the pieces that cheaters hold, less the public $`\mathbf{u}_0`$ on a recentred class. $`\square`$

In version 3 an opening lies under masks with the good parties, so it shows no image. There a second run may take other seeds from a corrupt dealer, for the sets whose other holders are all corrupt. Its roots with honest parties stay, so it passes (G2) to (G4) on the recorded messages and shows one more verdict of (G5), on rests that hold hidden draws of the certified key.<sup>proof</sup>

If a word in a loaded share is changed, every test of its holder still passes, so Lemma 4 of LP does not hold for it. The crate stores the share as coefficients, as values at the roots and as rows. Altering a value at a root adds an element $`e`$ at this root to $`\mathsf{ax}`$, the size of which the cheaters read from the early test. The top bits of the sole honest signer's product share then provide 256 known multiples of a single residue, and a lattice step decodes them. In this way 33 samples determine the 32 values of $`\mathsf{sk}`$ at this root. Using 16 such faults on 15 roots, a second lattice step recovered all of it.<sup>[measured](../code/experiments/attacks-glaze/plays/lasting_fault.rs) on the crate at 5 of 5</sup>

## 5. Containment and guards

Let a party count as corrupt from the moment before it is first hit, for the life of the key. A hit in key generation, a fault in a store or in memory, a salt that repeats, a broken duty on disks and an unhedged draw of this party that shows count alike.

**Corollary 8.** (a) If corrupt and hit parties lie in a set of $`T - 1`$ that is fixed ahead, Theorem 1 bounds a win on a message that no party outside this set approved. (b) If they are chosen as the game runs, [Theorem 1 on adaptive corruption](glaze-lasting-adaptive.md#2-the-guess) holds with the bound of Theorem 1 (b) here, read at the counts of that file, at its factor $`\gamma`$. (c) If each party takes uniform, unseen bytes until it is hit, [Theorem 2 there](glaze-lasting-adaptive.md#4-the-guess-after-the-local-events) holds too.<sup>proof, given these theorems</sup>

*Proof.* (a) is [containment](../security/randomness.md#3-model). For (b) the guessed set holds all such parties, and the reduction runs them from the start. For (c) the reduction corrupts a party just before its hit. The history gives each earlier state, with store, marks, counts, own key and bytes, so it plays each clone and each restored disk, however old. $`\square`$

Accordingly, nothing is required of earlier sessions or of erasure, and nothing is regained afterwards. A single hit in a set-up exposes the share of $`\mathsf{sk}`$. By Table 4, enough hits in pools expose it too. Combined with $`T - 1`$ stores, the share stays usable while the store stands, and once the store is replaced it still opens the recorded sessions. A fresh set-up produces a new $`\mathsf{sk}`$. It leaves the pair keys, $`\kappa`$ and the share of the signing key as they were. With $`T - 1`$ parties corrupt, the bound allows no hit at all, even if every set contains good signers. Chosen bytes fall outside part (c), since its first events treat all parties but one as corrupt, and those parties can form a derived own key.

[Section 11 of SP](../specs/glaze-lasting.md#11-what-the-host-must-ensure) has three guards, all duties of the host: counts that are raised on disk before a start and outlast the disk, a single process for each store with nothing resumed, and a salt that no other write shares. In the same way, the count of key-generation runs must [follow its seed](../specs/glaze-keygen.md#5-what-the-caller-must-ensure) to a new disk. On a stuck or chosen source, the counts and the single process maintain the premise on starts. [The sample host](../code/glaze/lasting/support/host.rs) keeps both counts on one disk and raises the count of set-ups or of pools before a start of that kind. It writes a 32-byte salt made of two numbers and 16 fresh bytes. None of the guards detects a snapshot of memory, or a joint snapshot of disk and counts.

[The logged form](glaze-lasting-copies.md#4-the-logged-form) is not part of SP. It begins each request with a durable write. It withstands memory clones and arbitrary bytes after key generation, at $`Q_h2^{-255} + Q_h^22^{-510}`$ on top of the bounds of LP with [their cap on hash queries](hash-query-cap.md#6-limits). This holds provided no log of an honest party is rolled back.

## 6. Limits

- Reading a party's own key once opens every one of its runs on known bytes, recorded runs included.
- No salt may repeat. On any source without restores, numbers are enough. On a sound source with restores, fresh bytes are enough. A stuck source combined with a restore breaks both on the disk of Corollary 4 (c) of LM.
- Theorem 1 regards tags under the own key as staying on the disk. Where they may leak, KMAC under this key is modelled as an oracle, and step 3 (iii) handles it at the same cost.
- The unhedged draws of section 2 are assumed sound in Theorem 1. If the digests of $`n_{\rm d}`$ deals leave the dealer, 32-byte seeds add $`(n_{\rm d} - 1)Q_h2^{-256}`$ to $`\varepsilon_{\rm run}`$, [as for Glaze](glaze.md#the-deal-the-reservation-and-the-coordinator). The term is added only once, because event (ii) stops Game 2.
- Quantum queries, [second committees](glaze-lasting-second.md) and eight-step key generation lie beyond the scope of Theorem 1. [A further file](glaze-lasting-samples-state.md#6-chosen-bytes) deals with commitments by one sample.
- The counts in section 4 refer to linear algebra. They are upper bounds on what an attack needs and do not exploit the short coefficients of the key.

[Glaze](glaze.md) gives credit for Glaze and for the pool on its engine, which underlie this file, and [the page on randomness](../security/randomness.md) for the hedge. Proposition 6 (b) is the attack on a nonce that returns under a second challenge, which [MuSig-DN](../references.md#musig-dn) describes for multi-signatures after Maxwell et al. That $`c - c'`$ is a unit is Lemma 2.2 of [Lyubashevsky and Neven](../references.md#ln17), who credit Lyubashevsky and Xagawa.
