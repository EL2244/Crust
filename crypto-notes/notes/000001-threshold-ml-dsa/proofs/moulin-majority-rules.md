# Majority Moulin: late parties and old shares

This file proves properties of two sets of rules, from [sections 10](../specs/moulin-majority.md#10-choosing-the-next-set) and [11](../specs/moulin-majority.md#11-resharing) of the specification, that surround the runs of majority Moulin. Section 10 has the coordinator choose the next signer set after a failure, and we bound what these rules cost when honest parties are late. Under section 11, a party erases an old share after a move. We prove that, with corruption inside its bound and with disks whose records, marks and key files never fail, they erase a share only when a later sharing is present on all honest disks of its committee, and leave no secret behind at a party whose corruption has ceased to count against its committee. [Finding the cheater](../ideas/test-hidden/moulin-majority-identify.md) and [old shares](../ideas/across/old-shares.md) explain the background.

Both results are about bookkeeping. Each is proved in a small Lean model whose tags, hashes and signatures never fail, so the theorems carry no error term and hold at every size. Everything the runs must deliver is assumed as a premise. The [static](moulin-majority.md#7-identification) and [adaptive](adaptive-moulin-majority.md#5-identification) proofs bound false findings, and the adaptive one goes further and bounds [false echoes and key files](adaptive-moulin-majority.md#7-key-files-are-whole), for corruptions that never stop counting. [The file on findings](moulin-majority-findings.md#2-the-theorems) shows that findings are true in the presence of early retirement, a spare batch and the sealed layer, and that if its rules D1 to D3 are followed the failures of current batches make up a history in the sense used below.<sup>[proof](moulin-majority-findings.md#3-proof-of-theorem-1)</sup> No Lean theorem ties the two models here to the security game or to the code.

## 1. Late parties: the claims

At 17 of 25 there are eight spare parties. [The bound of 49 failed sets](moulin-majority.md#3-the-claims) draws on these eight for each party that is ever late, so with eight cheaters one missed deadline by an honest party exhausts it. Theorem 2 bounds what each such slip costs; at this size, that is 18 additional failed sets.

Take the notation of section 10 of the specification, with $`2f + 1 \le T \le N`$, $`e = N - T`$ and $`j_0 = \lfloor \min(f, e)/2 \rfloor`$. Helped Moulin reads $`\max(T, 2f + 1)`$ for $`T`$, and its holders $`S'`$ for the signers. Let $`C`$ be the set of parties that are ever corrupt.

Recall the two rules. Choose leaves out at most $`e`$ parties: the identified cheaters $`\mathsf{Id}`$, the suspects, the newest entries of the queue $`\mathsf{Late}`$, both ends of as many disjoint dispute pairs as fit, and a least vertex cover of the other pairs. Note records findings. If a list of shares does not fit and the decoder cannot name the liar, Note marks suspects. If nothing decodes, or suspects and other findings pass $`j_0`$, the suspects are dropped, and the flag $`\mathsf{wide}`$ calls all allowed parties in place of $`T`$, until $`f/2`$ cheaters are known. If a list of a wide set names nobody, the oldest entry leaves the queue.

A *history* is a sequence of calls of Choose from the empty state. After each call the batch is spent or retired, or the set fails and Note runs. A set on which no batch opens, since a party is out of reach, fails with that party silent. All ties in Choose are free: the least cover, the pairs of its step 4, and the set $`S`$ of the batch, which lies between the signers and the allowed parties. The findings of each failure are *sound*:

- each silent party lies in $`S`$;
- each dispute pair has two ends in $`S`$, and one of them lies in $`C`$;
- each cheater lies in $`S`$ and in $`C`$;
- an inconsistent list of shares comes alone, fits no polynomial of degree $`f`$ over the signers, and fits one at the signers outside $`C`$.

An *honest silence* is one party outside $`C`$ that one failure notes as silent. A party that is silent in three failures makes three, and so do three parties in one failure.

**Theorem 1** (a set is always found).<sup>[Lean](../machine/models/findings/lean/Main.lean "Moulin.Ident.never_bottom")</sup> Let $`\lvert C \rvert \le \min(f, e)`$. Whichever parties are late, and however often, Choose never returns $`\bot`$, and it has an output with at least $`T`$ signers.

**Theorem 2** (the price of a silence).<sup>Lean: [first](../machine/models/findings/lean/Exact.lean "Moulin.Ident.outage_exact"), [second](../machine/models/findings/lean/Outage.lean "Moulin.Ident.outage_bound") form</sup> Let $`\lvert C \rvert \le \min(f, e)`$. In a history with $`h`$ honest silences, the number of sets that fail with a finding is at most

```math
\binom{e + 2}{2} + j_0 + (2\lvert C \rvert + 2)\,h .
```

The first term may be replaced by $`\lvert C \rvert (f + 2) + 1`$, which is smaller for few cheaters or many spare parties.

With eight cheaters at 17 of 25 the bound is $`49 + 18h`$, and it is met. Let ties be broken in a fixed way, and let the cheaters sit at chosen indices. Once five lists have set $`\mathsf{wide}`$, they go silent one by one until an honest party slips, and then empty the queue by nine lists that name nobody. That makes 18 failed sets for each slip, in plays with up to ten, and 44 dispute pairs follow at the end.<sup>[computed](../code/calc/moulin/failed-sets.py)</sup>

While at most $`e`$ parties are corrupt or ever late, the count of section 10 holds whatever $`h`$ is. On those terms the form for changing committees, which [settles keys before sets](../ideas/test-hidden/moulin-majority-identify.md#choosing-the-next-set), loses at most 9 sets, or 17 if others start in its queue, for one more round and outside the sealed layer. These are $`j + 1`$ and $`2j + 1`$ for $`j \le e`$ parties that are corrupt or ever late, at most $`f`$ of them corrupt, at one coordinator, under [the rule of that form](../specs/moulin-majority-ahead.md#3-disputes-and-identification). There no pair outlives its batch, so a failure identifies a party, queues a silent one, is open (its list of shares names nobody), or leaves no cover that fits. If the queue starts empty it holds only these $`j`$ parties. All identified and queued parties are then left out and a cover fits, so each failure of the first two kinds takes a new one of the $`j`$. The first open failure sets $`\mathsf{wide}`$, and none follows, as in Lemma 1 with these $`j`$ parties for $`B`$, or since $`f/2`$ cheaters are known. If others start in the queue, the newest entries are still left out. The queue is emptied at most once, by a failure that needs one of the $`j`$ among the invited, so at most $`j - 1`$ failures of the first two kinds come before it and at most $`j`$ after it. With this failure and the one that sets $`\mathsf{wide}`$ they make $`2j + 1`$.<sup>proof; [computed](../code/calc/moulin/majority-sets.py) for $`j + 1`$ in four small cases, all $`j`$ corrupt</sup>

Parties absent for good are handled through $`C`$. A finding that is sound for $`C`$ is sound for each superset of $`C`$, as in [the adaptive proof](adaptive-moulin-majority.md#5-identification). These parties may thus join $`C`$ so long as the enlarged set keeps within its bound, and in $`h`$ only the other parties' slips count. In the case $`e \le f`$, no rule can cope with more permanent absences, because once more than $`e`$ parties never answer, fewer than $`T`$ are left. In the case $`e \gt f`$, every silence from an absent party that finds no room in $`C`$ counts toward $`h`$.

Cheaters can also make honest silences. Where the caps on live runs break [condition (C) on hosts](moulin-majority-hosts.md#6-limits), two of them at 5 of 7 drop their channels, the network hands old tasks on late, and a batch ends at three parties that missed no deadline ([section 5 on findings](moulin-majority-findings.md#5-what-the-rules-are-for)). A party that was read inside a key run [can be framed](moulin-majority-findings.md#6-a-party-that-is-only-read), so it belongs to $`C`$.

Refusals count the same as silences. If more than $`e - \lvert C \rvert`$ honest parties refuse a request again and again, cheaters can make $`h`$ grow without limit. A key file that one cheater has blocked (rule 2 of section 11) is a case in point.

The count of section 10 is itself nearly exact. Its main term $`\Phi`$ depends on $`e`$ and on the number $`j`$ of parties that are corrupt or ever late. It bounds the failures that add a cheater, a pair or a late party, and is 44 at 17 of 25 with $`j = 8`$.

**Theorem 3.**<sup>[Lean](../machine/models/findings/lean/Refined.lean "Moulin.Ident.failed_sets_sharp")</sup> Let $`\lvert C \rvert \le f`$, and let $`j \le e`$ parties be corrupt or ever late. Then at most $`\Phi + \lfloor j_0/(T - 2f) \rfloor + 1`$ sets fail with a finding.

This serves for $`j \gt j_0`$, where section 10 has $`\Phi + j_0 + 1`$. In majority Moulin $`T - 2f`$ is 1 for odd $`T`$, and the two agree. For even $`T`$ it is 2, which gives 956 for 967 at 86 of 128 with $`j = 42`$.<sup>Lean: [956](../machine/models/findings/lean/Silences.lean "Moulin.Ident.values"), [967](../machine/models/findings/lean/Model.lean "Moulin.Ident.bound_values")</sup> With $`f`$ cheaters at chosen indices and fixed ties, plays reach this count at six sizes, among them 49 at 17 of 25, 611 at 67 of 100 and 956 at 86 of 128. At 4 of 5 and 4 of 6 a search over single moves stops one short.<sup>[computed](../code/calc/moulin/failed-sets.py)</sup>

## 2. Late parties: the proofs

Call a failure *open* if its list names nobody: Algorithm 11 returns an open coordinate and $`\mathsf{Id}`$ does not grow. Step 1 of Choose takes the set $`O`$ of all identified, late and suspected parties, and picks disjoint pairs $`\mathsf{Apart}(\mathsf{Disp}[O])`$ outside it, which meet all other pairs outside it. Write $`\psi`$ for the number of these parties and pairs. Choose hands the decoder disjoint pairs $`\mathsf{Match}`$ to set aside, and $`Y`$ is the set whose shares it decodes. These facts hold in each history.

- The set $`\mathsf{Id}`$ lies in $`C`$, and each pair of $`\mathsf{Disp}`$ meets $`C`$.
- While $`\mathsf{wide}`$ is set there is no suspect.
- After step 1 of Choose there is no suspect, or $`\psi \le j_0`$.
- No failure is open once $`2\lvert \mathsf{Id} \rvert \ge f`$, since [the shares then decode](../ideas/test-hidden/moulin-majority-identify.md#choosing-the-next-set).

**Lemma 1** (a wide set decodes). Let $`\mathsf{wide}`$ be set, and let the set $`O`$ after step 2 of Choose lie in a set $`B \supseteq C`$ of at most $`e`$ parties. Then no failure of the chosen set is open.

*Proof.* Put $`a = \lvert \mathsf{Id} \rvert`$ and $`x = \lvert \mathsf{Match} \rvert`$. When step 3 of Algorithm 11 is first reached, $`Y`$ holds all parties that lie neither in $`O`$ nor in a pair of $`\mathsf{Match}`$. Each pair has at most one honest end, so $`Y`$ holds at least $`N - e - x \ge 2f + 1 - x`$ honest parties and at most $`f - a - x`$ corrupt ones. So the errors number at most $`(\lvert Y \rvert - f - 1)/2`$, Decode returns the true polynomial, it meets the $`2f + 1 - a - x`$ shares that step 3 asks, and $`\mathsf{Id}`$ grows. $`\square`$

*Proof of Theorem 1.* With no suspect, $`C`$ holds $`\mathsf{Id}`$, covers all pairs and has at most $`e`$ parties. Otherwise the $`O`$ of step 1, with the ends of $`\mathsf{Apart}(\mathsf{Disp}[O])`$, does the same with at most $`2j_0 \le e`$ parties. Step 2 adds a late party only while a cover fits, so the empty prefix serves in step 3. The flag $`\mathsf{stuck}`$ needs an open failure of a wide set with an empty queue, which Lemma 1 with $`B = C`$ rules out. $`\square`$

*Proof of Theorem 2.* Call the longest run of corrupt parties at the end of $`\mathsf{Late}`$ its *tail*. By the two covers above, Choose leaves out the whole tail. For the second form, sum three counts.

- $`\phi_1`$ adds, over the corrupt parties outside $`\mathsf{Id}`$, $`f + 1`$ less the number of their pairs.
- $`\phi_2`$ is $`j_0 + 1 - \lvert \mathsf{Susp} \rvert`$, or 0 if this is negative, and it is 0 from the first time that $`\mathsf{wide}`$ is set or $`2\lvert \mathsf{Id} \rvert \ge f`$.
- $`\phi_3`$ counts the entries of the queue before the tail, and the corrupt parties outside the tail.

The sum starts at $`\lvert C \rvert (f + 1) + j_0 + 1 + \lvert C \rvert`$ or less, and neither Choose nor a failure with no finding raises it. A failure with a finding and no honest silence lowers it. A new pair or cheater lowers $`\phi_1`$, and a silent cheater joins the tail. An open failure of a set that is not wide adds a suspect or sets $`\mathsf{wide}`$, which lowers $`\phi_2`$. At an open failure of a wide set the queue holds an honest party, by Lemma 1, so the entry that step 3 of Note removes stands before the tail.

A failure with $`k \ge 1`$ honest silences can break the tail. It raises only $`\phi_3`$, by at most $`k + 2\lvert C \rvert \le (2\lvert C \rvert + 2)k - 1`$.

For the first form, sort the failures with no honest silence. Take those that add a pair or a cheater, and those in which only cheaters are silent after the last honest silence, who then stay in the tail. Read a single party as a pair with equal ends. Each set that Choose leaves out misses the new pair and meets all earlier ones, and $`C`$, with at most $`e`$ parties, serves as one more set that meets them all. So the skew set-pair bound of [Frankl and Kalai](../references.md#skew-bollobas) allows $`\binom{e + 2}{2} - 1`$ of them. Open failures of sets that are not wide number at most $`j_0 + 1`$, by $`\phi_2`$. A failure with $`k`$ honest silences pays for the rest: itself, at most $`\lvert C \rvert`$ silences of cheaters since the one before, and at most $`k + \lvert C \rvert`$ new entries before the tail, each removed once. $`\square`$

*Proof of Theorem 3.* Failures that add a pair, a cheater or a late party number at most $`\Phi`$.<sup>[Lean](../machine/models/findings/lean/Bound.lean "Moulin.Ident.G.step, G.le_Phi")</sup> Since $`j \le e`$, Choose leaves out $`\mathsf{Id}`$, all of $`\mathsf{Late}`$ and both ends of the first $`e - j`$ pairs of $`\mathsf{Apart}(\mathsf{Disp}[\mathsf{Id} \cup \mathsf{Late}])`$. Until these pairs exist, each such failure adds a party or a disjoint pair, of which there are at most $`j`$. From then on at most $`2j - e`$ places are free, and the skew bound gives the quadratic term. Suspects that are kept meet none of these disjoint pairs, so they do not disturb the count.

All other failures are open. Adding suspects does not lower $`\psi`$. So if the suspects of an open failure are kept, $`\psi`$ was at most $`j_0`$ before it, both ends of each pair of $`\mathsf{Match}`$ were left out, and $`Y`$ was the set of $`T`$ signers. The decoded polynomial failed step 3, so it meets at most $`2f`$ shares and adds at least $`T - 2f`$ suspects. At most $`j_0`$ suspects stand before an open failure. None follows once $`\mathsf{wide}`$ has been set, by Lemma 1 for the $`j`$ parties, or since $`2\lvert \mathsf{Id} \rvert \ge f`$. $`\square`$

## 3. Old shares: the model

Recall the rules. By rule 1 each committee has a *description* with an order number and fresh keys, and a move goes to a higher number. By rule 2 a new party stores its share, echoes, and writes a *mark* once all others have echoed, and parties with marks sign a *key file* on the new sharing. By rule 3 a party that gets a valid file *retires* its committees of this key with a lower order, which it finds by a small *record* of signing key and order on its disk. Operators *give up* the target of a move that has stalled, and parties with no share of it then erase their keys for it.

A party erases in several writes, and a machine can crash between any two of them. [The shared rule](adaptive-mobile.md#4-the-rule) treats erasure as one step, and [Gyre's theorem](gyre-erasure.md) assumes that no crash or race removes a share. [The proof on erasure](moulin-majority-erasure.md) treats the rules on paper, on hosts where each stored part can fail, and joins them to the mobile game. Here the steps of rules 2 and 3 are the steps of a model in Lean, the adversary orders them, and rule 1 is a premise.

A *place* is one machine in one committee. Its disk holds *keys* (the ML-KEM key and the secret that hedges its draws), a share, a mark, a record, and the *remains* of a write of a share that was cut. Its memory holds approvals to make, take or give a key, the runs that these admit, a batch of nonces with its copy of the share, and how far it has come in retiring or giving up. A machine also stores key files. At the start each place has its keys and nothing else. A key generation or resharing names its target committee, its key and its source, and its *sharing* is what it stores.

| Steps | What they test and do |
|-|-|
| approve, admit | the tests of Admit on share, keys, order numbers and held key files; an approval to take needs a valid file on the source and no record of another key, and writes the record; an approval to give names the share on the own disk |
| echo, deal, store, echo *stored*, mark, report | in this order; a write needs the keys, no share, no higher file and, in a key generation, no record of another key |
| admit a batch, sign a key file, take a file | a file may reach any machine at any time, or never |
| retire, in four steps | end all on the description; erase the keys; erase share, mark and remains, also where no share stands; erase the record (next to a readable share of another key, only the approvals and runs for this key end) |
| give up, in three steps | end runs and approvals toward the target; if no share stands, end them again and erase keys and remains; erase the record |
| faults | a crash clears the memory of a machine; a crash cuts the write of a share; a share is damaged, or reads well again; keys are lost |
| corrupt a place | at any time, and the place then stops |

Two words tell what a corruption gives and what it costs. A corrupted place *yields* if it holds keys, a share, remains, a live run or a batch at that moment. From then on the adversary speaks for it in echoes and phases. It *counts* against the bound $`f`$ of its committee, with two exceptions. The first is a place that has done the step of retiring that erases the share, as in [mobile corruption](../specs/definitions.md#corruption). The second is a place in a target of resharings at whose honest places no keys, record or share are left.

A committee is *fit* if at most $`f`$ of its places ever count. Fix one key. Other keys, the adversary's own among them, and unfit committees may occur wherever the premises allow.

| Premise | Where it comes from |
|-|-|
| P1. Each committee has $`f \lt T \le N`$, and each place keys of its own. A description is the target of key generation, or of resharings of one key, and a resharing keeps the key of its source. | rule 1 and Admit; the sizes cover majority and helped Moulin |
| P2. Each key generation that ends at this key has a fit target, and an honest party approves to give only toward a fit one. | the bound on corruption, which covers a committee from the first honest approval toward it, earlier corruptions included |
| P3. An echo passes only if each other party has sent it or has yielded. | tags |
| P4. A valid key file on a sharing of the key exists only from a moment at which its run has been dealt, on a line of such runs from key generation, and $`T`$ places of its committee have yielded, or are honest and hold a batch and the mark on this sharing. The adversary may show it later. | unforgeability (all honest signers of one set have begun the phase) and rule 2; [the proof that key files are whole](adaptive-moulin-majority.md#7-key-files-are-whole) reads one such signer, and so does ours |
| P5. Each step is atomic and durable, and an ended run leaves nothing in memory. Records, marks and held files never fail, and a party tells remains from a damaged share. No process is cloned and no disk restored. | rule 3, sections 1, 9 and 12, and the row *start* of [Table B](moulin-majority.md#11-inputs-of-the-steps-around-the-code); of rules S0 to S2, on records, bindings, key files and keys that fail or are unbound, only S0 acts here, where it lets a cut write count as a stored share (see *Cut writes* below) |

**Cut writes.** By section 9 a party erases the secrets of a run that it drops, and by section 12 an erasure clears all space that a secret ever occupied, cut writes included. After a crash no step does this for a share that was never stored, so rule S0 lets a share stand from an entry that is durable before its first secret byte. Such a cut is a store, a damage and a crash of the model, and the theorems cover it. The entry of S0 and its space are outside the model, and [a search](erasure-hosts.md#7-cut-writes-by-search) plays them. The model also admits a cut that leaves remains and no share, and then clears them: in the third step of retiring, also where no share stands, and together with the keys at a give-up. Section 5 gives a schedule for a give-up that leaves them.

## 4. Old shares: the claims

A sharing is *kept* if each place of its committee counts, or is honest and has this share on its disk, damaged or not. It *stands* if it is kept, its committee is fit, and each place that has not yielded has stored it and sent its echo.

**Theorem 4** (no secret outlives the count).<sup>[Lean](../machine/models/erasure/lean/LcMain.lean "Lc.captured_counted, captured_le_f")</sup> Each place that yields counts. So at most $`f`$ places of a fit committee ever yield.

**Theorem 5** (erasure waits for a later sharing). At every time:

- (a) If a sharing of the key has a key file, or one party has marked or reported it while honest, then a sharing of this key stands at that order or above, and it is this sharing or one with a key file.<sup>[Lean](../machine/models/erasure/lean/LcMain.lean "Lc.whole_stands")</sup>
- (b) A share of the key leaves an honest disk only in the third step of retiring, and after this step a sharing of the key with a key file and a higher order stands.<sup>[Lean](../machine/models/erasure/lean/LcMain.lean "Lc.erase_needs_newer")</sup> The keys next to a share go only by a fault, or on a key file of this key with a higher order.<sup>[Lean](../machine/models/erasure/lean/Controls.lean "Lc.keys_stay")</sup>
- (c) A sharing whose key file has the greatest order stands. If $`d`$ places have it damaged, at least $`N - f - d`$ honest places hold it undamaged,<sup>[Lean](../machine/models/erasure/lean/Controls.lean "Lc.highest_file")</sup> and at least $`T`$ if at most $`N - T`$ places count or have it damaged.<sup>[Lean](../machine/models/erasure/lean/LcMain.lean "Lc.whole_has_holders")</sup>

At 17 of 25 part (c) leaves 17 honest holders with eight places counted and no damage, precisely the number needed to sign. Without such a count a sharing that stands may be unable to sign or move. Batches of helped Moulin need $`\max(T, 2f + 1)`$ in place of $`T`$.

*Proof.* One invariant of 48 clauses holds after each step. Four links carry the claims.

1. *A file shows marks.* At most $`f \lt T`$ places of a fit committee have yielded. So by P4 an honest signer holds the mark, and by P3 all places that have not yielded had stored and echoed. By P2 and the same count in the source, each committee on the line is fit.
2. *A record points home.* Each share, batch, run from a share, and run or approval to take has a record of its key next to it, and by P1 and the test on records a place stores shares of one key only. So retiring follows a file of the place's own key, also if the share is damaged.
3. *Erasure climbs.* A share that was stored is still there, or a file of higher order exists. Files are finitely many, so the climb ends at a sharing that is kept.
4. *Nothing comes back.* Once retiring has begun, the held file bars batches and resharings. Once the keys are gone, no key run starts and no share is written. A crash only sends a place back to the first step, which finds it by its record. $`\square`$

The theorems extend to disks that lose a share. Suppose that a share can also vanish from a disk, beyond anyone's reach, while keys, mark, record and memory remain. Both theorems still hold if such a place is excused in *kept* and counted in $`d`$, with part (b) allowing the loss.<sup>Lean: [the readings](../machine/models/erasure/lean/LcModel.lean "Lc.Opts.Primary"), [a move](../machine/models/erasure/lean/Controls.lean "Lc.Ex.move_with_loss")</sup> Section 12 counts such a place as corrupted, and the model covers it with three further clauses. Both endings of a give-up end everything live on the target, since a batch can outlive its share. The second step of retiring ends everything on the description again, also if the keys are already gone. A key generation writes no share next to a record of another key, which Table B tests at the approval and rule S3 at the write (on disks that keep their shares this test never fires<sup>[Lean](../machine/models/erasure/lean/Controls.lean "Lc.record_test_idle")</sup>). A loss that also removes the record is outside the model.

## 5. What the clauses are for

Three parties move a key to four, with $`T = 3`$ and $`f = 1`$ on both sides. Under the rules a full move runs, with a cheater among the four and a crash inside the retiring, and ends with all old places erased.<sup>[Lean](../machine/models/erasure/lean/Witness/Handover.lean "Lc.Ex.full_move")</sup> A full move also runs at 17 of 25, with eight cheaters in each committee.<sup>[Lean](../machine/models/erasure/lean/Witness/Handover25.lean "Lc.Ex25.full_move")</sup> Each row below drops one clause and gives a schedule.<sup>[Lean](../machine/models/erasure/lean/Controls.lean "Lc.Ex.no_mark to write_beside_record")</sup> *Lost* means that a key has a key file, and none of its sharings is kept or has three honest holders. *Over the count* means that two places of one committee have yielded, though at most one counts. Rows with † are for disks that lose a share.

| Clause dropped | Schedule | Result |
|-|-|-|
| the mark | two new parties store, the cheater helps them sign the file, the fourth crashes before it stores, and the old parties retire | lost |
| no timer | a timer takes a stored share, its run is still alive and sends the echo, two others sign the file with the cheater, and the old parties retire | lost |
| keys before share, if the count ends with the share | two old parties erase the share, crash and are read, with their keys still on disk | over the count |
| each erasure durable before the next | share and record go, a crash brings the keys back, and no record is left to find them | over the count |
| a place counts until its share is erased | two old parties take the file and are read before they retire | over the count |
| a give-up clears remains | the power fails during two writes, all four give up, and both disks are read later | over the count |
| a give-up ends batches † | with one cheater among the four, a new party stores, admits a batch, loses its share, gives up with the others and is read | over the count |
| retiring ends all twice † | with one cheater among the three, an old party loses its share, begins to retire, admits a new key generation on the old description and is read after the third step | over the count |
| a write tests the record † | two key generations are open, the first key moves on and its shares are lost, the second stores and signs its file, and its shares, once damaged, go on a file of the first key | lost |

The rows with † use room that the model leaves. The first reads the give-up by its test for a share, though the party has stored. The second takes an approval to make a key next to a record, which Table B refuses. The third makes two keys on one description, against Table A and rule S3, and plays on rule 3 only if a second record can lie beside the first.

## 6. How the models differ from the text

Both models rest on our reading of the specification, and need only Lean's core library. [The first](../machine/models/findings/lean/Model.lean) writes Algorithms 11 to 13 as relations, over any code in which two words that agree in more than $`f`$ positions are equal. It is a second model next to [that of the main proof](moulin-majority.md#9-what-lean-covers), and no theorem relates the two. It has one coordinator with no restart, one batch at a time, and a search for the least vertex cover that never stops early. Misses, false values in three or four rounds among them, and failures with no finding are not counted, and no theorem says that a batch signs. A history at 3 of 4 meets the count of section 10,<sup>[Lean](../machine/models/findings/lean/Examples.lean "Moulin.Ident.ThreeOfFour.tight")</sup> and for each history there is one with one more finding and one more honest silence.<sup>[Lean](../machine/models/findings/lean/Silences.lean "Moulin.Ident.RunH.silence")</sup>

[The second](../machine/models/erasure/lean/LcModel.lean) has switches for readings of the text; the theorems fix those of sections 3 and 4. They hold whether or not a party tests again for a share of another key before each erasure, whether or not a file ends the runs of lower order as it arrives, and also if a corruption counts for all time. Six limits matter.

- *Values are absent.* That stored shares are true is the first claim in the proof that key files are whole.
- *Keys belong to one description from the start,* so the model cannot show what the binding in rule 1 prevents. Of order numbers it uses only that a move goes up.
- *The tests are not those of Tables A and B.* Operators are free within P1 and P2, and the tables have tests that the model lacks. It is stricter in three points. Only a target of resharings is given up, a key generation counts as a run for its key only from the write on, and an unfit committee never ends its key generation at this public key (P2).
- *Remains go in one step with the share or the keys,* as in section 3. The model knows what space they take, and has no entry and no erasure that fails. It also erases the mark with the share.
- *A corrupted place never recovers.* So a place that is only read is lost as a holder, while its machine's other places go on. Reads that leave a place running are the case of [the mobile game](adaptive-mobile.md#2-the-model).
- *Nothing says that old shares go.* A party that never erases meets Theorem 5, the four limits at the end of rule 3 stay, and a holder that has lost its keys signs but cannot deal.

The connection of the rules to the mobile game is proved [on paper](moulin-majority-erasure.md#2-the-theorem), and so are the cases of failing records, bindings and key files, reads after which a place goes on, and [keys that sign and never move](moulin-majority-erasure.md#5-moving-the-key-again).

The rules for choosing sets extend dispute control ([Beerliová-Trubíniová and Hirt, 2006](https://doi.org/10.1007/11681878_16)) and player elimination ([Hirt, Maurer and Przydatek, 2000](https://doi.org/10.1007/3-540-44448-3_12)). Erasing on the word of the new holders comes from [Levrat, Rambaud and Urban, 2022](https://eprint.iacr.org/2022/619), and the idea dates back to [Zhou, Schneider and van Renesse, 2005](https://www.cs.cornell.edu/fbs/publications/apssTISS.pdf). In [Kondi, Magri, Orlandi and Shlomovits, 2021](https://eprint.iacr.org/2019/1328), the group's own signature triggers erasure.
