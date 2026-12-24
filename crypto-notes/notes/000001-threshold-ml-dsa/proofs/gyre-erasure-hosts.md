# Gyre: erasure on real hosts

This file widens [the theorem on Gyre's two rules of erasure](gyre-erasure.md) to cover hosts that crash and fail to load what they stored. It works in the setting of [the frame on hosts](erasure-hosts.md) and presupposes both. On such hosts it settles what a Majority Gyre move erases and points to where B.6 leaves shares behind. It closes with two rules that make the missing erasure possible and a third that saves the proof the next move needs.

After Majority Gyre moves its key to a new committee, the old shares must be erased, or a reader who later reaches $`f + 1`$ old hosts obtains the key. [The theorem on Gyre's two rules of erasure](gyre-erasure.md) shows that Rules A and B, which erase them, never lose the key under its premises P1 to P5, but not that the old shares go. The hosts of this file may crash and fail to load what they stored, and they abide by [B.1 and B.6](../specs/gyre.md#b1-setting); Table 1 names the rules of B.1 on parts that fail. Corruption is mobile in the sense of [Corollary 1 on mobile corruption](adaptive-mobile.md#5-secrecy).

On the positive side, two results hold. Under P1 to P4 no erasure loses the key. If a followed place has erased a share, the tree always has a node at which the sound places hold true shares, and those places fix the key if there are $`f' + 1`$ of them (Theorem 2). What an ended erasure takes at a followed place does not come back (Theorem 4).

On the negative side there are two gaps. Acting without help, the coordinator can leave a second sharing that no rule of B.1 or B.6 ever erases (Proposition 5). In league with the network, it can leave a name that signs and never moves (Proposition 7).

Two rules beyond B.6, rising labels and erasure along a chain of proofs, make the missing erasure possible (Theorem 6). Neither rule supplies the chain: callers must keep the proofs back to the fork and forward them to the hosts of each target that was ever approved.

A third rule, (K), preserves the proof that the next move needs. Under it, each new place keeps the proof of its move and signs that it has it, and a share is erased only when a full proof is at hand, meaning one with more than $`g'`$ such signatures (Section 5 defines $`g'`$). If a share has gone, at most $`g'`$ places of Theorem 2's node are not sound, and $`N' - g'`$ sound places answer, the next move finds a full proof without any coordinator or old host taking part (Theorem 8). Even with (K), old shares can stay forever if the full proof lies only at givers of the next move.

For each test in the theorem's table, and for five clauses of Lemma 1, Section 6 has a schedule that breaks Theorem 2 when that test is dropped. In some rows a second guard is dropped with it. An exhaustive search on small committees turns up every one of these schedules.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party. Its *caller*, which names labels and approves tasks, is a role of its own.

## 1. Model

Hosts, acts, faults, loads, *followed* and *unexposed* are those of [the frame on hosts](erasure-hosts.md#1-model), and (E2) to (E4) are read as in [Corollary 1 on mobile corruption](adaptive-mobile.md#5-secrecy). A *place* is one party under one label: a master seed with all that is stored or run under it. A key is corrupt if it has no place or its place is exposed. A fault of the third kind on a part under no master seed, such as a note or a learned key, exposes each place of the party that lives while this part stands, as B.1 counts a writer. An unexposed place that is not followed is silent, or keeps the steps of runs and the rows *start a process* and *store*. P3 and P4 are read as P3′ and P4′a, which [a further file](gyre-erasure-bounds.md) states and bounds. Hosts keep B.1 and B.6 with [Table A on links](gyre-links.md#7-what-parties-take-in) and [Table 5a](second-committees.md#6-majority-gyre), whose rows are named in italics. By B.1 a store and the one act of *each erasure* are whole or absent at a crash or a failure, and the clearing after this act is not.

| | Rule |
|-|-|
| R1 | A part that fails, but for a stored proof, counts as there in each act, and serves none. |
| R2 | Labels, notes, seeds, entries and words are kept for each party. The note of a place is that of *name a label*. It is written once, and the purpose and an approval to take or to make a key read it. |
| R3 | The key of tags is drawn once, and is durable before its first tag. The counter and the secret of a hedge are written whole or not at all. |
| R4 | A start applies each stored proof to all entries and seeds. |

**Table 1.** [The rules of B.1 on parts that fail](../specs/gyre.md#parts-that-fail). All claims take R1 to R3, and Table 3 takes R4 too. Only Theorems 6 and 8 take the rules (C1), (C2) and (K), which are [an option of the specification](../specs/gyre.md#kept-proofs-and-chains) with no code.

The *kit* of a share is the share with its name, record, setting, $`\rho`$, $`\mathbf{t}`$, stored signature, checks, both seeds and the key of tags. A proof *appears* when it reaches a clean host or caller, or is put together there. A place of $`c'`$ is *sound for* the node $`(Y, \lvert c' \rvert)`$ if it is followed all its life, neither its kit nor the counter fails for good, and it is unexposed until a proof with this target first appears.

## 2. The key is not lost

**Lemma 1** (P5).<sup>proof</sup> At a followed place an acknowledgement or certificate leaves only after its kit is durable. From then on no part of the kit is written again, and the kit leaves the disk only in an erasure by Rule A or Rule B that was tested on this share.

*Proof.* *Name a label* stores a master seed only under a label that the party has neither named nor given up. *Draw a seed* needs the master seed on disk and no link seed, by R1 also none that fails. So the seeds of a place are written once.

*Store* tests in the act that writes that the seed is on disk with no name, and the signature leaves after it. *Send again* needs share and seeds whole. So a place has one name at most, which is written once.

*Give a purpose up*, and the erasure of a seed with no name on a proof, test for a name, whole or damaged, in the act that erases. A store before such an act makes it refuse, and a store after it finds no seed. *Erase on a proof* waits between its test and its last act, and in this time the entry can change only by another erasure of the same place. The last act takes the seeds of this label, which by R2 serve no other place. The space that an erasure clears after this act serves only the stores under this seed (B.1), so it holds no part of another kit. *A start* erases by the same row, and else removes only proofs, and space notes with their space where the seed is gone. All other acts write words, notes, keys of others, proofs, the counter and the secret of a hedge, and by R3 none writes the key of tags again. $`\square`$

**Theorem 2.**<sup>proof</sup> Under P1 to P4, at every time one of these holds. No followed place has erased a share under a node of the tree, so no act has touched its kit. Or there is a node $`(Y, \lvert c' \rvert)`$ of the tree, with a valid and fit record and a proof that has appeared, at which each sound place holds the kit of a true share. If $`f' + 1`$ places of $`c'`$ are sound, they fix $`\mathbf{s}_1`$, which P4′b makes the signing key.

*Proof.* Follow the proof of the theorem, over all erasures at followed places. Below the root, its Lemma 1 asks of a newcomer only that it runs Take and that its links open, and an unexposed giver loads the bytes that it stored, or none. In Lemma 2, the acknowledgement of a sound place in the first proof is its own, so it had stored. Lemma 3 is unchanged. Take the erasure with the largest $`\mu`$. A sound place of its target keeps its kit, or it would have erased on a larger $`\mu`$. $`\square`$

It follows that a lost disk does not count against $`f'`$, and a read after the first proof leaves the place sound, with its share. Even so, a reader can act on behalf of a place and have it named. This possibility forces [the theorems on progress](gyre-progress.md#2-results) to require $`T'`$ sound places that are unexposed and answer in time, with at most $`f'`$ faulty parties and under an honest coordinator. The adversary chooses the node, as a withdrawn target can still obtain its proof from late acknowledgements.

## 3. What callers give

A *naming* is what one caller notes with a label: the source, $`N`$, $`T`$, $`f`$ and the callers of the points. A caller that leaves the duties of Table 2 counts as control of its host.

| Row | Duty | Read by |
|-|-|-|
| *name*, *note a label* | a label once, by its clock and order, noted before a key is learned | Lemma 3 (a), (b) |
| *learn keys* | from the noted caller of the point, on the channel of (E3); the first key stands; it shows under a label only the key that its host drew for it (B.1) | (a) |
| *approve a task* | the record has the noted label, source, counts and keys; a move from a name that a resharing made only on its proof | (a), Theorem 6; Theorems 6 and 8 |
| *start a process* | a holder moves only on a word to join | (a) |

**Table 2.** Duties of callers, from Table A.

- (N) Take the record of the root, and each record toward which, from a node of the tree, the parties that are approved to join or exposed number $`T`$. If a caller that keeps its duties approved this record, then in the naming of one such caller at most $`f`$ points *count*, by the $`f`$ of this record. The root has such a caller. A point counts if its place is ever exposed, or if its noted caller is outside its duties when it sends the key that the naming caller learns.

**Lemma 3.**<sup>proof</sup> (a) (N) gives P1, and P2 for agreed moves, which [is enough](second-committees.md#6-majority-gyre). (b) If clocks err by at most $`\delta`$ seconds, each caller accepts as the number of a new label the least reading of all clocks, from $`2\delta + 1`$ seconds after the last label was noted.

*Proof.* (a) By induction on the tree the source is fit, so one of its $`T \gt f`$ parties is unexposed, and its caller approved. The record lists at point $`j`$ the key that the noted caller of $`j`$ showed for this label. If the point does not count, a clean host drew this key for this label, and its place is never exposed. (b) A noted number was at most a clock's reading. $`\square`$

Theorem 2 assumes nothing about what a newcomer is told of the source: [a false source](false-committees.md) puts its share outside the tree.

## 4. What is gone after a move

**Theorem 4.**<sup>proof</sup> Once an erasure, or a give-up that passed its test, has ended at a followed place, its host holds no secret part, process or link of this place, and none returns.

*Proof.* By *each erasure* one act takes share, signature, checks and both seeds, and ends each process and link that held a seed, a key from one or the share. The erasure ends once all noted space is clear, that of cut stores too (B.1), which a start finishes after a crash or a failure. The label stays noted, so no master seed is drawn for it, and each draw of a link seed, start of a process and store needs a seed on disk. $`\square`$

Assuming fresh draws and (E2) to (E4), [Theorem 6.1(c) on second committees](second-committees.md#6-majority-gyre) makes each later read free: it does not count against $`f`$. Its reduction deals with the faults as follows: a process that a crash has ended receives nothing, and the input of a store that is refused or left absent is delivered *dry*, as in [Lemma 1 of the frame](erasure-hosts.md#2-files-are-whole-on-such-hosts).

The verdict reads only three kinds of value:

- public values;
- tags, which the bounds count at each try;
- the fit of gifts, computed by [the game](gyre-links.md#7-what-parties-take-in) from the points of exposed givers.

A place that stores nothing may take other gifts, and in the proofs an exposed point is already given its shares of all batches. Each seed in an approved record counts as a share: givers wait for no word from a newcomer.

| Place | It goes on |
|-|-|
| a whole share under $`(X, r)`$ | the proof, by Rule A |
| no name, with both keys in the record $`r`$ | the proof |
| a whole share under a *sibling*, a record with origin $`X`$ and parent $`r`$, of lower label than $`c'`$ | the proof with a word to erase, by Rule B |
| no name under a sibling, or a master seed alone | a give-up only |
| a share under a sibling of equal or higher label | a proof from $`(X, r)`$ to a still higher label, or a move of its own name |
| a share below a sibling that has moved on | moves of its own line only |
| a damaged entry | nothing, until it loads |
| another name under $`r`$, from a second key generation | a move of this name; its seed opens the party's points of the first key |

**Table 3.** What a proof of a move from $`(X, r)`$ to $`c'`$ ends at a host that it reaches. A place that has not gone is live.

A host tests a proof on arrival and at a start, and the one act in which it stores the proof is the act that erases. The proof must therefore arrive again after a crash during the waits, a late store or a late word to erase. Callers may delete the proof together with the name it made, with the result that a host away for two moves may find none.

**Proposition 5** (shares for good).<sup>proof</sup> With no corrupt party, the coordinator can leave a whole sharing that no rule of B.1 or B.6 ever erases.

*Proof.* A proof needs signatures of givers, which neither givers nor newcomers store. The coordinator runs a move to label 7 to its end and holds the proof back. The callers approve a move to label 9, which it treats alike. Then it shows the proof for 7. The old holders erase by Rule A, the key lives on under 7 and moves on from there, and the shares under 9 meet the fifth row with no holder of $`X`$ left. $`\square`$

Hence $`f' + 1`$ reads, made at any speed, obtain the key, and under B.1 and B.6 alone no [rate of reads](erasure-hosts.md#4-what-is-gone-after-a-move) is safe. Two further rules make the erasure possible.

- (C1) A task is valid only if the label of its next record is above that of its old record.
- (C2) The *ancestors* of a place are the source in its note, if it is not zero, and with each ancestor $`(X_1, r_1)`$ the origin and parent of a record with digest $`r_1`$, if they are not zero. A *chain* is a list of proofs in which the first moves an ancestor and each other moves the target of the one before. **Rule C.** A place may go by *each erasure*, whatever its entry holds, on a chain whose last record has a label above its own.

**Theorem 6.**<sup>proof</sup> With (C1) and (C2), Theorem 2 holds, and so does Lemma 1 with Rule C, which is tested on the place. For each node of the tree with a proof that has appeared, and each place of lower label whose noted source is a node of the tree, each link of a chain for this place has appeared.

*Proof.* Let the place hold a share under a node of the tree when it goes. By R2 a place of the root has no ancestor. Below the root, its caller approved the take on a record with the noted source, so by R2 this source is the origin and parent of its record. A node other than the root came from the node of its origin and parent, so all ancestors lie in the tree. Lemma 2 of the theorem, applied to each proof in turn, puts each target in the tree, fit and stored by its sound places. Let $`\mu`$ be the label. It rises under Rule A by (C1), and under Rules B and C by their tests, which is all that the last step of Theorem 2 uses. For the second claim, the root is an ancestor of the place. Each node between the root and the given one was moved by an unexposed giver, whose caller held the proof of that node. $`\square`$

Rule C reaches rows three to seven of Table 3 but not places of the key generation, which have no ancestor. For all rows but the sixth one ancestor suffices, and each ancestor beyond the first needs a record on its digest. In Proposition 5, once the line of 7 has a proof above 9, the shares under 9 can be erased.

(C1) is necessary. If the rules lacked it, 9 would move to label 3, and Rules A and C would erase the shares under 9 and 3. P1 bears the cost of the rules. More than $`f`$ keys of a retired record that escape erasure can have all of its descendants erased, with no word of a caller, and so lose the key.

Theorem 6 permits the erasure, but the chain has to come from elsewhere. Callers must keep the proofs all the way back to the fork, each of up to 616 kB at 17 of 25 (B.8), and give them to the hosts of each target that was ever approved. This is not enforced by any step. When the old hosts have been cut off and left, nothing guarantees that some clean party knows both the line of 7 and the hosts under 9, unless all callers read one list of targets.

## 5. The next move

**Proposition 7** (a freeze).<sup>proof</sup> With no place exposed in its life, the coordinator and the network can leave a name that signs and never moves.

*Proof.* The coordinator shows the proof to old hosts alone, and the network drops what they send until their waits end. They erase and store the proof. Then the adversary controls these hosts at no charge, or they leave, or the proof fails at a start and is dropped. Newcomers can send their acknowledgements again, but the signatures of the givers are gone with the identity keys, and callers approve no move without the proof. Hosts of a lower sibling can take the part of the old ones, under Rule B. $`\square`$

This means the proof must lie at sound newcomers before the old shares are erased. Signatures do the job of [the words of named operators](erasure-hosts.md#5-moving-the-key-again). A host tests them from the record, consulting nothing more, and this holds equally for a sibling or a chain. The count used is $`g' = \min(N' - T', \lfloor (N' - 1)/2 \rfloor)`$.

- (K) A place that holds its kit and is shown a proof with its node as the target writes this proof durably. From the end of this write on the copy belongs to the kit: no start drops it, and a second copy is written only beside one that fails. While kit and copy load, the place signs name and digest of its record under a context *kept*, as often as it is asked. A proof is *full* with such signatures of more than $`g'`$ distinct points of $`c'`$. The coordinator hands the proof to the callers of $`c'`$, who pass it among themselves, ask the hosts of $`c'`$ for a copy if they lack it, show it to their hosts and gather these signatures. Rules A and B take a share, and Rule C a place, only on a full last proof, and callers approve on, keep and pass on full proofs where B.6 says proofs. These acts of callers are duties in the sense of Table 2. *Sound* and *appears* are read for full proofs.

**Theorem 8.**<sup>proof</sup> Take P1 to P4 and (K), with Rules A and B, or with (C1) and Rule C too. Theorem 2 holds, and each node of the tree from which an unexposed place has given, but the root, has a full proof that has appeared. In the second case of Theorem 2 let at most $`g'`$ places be not sound. Then a sound place holds a proof of the node, and if $`N' - g'`$ sound places answer their callers, these get a full proof with no coordinator and no old host.

*Proof.* (K) only narrows the erasures, its two acts write no other part of a kit, and the caller of an unexposed giver held a full proof of its node. A sound signer of the first full proof signed itself, after the write, and still has its kit with the copy. Any $`N' - g'`$ sound places include one of the more than $`g'`$ signers, and $`N' - g' \gt g'`$. $`\square`$

For this count, and if these places answer, $`T'`$ or more callers of the node hold the proof that an approval needs. [Theorem 1 (d) on progress](gyre-progress.md#2-results) says when an approved move ends, under the premises it states; in that theorem, a party that crashes in a batch counts as faulty.

Since no share is erased until a full proof appears, $`T`$ holders of the source must remain until then. No proof is needed for the root to move. Approvals require full proofs, or else newcomers could move on and erase their keys before they sign. Until the full proof appears, a read of a newcomer is classed as early.

At 17 of 25, where $`N' - g' = T'`$, the rule costs one exchange, 9 signatures of 4,627 bytes, which take a full proof to 658 kB, and a durable copy of the bare proof, up to 616 kB, in the kit of each newcomer, 15.4 MB a move for all 25.<sup>[computed](../code/calc/terms/gyre.py)</sup> If $`T' \le N'/2`$, more than $`T'`$ places must answer, and losing more than half of the newcomers before they sign leaves the old shares in place and the new name unable to move.

(K) can also leave old shares in place forever. A full proof may be held only by givers of the next move, who erase and are then controlled, while at the other places the bare proof gathers too few signers. The write that *kept* signs may additionally carry the full proofs from the root to the source, at up to 658 kB more for each move. A sound place of the last node then still has them, but they must still reach the old hosts. As the signatures cover public values under a context reserved for them, the sentence on links in the proof of Corollary 1 applies to them, and the bounds on forgery hold under (K).

## 6. What each test is for

In Table 4 there is a schedule for each row of [the table of tests](gyre-erasure.md#4-what-the-tests-are-for) and for five clauses of Lemma 1. The *strangers* are those who hold all keys of a record $`s`$. In rows where Rule B acts toward strangers, the schedule also drops the word to erase.

| Dropped | Schedule |
|-|-|
| the parent | The live record has origin $`X`$. Strangers sign a move from $`(X, \lvert s \rvert)`$ to a record of theirs with origin $`X`$ and a higher label, and Rule B erases the live shares. |
| the same | Holders of $`(X, r)`$ give to $`c'`$. Its newcomers were told $`s`$, and take gifts of strangers on the true $`\mathit{sid}`$, $`V`$ and key. Their acknowledgements and the true givers make a proof, and Rule A erases the old shares. |
| the record in an acknowledgement, with the test of signed link keys | Newcomers who were told $`s`$ store gifts of strangers under the true name and a record with parent $`\lvert s \rvert`$. Holders give to the record with the same keys and parent $`r`$. The acknowledgements serve its proof. Either test alone bars this, since a label has one link seed. |
| the strict order | Moves from one name to labels 7 and 9 both end. Old holders erase, holders under 7 erase on the proof for 9, and those under 9 on the proof for 7. |
| the origin | At 3 of 6, two key generations under one record leave $`X_1`$ at three parties and $`X_2`$ at the others. $`X_1`$ moves to label 7, and its old shares go. $`X_2`$ moves to label 9, and Rule B erases the shares under 7. |
| zeros in key generation | A key is made under a record with parent $`\lvert s \rvert`$. Strangers show a move from this source to a higher label of theirs, and Rule B erases it. |
| $`f + 1`$ givers | If $`f`$ suffice, the corrupt givers sign a move from $`(X, r)`$ to strangers, who sign acknowledgements, and Rule A erases. |
| the giver's test of the key | A task names another $`\mathbf{t}`$. Newcomers store true points beside it, and Rule A erases the old shares. No node is whole, and later attempts show $`\mathbf{s}_2`$ (B.1). |
| the store before the acknowledgement | Acknowledgements leave, the power fails at $`N' - f'`$ newcomers, and Rule A erases. |
| test and erasure of a seed in one act | A give-up finds no name, the store and the acknowledgement follow, and the erasure takes seeds and entry. |
| R1 for a name | One load fails after the acknowledgement has left, and a give-up takes the place. |
| R1 for a link seed | One load fails, the word to draw comes again, and a new seed replaces the one in the kit. The share stays and serves no act, since the record lists the old key. |
| only the share that was tested | A host holds a true share and, in another place, gifts of strangers under the same name. Strangers move their node, and an erasure by name takes both. |

**Table 4.** Schedules against Theorem 2. No party of the tree is corrupt, but in the row on givers. The last four are played at all hosts but $`f'`$, with the proof of the move late where it is needed.<sup>proof</sup>

## 7. What the search covers

With ideal signatures and shares, [an exhaustive search](../code/calc/security/erasure-gyre.py) explores the acts of Tables A and 5a under R1, R2 and R4, from 3 of 3 to 5 of 7. In scope are:

- up to five records;
- shared hosts and two keys of one record;
- retries and false old records;
- crashes, failing loads and give-ups;
- places read, controlled, damaged or lost within the bounds.

Under B.1 and B.6 the search ran 25 cases, the biggest reaching 4,632,286 states. Throughout the 25, shares are never lost without a whole node, ended places never hold a secret, and no purpose ever has two names with a proof. Among what the search finds are the schedules of Propositions 5 and 7 and all those in Table 4.

Under (K) the search ran 15 larger cases, and in each of them a proof for the next move is always on hand. In 8 of them, (C1), Rule C and the proofs of the line stored with the share are added. With these additions, a stored proof or a later move can end each second sharing, if callers know all targets.

Removing any of the following breaks a claim in these cases: the count, the write before the signature, the keeping of the copy, full proofs for Rule B, Rule C or approvals, (C1), or a test of Rule C on zero or on the label. The search does not cover the inside of a batch, secrecy, the learning of keys by callers, R3, the space of cut stores, clocks, or committees with different bounds.<sup>[computed](../code/calc/security/erasure-gyre.py)</sup> [A second search](erasure-hosts.md#7-cut-writes-by-search) plays space notes, cut stores and erasures that fail on the disk of one host.

## 8. Limits

- Some places remain live under every rule here: a damaged entry of the key generation, the seed of a second key, a place whose note fails or is absent after a crash, a place whose space note, clearing or erasure fails, and a host that is shown no proof.
- [Helped Gyre](../specs/gyre-helped.md), [import and shared seeds](gyre-options.md) and hosts that keep one master seed are not covered.

The Lean model and the code are simpler than the hosts described in this file. In Lean, disks never crash or fail. The code has no disk at all. Both leave out (C1), (C2) and (K). The claims made here about crashes, failed loads and the three further rules are based on the proofs above and on the search in Section 7.
