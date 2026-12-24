# Graupel: what erasure keeps and removes

At issue is which old shares a Graupel host erases when the key moves to a new committee, and under which rules it erases none of the shares that the key still needs. We extend [the frame on hosts](erasure-hosts.md), and any model, fact or theorem cited without a further name refers to that frame.

Erasure goes wrong in one of two directions. A host that erases too little still holds an old secret once the key has moved; a host that erases too much, or erases on a false word, loses the key. When a host erases is fixed by section 9 of [Graupel's key generation](../specs/graupel-keygen.md#9-the-key-file-and-old-shares), and the tables that go with it bind hosts, operators and readers. We prove that hosts following both erase no share of a live generated key, and we state what is gone after a move. The theorem concerns the form that has no disputes. It applies to a generated key, and also to a dealt one if the dealer and the operators keep rules N4 and N5 of the dealer's duties, and links and the signature are ideal. Its conclusion is the bound that the adaptive proofs give on Graupel's key files, which is their bound on forgery plus a few terms, for classical and for quantum queries, as they stand beside committees of the adversary.

The result hinges on seven rules of the specifications, governing stores, files and words. Without them nine schedules lose the table or dealt records, keep an old secret, show a dealt key or freeze the key. Section 4 matches each schedule to the rule that defeats it. The searches over small committees in section 6 find all of them except one case and confirm that the rules defeat them.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Text, readings, duties and rules

KS is the specification of key generation. These bind beside it: [the duties of signing](../specs/graupel.md#13-duties-that-no-check-enforces), [Tables A to C](graupel-keygen.md#13-hosts-operators-and-readers) for hosts, operators and readers, [Table 4a with the duty (K)](second-committees.md#5-graupel), and [the table of a deal](graupel.md#13-the-dealer-its-reports-and-new-deals). Words in italics name a row, of Table A unless another table is named. Here $`f = T - 1`$ and $`T^+ = T`$.

A key is a public key with the hash of its table. The *note* is the binding once it names a key, the *round note* is the one before round 24, and the echo is the set of tags named $`\texttt{stored}`$. The *kit* is the record with its name, the committee and number that were written at the telling, the ML-KEM key, $`\mathsf{hk}_i`$ and the table, and for a dealt record also dealer, holders and form. Where a host keeps [a count in its strings](../specs/graupel.md#13-duties-that-no-check-enforces), the count belongs to the kit. A place that takes a record from another dealer than that of its key counts as exposed and as not followed. For a dealt key the dealer is honest and unread until the string of its deal has left, and its disk has faults of the first two kinds. For its own holding $`R_0`$ the report to the dealer stands for the echo, and $`\mathsf{t}_{R_0}`$ is the time of the end.

| | Reading | Words that bear it |
|-|-|-|
| T1 | What the row on starts says of a part that fails or is missing holds at each act. | *a start*; KS 9, *in every test a share stands* |
| T2 | A stored file loads if length and signature pass. | *take a file* |
| T3 | The holders of a record from a run are its own field. | Table 4a, *each write of a record* |

| | Duty of an operator | Source |
|-|-|-|
| O1 | It does not destroy $`X`$, and asks to remove a dealt record only on the state *void* on this name, which it takes from the dealer on an authentic path from its own ledger, and under the key of N4 where this rule is taken, for a key that this ledger does not hold as published. | KS 11; table of a deal, *remove a record* |
| O2 | It keeps all rows of Table B. | Table B; read by part 4 below alone |

The adversary picks all other words, within the naming and confirmations on which (B) and (E3) rest, and within the caps under which the bounds of section 2 hold, also where O2 is not taken. These are the caps of [row A11](adaptive-graupel.md#2-the-obstacle-and-the-gate) on key generations, on resharings of the key ($`2^{22}`$), on runs and offers of tags ($`2^{64}`$) and on ciphertexts ($`2^{38}`$), those of signing, and [the cap on deals](graupel.md#13-the-dealer-its-reports-and-new-deals).

Each part of the theorem names the rules that it takes. [KS 9](../specs/graupel-keygen.md#9-the-key-file-and-old-shares) prints N0 to N3 and M, and [the duties of a dealer](../specs/graupel.md#the-dealer) print N4 and N5.

| | The rule is on |
|-|-|
| N0 | the filing of parts under the key of the draw, durable writes and the flush after a start |
| N1 | tables, which are written beside the old copy |
| N2 | the source of handle, $`T`$ and $`N`$, which is a file on the old committee, and the test of a file by the first user |
| N3 | files, which are written whole and bar acts while they fail |
| N4 | the word *void*, under a key of the deal that the end erases |
| N5 | the dealer's store, as records of [section 8 of the frame](erasure-hosts.md#8-records) |
| M | words before a file is taken: [the rule on files](erasure-hosts.md#5-moving-the-key-again), with $`g = \min(N - T, \lfloor (N - 1)/2 \rfloor)`$ and (A) read at this $`g`$ |

## 2. The theorem

Let $`\varepsilon_W`$ be the bound of [Theorem F](adaptive-graupel.md#7-key-files-are-whole), or of [Theorem 4](adaptive-quantum-graupel.md#2-the-theorems) for quantum queries, as [Theorem 5.1](second-committees.md#5-graupel) carries them beside committees of the adversary. For classical queries it is the bound on forgery at $`F_5 = 1`$, under the correct-evaluation assumption, with $`\epsilon_{\rm chk}`$ raised by $`\mathsf{n}_{\rm kg}2^{-277.8} + Q_h(\mathsf{n}_{\rm rs}2^{-320} + 2^{-505}) + 2^{-22000}`$. For a dealt key it is the bound of Theorem C there with the last two terms, times the number of deals as in Theorem 5.1. This takes exact draws, and [Theorem 2 on the dealer](graupel-dealer.md#2-the-theorems) carries it to the draws of the specification, under the four premises there. For one key generation and $`2^{128}`$ classical queries the added terms, times $`T`$, are $`2^{-167.9}`$ at 17 of 25, $`2^{-98}`$ at 67 of 100 and $`2^{-61.8}`$ at 65 of 128. For $`2^{128}`$ quantum queries in $`2^{64}`$ layers they are $`2^{-101.9}`$, $`2^{-32}`$ and void.<sup>[computed](../code/calc/security/adaptive-graupel-keys.py), [computed](../code/calc/security/adaptive-quantum-graupel.py)</sup> Each figure takes one shape for all committees of the key, and Theorem 5.1 reads the largest over the shapes that the game allows. So a key made at 17 of 25 that may move to 65 of 128 has the figures of the latter. With no limit on shapes the terms are [at most](adaptive-graupel.md#7-key-files-are-whole) $`2^{-60.8}`$ at $`2^{128}`$ classical queries, and they pass 1 from $`DQ = 2^{186.9}`$ for $`Q`$ quantum queries in $`D`$ layers.<sup>[computed](../code/calc/terms/graupel.py)</sup>

**Theorem.**<sup>proof</sup> Take the form with no disputes, a key that counts or a key that was dealt with a committee and whose deal has ended, (E1) to (E4), (B), (K), T1 to T3 and N0. For a dealt key take ideal links, private and authentic, an ideal signature under the key of N4, the row of Table 4a on the key of a handing, and, for the dealer's store alone, the model of Lemma 8, whose chance $`\varepsilon_{\mathsf{st}}`$ and, under its rule 8, the chance of guessing a key add to $`\varepsilon_W`$. Parts 1, 2 and 4 hold except with chance $`\varepsilon_W`$, with the calls of Lemma 1 added.

1. *No loss.* Under O1, Theorem 2 holds for the kit less the table, also for $`R_0`$, and under N1 for the whole kit. A dealt key takes N4 and N5 too.
2. *What is gone.* While the held file loads at each act, or under N3, Theorem 3 holds for kinds (i) and (ii). It holds for kind (iii) under N2, and else only where the binding named $`X`$ when the file became durable. The step also ends each lower place that was only drawn for a move of $`X`$.
3. *Secrecy.* Corollaries 4 and 5 hold, with the bounds of Theorem 5.1. A dealt key takes N4 and N5 too, since the dealer may be read once its string has left. Its bound gains $`\varepsilon_{\mathsf{st}}`$ and, under rule 8, the guess of a key, since part (a) of the lemma on the dealer's store holds off these chances. Take keys of 32 bytes under [a pad from a random oracle](adaptive-mobile.md#9-backups-and-real-machines), with no nonce shared by two keys. Then a query tests one key, and a key that hides a secret of the deal never shows. So the guess costs $`Q_h2^{-256}`$ for each deal, or $`\mathsf{N}(2^{-256})`$ of [the quantum proof](graupel-quantum.md#1-model-and-notation) by [Theorem 10 of the lift](quantum-lift.md#57-values-that-are-never-shown), here and in $`\varepsilon_W`$.
4. *Moving on.* Add to the premises of part 1, N1 among them, O2 for the operators of sound and of new lines, M and (U). Then Theorem 7 holds, with $`K`$ the highest among the first committee and those whose file has counted in the ledger of an operator that had kept M. It takes that no other committee of $`X`$ has the order of $`K`$, that $`K`$ stands in the ledgers of its sound lines, that words between these operators arrive, that each approval enters their ledgers before its first word (a row that Table B trusts and no test keeps), that the order of the target lies a small step above the highest entry of each, that no approval of equal or higher order enters before the last telling, that no timer ends a run of the move or gives a new place up before its store, and that the caps on runs and moves are not spent.

The value of $`\varepsilon_{\mathsf{st}}`$ in [the file on Serac's deals](serac-deals.md#1-model-and-rules) is for digests and fixed strings of 64 bytes from a random oracle. The dealer's [checksum](../specs/graupel.md#121-keys-commitments-and-pads) keeps 32 bytes of $`\mathsf{Hash}`$, of which the specification asks only collision resistance. Read these bytes as a random oracle whose calls count with the others. For $`N_f`$ changes that a read may carry, the same argument then gives the first term $`N_fQ_h2^{-256}`$, or $`\mathsf{N}(N_f2^{-256})`$ with $`\mathsf{N}`$ of [the quantum proof](graupel-quantum.md#1-model-and-notation). At $`N_f = 2^{40}`$, as there, and $`2^{128}`$ queries these are $`2^{-88}`$ and, in $`2^{64}`$ layers, $`2^{-22}`$.<sup>[computed](../code/calc/terms/graupel.py)</sup> The second term stands for cells of 64 bytes, and a checksum of all 64 bytes would give the first term printed there.

N0 and N3 are idle on a store where a write or erasure fails only in a crash, what loads is durable, and no part is ever cut or failing but a table, or a record with its tags and the fields of its write. There part 1 for a generated key less the table, part 2 for kinds (i) and (ii), and part 3 for a generated key take none of the seven rules. (U) is a premise, since no bound is known on the rate of failed blocks under errors that cheaters chose. [The file on false committees](false-committees.md#3-order-numbers) treats orders and false names of operators.

## 3. Proof

**(G).** (W1) and (W3) are claims (i) to (iii) of Theorem F, which hold at each mark. The report holds the order of the record, and the mark of a corrupt dealer's record is no mark there. The first steps are [Game 1 there](adaptive-graupel.md#63-the-way-there) and [section 5 of the quantum proof](adaptive-quantum-graupel.md#5-sessions-and-strings-once-for-all-keys), which Theorem 5.1 shows free of any bound. They count 255 guesses for each run and each offer of tags, and give (W4). The other keys lie toward exposed lines or come from a corrupt dealer. The classical proof counts all that they give as *known* (Game 2, Games 6 to 8 and Lemma 8 there), with no term on ML-KEM after Game 1, and the quantum proof hands them out in its step 5.

**A dealer's holding.** The dealer ends only on one report for each number, and a place reports what it has read back (table of a deal: *end*, *report*). The link brings the dealer's record alone, and the table passes C0. So each place that is unexposed at the end has stored the dealt kit, which is (W2) and (W3) for $`R_0`$. Outside a forgery or a collision an unexposed signer formed the report of a file from its record, so a file on $`R_0`$ carries order 0.

**Lemma (the dealer's store).** Take N0, N4 and N5, with crashes, cut writes and failed loads at the dealer, in the model of Lemma 8 and off its chances. (a) From the time at which the string leaves, the store holds no secret of the deal and not the key of N4, but as Lemma 8 (d) allows. (b) No word *void* under the key of N4 is given for a deal whose string leaves, before or after, also not by a reader after the string has left. (c) No act removes a string that has served. If *end* is cut, no further fault comes, no part at the three positions of the deal fails for good, the guard on copies serves and is empty or is lifted, and all reports come again, then the string leaves unless the deal is voided.

*Proof.* (a) The string is a word of rule 7, whose test reads the record of the deal and that of the key. Lemma 8 (d) applies, and no step stores these secrets anew, since a deal starts once and each later step loads a version that holds it. (b) The version of the end is written after the erasure of the key has ended, so no word follows its first byte, and by (a) no reader gives one. A word before it needs a record that serves with the name alone, on none or under the name of a later deal, after the entry among the voids, which follows the start of the deal. From then on no version that holds the deal loads, so *end* does not begin. (c) A string lies in a room only after the mark is durable, and the mark stays. So the record is not dropped, a version with a string is not voided, and the position takes no new deal, whose name would be refused. After a cut the record serves again with the deal or the string, by Lemma 8 (b) and (c). With the deal, reports are asked again and *end* comes again. $`\square`$

**(D).** The table lists each input that precedes a write.

| Input | Tests of the run | Write |
|-|-|-|
| a word †, a file, bytes of a table, a request for R1 | hashes, forms, C8, C0, the signature, C7 | keys, binding, committee, approval, keys of link and dealer, file, table, the record of the application |
| reply to round 23 | C2 to C5; both bits are 1 | round note |
| reply to round 31 | C2 to C5; K6 | table, key in the binding, record, tags |
| reply to step 6 of KS 8 | R3 to R5 | table, record, tags |
| an offer of tags | equal to the stored ones; the test on zero bytes then reads offered bytes | the count before the test, then the mark |
| a record on a link | the tag of the link, then the fields | key in the binding, record |

**(V).** Erasures follow a file, a word or a timer. The tests and answers of a host read which parts stand, and their public fields. Words and the verdicts above fix these, and the faults fix which of them load, beside the test on zero keys, which [Lemma 4 of the adaptive proof](adaptive-graupel.md#63-the-way-there) drops or keeps on known keys. Binding, committee, round note, count, tables and files outlast a place, whole or cut. Key and table come from the replies to rounds 23 and 24, the request or the deal, and the rest from words. The keyed mark goes in step 3, and a give-up meets none (T1).

**F0.** The rows *a run, batch or session* and *a start* keep runs, batches and leaves in memory. Approvals lie on disk, and no step spends them. Steps run once, and an offer of tags is a run of its own. A host shows that a call failed and not why (duties of signing), and the tests of R1, whose failure alone leaves a batch alive, are public. Row by row, keys, messages, tags, replies and R1 leave after their writes. No fault opens an act: share and round note stand when they are cut or fail (T1), step 3 erases keys first, a run and a write load keys and binding, and N0 serves telling, give-up and the flush.

**F1.** *Draw* writes kind and order, and for a resharing the key. A telling and a link ask that the committee has this order. *Write a share* asks that the binding loads and names this key or none, writes the key there first and never replaces it. A place stores once, since the same act refuses where a share stands. The step reads key and order from the binding or the record, and a place where neither loads stays live (*a start*).

**F2.** The keys are durable since the draw, and the committee since the telling. In a run the table is durable before the record is begun, and *send tags* asks that share and tags load. *Mark* needs all $`N - 1`$ stored tags, and *R1 for the key file* forms the report from the marked record on which the batch started.

**F3.** Let a share stand at $`p`$. The table lists the acts of a host that write or remove.

| Act | Why the kit stays |
|-|-|
| draw, tell, round note, mark, count of offers, approve a message, take the dealer's key; a flush | each writes a part of its own (T3, N0), and the mark lies apart; a flush changes no byte |
| write a share, take a dealt record | refused at $`p`$; at another place it is filed apart (N0), in space of its own (KS 9), and ends only approvals, batches and runs; an equal record changes nothing |
| end a run, timer, end of a link's key | memory, or the key of the link |
| give up, retire | refused, in one act with the test that a share stands under this draw (N0), also where it fails or is missing beside name, tags or mark |
| take a file, a start | they erase places of the file's key with an order strictly below it, and remove a lower file |
| remove a record | barred by O1 and part (b) of the lemma on the dealer's store |
| write a table | under its hash, if the copy is missing or fails, and at a place with a dealt record on any offer (table of a deal, *bytes of the table*); another key can name the same hash; a copy goes only beside one that is durable; N1 gives the last sentence of F3 |

**F4.** The binding names key and order before the public key of a new place leaves, and else before the record. It outlasts the erasure.

**F5.** The file is durable first, and a held one goes only once a higher one is durable beside it. *Draw*, *start a run* and *write a share* refuse below a held file, and a batch or dealing needs a record, which the step has taken or, where it stopped, bars (KS 9). A start repeats step 3 before any other act. Without N3 a file that fails gives way to a lower one, so F5 takes N3 or the premise of part 2.

**F6.** [Table 4 on second committees](second-committees.md#5-graupel) lists the kept secrets, and the key of a link joins them. Step 3 of KS 9 names each of them, and finds them by N0 and the space in the name, or stops. Where no share stands, only keys, link, tags, runs, leaves and approvals exist, and *give up* takes these. A start of a run and a write load the keys of the place. All secrets come from fresh bytes of the place, its runs or its dealer, which is (E1). No start repeats a give-up that was cut, so the place lives until it comes again.

**F7.** A dealer deals in step 3 of KS 8, after the tags named $`\texttt{joined}`$ of all parties have passed, those of $`T`$ or more dealers under stored keys. Each run needs a leave.

**F8** fails without N2, since a user takes a key on $`T`$ reports of stored shares, and handle, $`T`$ and $`N`$ may come from words. Theorem 3 reads it for kind (iii) alone, and the first sentence of N2 gives it.

*Parts 1 to 3* follow by Theorems 2 and 3 and Corollaries 4 and 5. For a dealt key, part (a) of the lemma on the dealer's store leaves a later reader of the dealer no secret of the deal except as Lemma 8 (d) allows. *Part 4.* A file counts before each word to take it, so the proof of Theorem 7 gives the shares and a kept file for this $`K`$, and no committee above it leads in the ledger of a sound or new line. It remains to pass Table B. The $`N - g \gt g`$ sound lines show each other the file and give their words, so $`K`$ leads in their $`T`$ or more ledgers. Their operators name the target, sign equal words, enter the approval and tell the request. New operators join on these ledgers, where $`K`$ leads, take handle, $`T`$ and $`N`$ from the file, and get the table by N1. A file that fails is handed again from the ledger. $`\square`$

## 4. Nine schedules that the rules stop

Each row drops the rule of its last column.

| Schedule | Result | Stopped by |
|-|-|-|
| At each host with a copy, one load of the table fails, bytes with its hash are offered, and a crash cuts the write. At a place with a dealt record no load need fail, nor, without Table A, in a refresh on the same hosts. | All shares stand, nobody can sign or deal, and nobody is corrupt. | N1, at a second copy of [the table](../specs/graupel.md#7-the-table-and-the-dealer) (269 MB) on disk during a write |
| A deal ends. Its dealer is read later and says *void* to operators whose ledgers lack the key. | They remove $`N - T + 1`$ records. | N4 |
| A load of an open deal fails, the dealer lists its name as void, and a crash comes before the erasure. The list fails at the start, so the deal goes on and ends. Then one load of its string fails, and the state reads *void*. | The same, with nobody corrupt or read. | N4 |
| A crash cuts a write of an open deal and leaves bytes to which no name leads, or cuts an end after the string, and one load fails at the start. The string leaves, and the dealer is read. | The dealt key shows. | N5 |
| A host finds a record by the committee of its place. This part fails once at a give-up on a timer, at $`N - T + 1`$ hosts, or once in step 3. | The keys go beside a share, so the key signs and never moves; or an old share stays. | N0 |
| The coordinator holds the reply to round 31 back from $`p`$. The others store, report and move the key on words. The host of $`p`$ drops the file, or holds it and only refuses the store. | The share of $`p`$ stays in memory and its ML-KEM key on disk, or it stores late. | N2, where one cheater that keeps its tags back fails the key generation; without it, only the give-up a set time after the round note |
| After a move to $`K'`$ one cheater or lost place leaves $`T' - 1`$ marks and one file. The file goes to $`N - T + 1`$ old hosts with no new place, which erase and are then controlled, and their operators give no more words. | The old committee is gone and still leads, and $`T - 1`$ lines cannot enter an approval. $`K'`$ signs and never moves. | M |
| A key generation leaves one file and $`T - 1`$ marks at sound places (a mark that is offered again and cut counts as absent). The coordinator hands it to $`N - T + 1`$ hosts of the committee, and a crash cuts each write. | A file stands and none loads, which bars each move, and no operator has one to hand. | M, or, without N2, N3 while no file fails for good |
| A higher file fails once and a lower one is handed, or its bytes load at a start and are not durable. | A place below it is drawn and stores. | N3; N0 |

**Table 1.**<sup>proof</sup> In the seventh row Table B keeps the old operators within their bound until a higher file stands in each ledger. That allows $`T - 1`$ corrupt ones, and 9 serve at 17 of 25. [Table D](graupel-keygen.md#14-what-dropped-rules-give-away) lists what follows when a row of Tables A to C is dropped.

## 5. What stays, and limits

- KS defines no steps for *destroying a key*. The code keeps nothing on disk, which leaves the facts and rules here as duties of hosts, operators, users and the dealer.
- *A deal whose record is suspended for good*, or that fails for good under the mark *ending*, shows no string, and no backup puts it right. The dealer then counts as holding its bytes until the disk is destroyed.
- *A real signature under the key of N4* adds to parts 1 and 4 the number of deals times its advantage against forgery with no signing query. The reduction guesses the deal, plants the public half, runs all else on real code and the adversary once, and stops if the dealer would say *void* on this deal, the one word that the key signs. By part (b) of the lemma on the dealer's store this stop meets no deal whose string leaves. By part (a) a later reader finds the secret half only under a key that has gone, whose guess the theorem already counts.<sup>proof</sup>
- *A dealer that keeps its key* can sign a file of any order and use it to have all shares erased.
- With N3, *a file that fails* blocks moves at its host until it is handed again, and M makes sure that happens. With N2 and no M, the coordinator can freeze the key by withholding the only file (Proposition 6).
- *Secrets remain* in the cases the frame lists, and in records that have no committee, since no file reaches those. A place stays live where an erasure fails or the name of its record fails to load. A cut write stands, so it bars a give-up, and after a failed key generation it stays until the operators destroy the key. If a binding fails permanently and step 3 is cut by a crash, the record fails as well and the share is left unerased. A deal cut within its end and then given up leaves behind records that no word removes.
- *The state* that a host reports names no live run, and so a place has ended only on a file or on the reply to a give-up.
- *State reset and cloning* lie outside the theorem, since a cloned party can [store a false share unseen](resets-graupel.md#5-one-coin-key-one-record).
- Other forms of Graupel are outside the theorem.

## 6. Searches

[The first search](../code/calc/security/erasure-graupel.py) models hosts, operators, the table and an honest dealer, with ideal tags, shares and signatures, for committees as small as 2 of 2 and as large as 3 of 4. Runs may involve up to four committees, shared hosts, two keys, retries and equal orders, together with capped crashes inside acts, failing loads, lost parts, reads and control. The search completes on 32 cases, both with N0 only and with N0 to N4 and M, and its largest case has 1,971,669 states.

With N0 as the only rule, the files on a committee all name one sharing, and a share is lost only through a false *void*. The search finds each schedule of Table 1 except that of N5 and one case in the last row, where bytes load at a start but are not durable, and the rule of each row closes the schedule in that row. Both routes to a false *void* are single acts, and N4 disables them. With N0 to N4 and M, no case loses or freezes the key, and secrets are left only where parts fail or vanish. Read at $`g = N - T`$, M freezes 2 of 4.<sup>[computed](../code/calc/security/erasure-graupel.py)</sup>

The model leaves out values, forms, caps, joins in several steps, records with no committee, the dealer's store, the space of a write, erasures that fail and restored disks. [A second search](erasure-hosts.md#7-cut-writes-by-search) explores names, their space and erasures that fail on the disk of one host. [A third](../code/calc/security/erasure-graupel-dealer.py) explores the dealer's store for one deal, with four crashes and four failed loads, and takes records in the form given by Lemma 8 (a) to (c). It finds both routes to a false *void* without N4 and, without N5, both cases of the cut deal once a cut write may leave bytes that no name finds or the end is several writes. Under both rules no claim of the lemma breaks, whereas dropping any one of four clauses breaks a claim. It omits several deals, backups, bytes that load but are not durable, the lifting of the mark, the guard on copies, the end of the key after a void and reports that are not repeated.
