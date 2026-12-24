# Key files: proof of the rule

We prove the five claims of [the proposed rule on key files](../specs/key-files.md) regardless of committee size. Section 4 shows the limits on what operators can do about a stalled move. Sections 5 and 6 catalogue what breaks when a part of the rule is removed, and section 7 says what Lean checks. All terms, including steps, tables, duties (D) and the interface (I), are used as the rule defines them.

## 1. Setting

The adversary is the coordinator and the network. It also picks when operators act, when hosts crash, and which places it reads, controls, damages or destroys, within the bound $`f`$. A step is read with its rows in Tables 1 and 2. By the lock, a test and its write or begin are one act, and the acts of one host follow one another. The parts of step 7 are acts of their own, with any other acts and crashes between them, while only a crash can cut a start. A crash and the start after it clear the memory of a host. A write that reports a failure may read as done and be gone after a later crash, and a read may fail and later pass. The word and the file are those on disk. A host that loses its disk or a file, or is installed anew after control, is a new host. Hashes are taken as free of collisions, and (I3) to (I6) as holding without exception, so each claim holds but for the chances that the design's theorems give for these events, where each refused echo, dealing or file counts as a try. Keys and files are those of covered keys, and Lemma 3 with claims 1 and 2 leaves out a committee that was marked on a dealer's word.

A place is *followed* while its host is clean and keeps its disk. A host is *idle* for a key if no head and no file of this key fails, and no record is due or closed. A wiped record counts as none.

## 2. Lemmas

**Lemma 1** (the word). At a followed place the word goes only from open to stored, from stored to marked, from any of these to closed, and from closed to wiped (step 8 may close a failing wiped head again, over an empty body). A stored or marked place is closed only when it is due, or else it is faulty. Secrets and share leave only a closed record, and a wiped record does not return. The order of a stored record is that of its committee.

*Proof.* After a failed write nothing leaves, or, in a wipe or a start, the head or file fails. The number, the flag, a head or a file serves again only once a start has read it well and written it again. Checks cover position and kind, and a file lies under its key, so bytes of another place fail. So each test reads what is on disk, and a start writes only the last head or the one before a failed write. Steps 2 to 6 test the word in the act that writes the head. Step 5 refuses a word other than open, and step 8 makes the place faulty. A wipe tests record and word, and touches only the space of its own head. Only a birth on a wiped head gives that space to a later record, which has written over this head before it shows a key. A birth draws new secrets, so it makes another place. A place stores in a run that it began on an approval, which wrote the hash of a description with the number in the head. $`\square`$

**Lemma 2** (nothing without a record). A followed place with no record has no secret on disk or in memory.

*Proof.* By (I1) and (I2) secrets stay in memory only in sessions. A closed place begins none, so after the first act of step 7, or after a crash, its memory stays empty. No session writes into a closed record, added parts lie in the body, the wipe covers all that a failed removal left, and the word wiped comes last. A body with no head counts as a record, and a start wipes what a cut birth left under a wiped head. $`\square`$

**Lemma 3** (what a file shows). When a valid file on a committee $`K`$ and a name $`R`$ first exists, each place of $`K`$ that is unexposed at that time has stored $`R`$.

*Proof.* The file is valid in the form of the key's design, so by (I5) a place $`m`$ that is unexposed at that time approved the report. By step 4 it formed the report from its own record, in a session that began when the word was stored or marked, after which the share is not written again. So it is a place of $`K`$ that has stored $`R`$, and it was marked. So it had accepted an echo on $`R`$ in the name of each other party of the description in its body, which is that of $`K`$ and lists no key twice. Number and note of this description stand in the head of each unexposed place that approved it. So these places take one kind of move, and $`R`$ is formed by a run of the design or comes from the one dealer. By (I4) an unexposed place sent that echo itself, and by step 3 it did so after the write of $`R`$, on the name in a body that read whole. $`\square`$

**Lemma 4** (the first file). If a generated key has a valid file, then at that time it has one on the committee whose key generation made it.

*Proof.* Take the file of this key that existed first, and $`m`$ as above. Had $`m`$ been born for a resharing, step 1 would have needed an earlier file. Had it been born for a dealer's key, its sharing would not descend from the key generation, against (I5). So $`m`$ was born for a key generation and stored the key from one, and by (I3) no other run makes this key at an unexposed place. $`\square`$

**Lemma 5** (idle hosts). Between two takes, no act makes the record of an unexposed place due.

*Proof.* A birth for a key needs a number above that of the held file, or no such file. Writing the hash only raises the order of a record. A store that writes a key into an empty head comes before each file of that key, by Lemmas 4 and 3, and by (I3) it never writes a covered key of a dealer. $`\square`$

## 3. The claims

*Claim 1.* Let $`K`$ have files on $`R`$ and, later, on $`R'`$. The place $`m'`$ that approved the second was unexposed when the first appeared, so by Lemma 3 it stored $`R`$. It also stored $`R'`$, and a place stores once. So $`R' = R`$, and both reports are formed from what one run wrote at the store.

*Claim 2.* A sound place is followed all its life, and is unexposed when the file first exists. By Lemma 3 it has stored $`R`$. By Lemma 1 it keeps its record until it is due, on a file of its key with an order above that of $`K`$, which its clean host has taken. If no such file exists, or no host has taken one while clean, this has not happened at any sound place. Its body reads whole, since steps 1 and 3 write each tested part once and (I2) touches none of them. With at most $`N - T^+`$ faulty places $`T^+`$ are left, and their shares are true by (I6).

*Claim 3.* Let host $`h`$ have taken a file $`F`$ of the key $`X`$, of number above 0, and finished steps 6 and 7. A crash leaves file and heads on disk, so a start at which none of them fails finds what was left to do. Then $`h`$ was idle, and the file that it holds has the order of $`F`$ or a higher one, since test and write are one act. Let $`p`$ be a place on $`h`$ as in the claim. If $`p`$ stores a share of $`X`$, its head names $`X`$. If it gets the value as a new place of a resharing, then by (I3) and step 2 its head names $`X`$, as it has since birth. The same holds for a dealer's key. If it gets the value in the key generation that made $`X`$, Lemmas 4 and 3 show that $`p`$ had stored $`X`$ when $`F`$ first existed. So any record of $`p`$ below $`F`$ is due or closed from the writing of $`F`$ on. There was none when $`h`$ was idle, and by Lemma 5 none is born later. Lemma 2 ends the proof.

A place of key generation can also have been sent values in a run whose key it did not store. By Lemmas 4 and 3 that key has no file while the place is unexposed.

*Claim 4.* The two orders differ, and only one committee of a key has number 0. Each unexposed place of the lower committee has stored a share by Lemma 3, or was born for a dealer's key. So its head names the key, and the proof of claim 3 applies.

*Claim 5.* Each valid file of a resharing carries the number of a place that stored at a clean host, by Lemma 3. So the new number is above those of all other files, each birth passes on its wiped position, and no file closes a new place. The old places keep true shares by claim 2, and step 2 asks them for no mark and no file. By (I7) all new places store, echo and mark, and $`T'^+`$ of them sign. Only a file of higher order can close a dealer meanwhile. Its number lies below the new one, and each such file raises the highest order taken, so claim 2 then speaks of that committee. $`\square`$

*Free and picked fields.* The proofs above let the adversary pick each word of an operator, so claims 1 to 4 bear all positions, numbers, valid files and repeats. They read the channel only through the bound $`f`$ on approved and dealt committees, the count of closes by hand and removals of files. A file of a key that is not covered, or under another design, reaches only records whose head names this key and design, and no unexposed dealer deals toward another design. Any dealer but that of a covered key may send anything, a covered key and the name of its sharing too. It reaches only places of descriptions that name its note, and by (I5) these get no file of a covered key. The dealer of a covered key deals its bytes once, so no session of another design holds this secret, which (I5) needs. The dealer's tests on the description, on confirmations and on words of birth keep its one dealing from a description that the places must refuse. A place that was given up or failed since its birth still spends it. A dealing waits for no approval, so these tests also guard the key. An approval serves the place whose head has its key and hash. A request for an echo, a report or a file picks a place, and all that leaves is formed from its record or is public. A place stores the hash of data that its key generation formed, that the dealer sent, or that an unexposed dealer held, by (I3). So each body that no such dealer filled names the data of its key. A false copy lies under its own hash, and sessions read the data with which the share was stored, as the theorems behind (I3) to (I7) take it. Table 3 serves the bound $`f`$, the premise on the dealer and claim 5.

**The rule across designs.** Steps 1 to 8 follow [the steps of that rule](adaptive-mobile.md#4-the-rule), with the key file as the only trigger, the key in the head from birth in place of a later binding, one name for each place, the word stored as the note that an echo may have left, and the end of step 7 as the erasure. They leave out four points that no claim here needs: a dealer's erasure of its run, the own echo before the mark, the operators' numbering and the optional receipt. The proof of Theorem 1 there reads three facts: places are separate, a place goes whole, and the reduction sees the step that ends it. For the printed games of the designs its reduction must also answer late echoes, marks after refusals and retries after a cut store, and this step is a sketch. Claim 3 gives what the step from a count to a rate needs: a file that reaches a host ends each life below it.

## 4. Ending a stalled move

Let a move to $`K'`$ stall after some places have stored. It can be ended without harm to claim 2 in two ways: $`T'^+`$ marked places sign the report under any coordinator, or the next move gets a file of higher order. The new places cannot end it by erasing.

**Proposition 6.** Let old places erase on a file for $`K'`$ whenever it comes, and let $`1 \le c \le \min(f', N' - T'^+)`$. Let $`T'^+ - c`$ sound places have sent all their messages in a session on the report that gives a signature, beside $`c`$ controlled ones, and let no third committee hold the key. Then a rule by which sound places of $`K'`$ erase until fewer than $`T'^+`$ hold, with no act at the old places, leaves no committee that can sign without controlled places.

*Proof.* The controlled places and the coordinator can finish the session alone. They hold the file back, which no sound place or operator can tell from a session that died. After the erasure they hand the file to the old hosts. $`\square`$

Ending the move by erasure therefore requires the old places first to bind themselves to ignore that file, which is what a move to a higher order does. Operators who hold the file back do the same, but no step tests them. In the search of section 5, a final log that decides between the file and a cancel keeps the key. In the same search, statements by which enough new places bar their own mark keep the key where a file needs $`T`$ approvals, and lose it at 2 of 4, where one unexposed approval is enough, as in (I5).<sup>[computed](../code/calc/security/key-files.py)</sup> Neither is part of the rule, and proofs for them are open.

## 5. A search, and what each part is for

[An exhaustive search](../code/calc/security/key-files.py) plays the rule against all orders of births, runs, stores, files, give-ups, faults and crashes. The adversary has the union of what the designs allow, including Gyre's silent newcomers and smaller key generations, and shares, echoes and signatures are taken as sound. The search finds no breach of claims 1 to 4, and no state in which fewer than $`T`$ sound places can deal.<sup>computed</sup> The cases run from 2 of 2 to 3 of 5, with up to four committees, two keys, a dealer, two runs on one committee, shared hosts, equal numbers, late births, a crash at each write, writes and reads that fail, added parts and faults up to both bounds, though not all of these in one case. Some cases play the question of (D2) as one act with true answers, and let a new committee die before it. Some lift the bound $`N - T`$, on which claims 1, 3 and 4 do not rest.

In each row of the following table one part of the rule is taken out, and the search then finds the schedule given, with the result shown.

| Part taken out | Schedule | Result |
|-|-|-|
| the mark; the echo after the write; the name in the echo; a report from new places only | a file exists while too few sound places hold one sharing | lost |
| a whole body at the mark, on the bytes that are used | a damaged page, or one bad read, passes the test of echoes | lost |
| storing once | a retry replaces a share that was echoed | lost |
| erasure only below the file, and only under its key; numbers as integers | an old file, a file of equal number or one of another key erases the newest sharing | lost |
| the hash in the order | two committees get one number, and both get files | two lines |
| one order for the whole key | orders compare siblings only, and one sibling has moved on | two lines |
| giving up only while open | all store, echoes are withheld, operators give up, the file comes later | lost |
| giving up by step 7 | keys go and the run lives on, and may store late | a live secret; frozen |
| the test of the word at the store | a store falls between closing and wiping | lost |
| the key in the record from birth | a file meets a place that was only named, or is still in its run | a live secret |
| an empty key until a key generation stores | the record names the key of a run that failed | a live secret |
| a file at birth; echoes from all places | the key moves while a place of its key generation is stalled, was left out or has stored another key | a live secret |
| one purpose for a place | a committee takes a resharing and then stores a generated key | a live secret |
| ending all runs of a place | a second key generation outlives the erasure, and may store | a live secret; two keys |
| the share before the head | a crash cuts the write, and the echo leaves after the start | lost |
| the word closed before any wiping; the repeat at a start | a crash between two writes | a live secret |
| finding places by the head; a missing head stands; files written whole | a damaged share is skipped, a body is forgotten, or a cut write loses the file | a live secret |
| the second write at a start, only of what reads well, and no use before it | a write that failed reads as done, the echo leaves and the power fails; or a passing fault becomes final | lost |
| added parts outside the test of a whole body, and inside the body | a registration breaks the check, or outlives the place | lost; a live secret |
| no act before the start has ended | a host retires, or takes an old file, before it has read its disk | lost; a live secret |
| heads read only at a start; a wipe of all space | a take misreads a head once, or a removal that failed reads as done | a live secret |
| space that belongs to one head | a closed head is removed, returns and wipes a later record | lost |
| no take and no birth on a bad file; its removal by hand | a host is born below the file that it lost, or takes no file again | a live secret |
| no begin at a closed place; a start ends all sessions | a run begins after the others were ended, or outlives a restart | a live secret |
| the test of the number at birth, also at an equal number; files from the operator | a slow host is born below a file that it was handed | a live secret |
| (I3) | dealers deal to places that were born for another key | a live secret |
| the lock, at birth, begin, mark or take | the other act falls between test and write | a live secret |
| the lock, at give up or retire | a store falls between test and write | lost |
| dealing with no mark; the order of acts in (D2), where the source's file is asked | one cheater withholds echoes, or old hosts leave with the only file | frozen |
| no count of claimed numbers, such as a variant of (D1) keeps | one operator claims numbers until step 2 refuses the next | frozen |
| the question of (D2): for each file, at births too, on whole records, with failing heads, anew; true answers | the late file of a target that has died closes the source | lost |
| true echoes and a named key at a dealing; a dealing at number 0 only | a dealer writes the marks | two names; a live secret; lost |
| early reads as faults; either bound | one fault too many | lost |

The search has no approvals, no writing of the hash, no public data, no clocks and no restored disk, so (D1) is not searched. All places of a committee have one purpose. Writes fail only for the word stored, a wipe (played as a crash), its last write and the removal of an added part. Under the whole rule the search has no space, no word wiped, no birth over a head and no cut birth or start, so these parts rest on the paper proof alone. Numbers rise by one or tie as committees are named, with births in any order after that. Places are controlled one at a time, no host is released, a damaged head is played only as closed by hand, and states are told apart by a hash of 63 bits.

## 6. What dropped rules give away

Table A gives what each dropped rule gives away, and [a toy](../code/calc/variants/key_files_toy.py) plays these attacks. In the toy, keys, signatures and the runs of a design are ideal, and shares are linear forms, so the rank of the view decides whether the key is exposed. A session shows what a weak design would show: the error in a false share at a listed place, and the share itself alongside false public data or among too few places. A dealing that is opened with other secrets gives junk and no refusal.

**Table A.** What a play gives with the rule of its row dropped. *Late* means that a secret outlived a higher file, at a host that had finished steps 6 and 7 on it with no failing head or file. A loss by a step that the rule refuses is not counted as a fault. Plays keep both bounds, and trusted fields are true, but for those with ‡: there a target dies, or operators or the dealer slip.<sup>[measured](../code/calc/variants/key_files_toy.py)</sup>

| Step | Rule dropped | Result |
|-|-|-|
| each † | the sender; the start; the count; the keys of the place | shown; lost; a stall; a stall |
| install, birth | the empty disk; in service; a wiped head; one that does not fail | lost |
| | number 0; a held file; a file that does not fail | no later birth; late; late |
| | the number above the file | late, after one failed read of the file |
| approval to take | the number of the head; its note ‡; its key; one description ‡; the own keys, with the KEM key swapped ‡ | lost; lost; late; shown; shown |
| | no key twice ‡; the same with the sender in echoes ‡; $`T \ge 1`$ ‡; $`T^+`$ formed ‡ | shown; lost; shown; shown |
| | the source's file is not taken ‡ | lost |
| other approvals | key and source ‡; the word, to give ‡; the domain; taking back a spent one ‡ | shown; shown; lost; shown |
| | key and hash for a message ‡; its word ‡; both with the keys of the place, in a race with a timer | a forgery |
| begin | the word, at both tests; stored or marked; an approval; one of this place ‡ | late; two names, where a report takes the name that its session read at the begin; shown; shown |
| | the kind, with the key at the store; (I3) | late |
| | the design ‡; a higher number; less than $`2^{32}`$ | old shares stay; the new ones go; no later birth |
| | a whole body; the design's number of places in a session | shown |
| | an approval for a message; one of this place | a forgery |
| dealing | the note; hash and index; the end of the channel | lost; lost; shown |
| public data | the test in a move; (I3) on them ‡; the formed hash ‡; the hash in the body at a rewrite | shown; shown; a stall; false copies fill the disk |
| | a lost copy at a rewrite; no record at a removal; no failing head | a stall |
| store, echo | the own session; open; the key ‡; the word at the echo; the name from the body; a whole body | late; lost; a false key; lost; lost; lost |
| mark | stored; a whole body; each of six tests on echoes; the design, at a dealer's word ‡; the noted dealer; its signature | late; lost; lost; lost; lost; a file with no word of the dealer |
| report, added part, give up | the mark; formed; the own share; the added space; open | lost |
| | further fields from the store | two reports |
| take | valid; the key in the report; the design; the signed number; the signed hash; this key; below | lost |
| | only a higher file; no hash; the hash in the order; number 0 | late; late, after one failed read of the file; two lines; a stall |
| step 7, start | the test of each part; the wipe under wiped heads | lost, and a secret under wiped; a secret of a cut birth under wiped |
| tell ‡ | the state of number and list | lost |
| by hand | no record; a failing head; a failing file; one committee at the end of a key ‡ | lost; lost; late; lost |
| Table 2 | the check of the number; that of the secrets of an open place; that of a head; its position; a valid file; the second write of heads, number and flag | lost |
| | the list; the key of a file; step 6 again | late |
| | the position of a part; the hash in the body ‡; the hash of the copy | shown |
| dealer | all words; their content; once; the ledger; in any design; once with both tests on number 0 | late; late; two lines; the same; the same, and an application erases one; lost |
| dealer ‡ | the design; number 0; the note; $`T^+ \le N`$ | the places refuse, and the one dealing is spent, as a lost one is |
| | no key twice; $`T \ge 1`$; all confirm | shown, after one read |
| (D6) ‡ | own keys; all confirm; the operator of the party; named and not told; one description for a key of a place | shown |
| (D1) | not ahead; not more than a day behind; above approved; above each of them, beside one that is ahead ‡; the ledger; a valid file for a slip; of this key; ahead of the clock | a stalled target stays |
| (D2) | a key in the list; its entry from a head | false files fill the disk; the file is not handed on, and old secrets stay |
| (D2) ‡ | the question; also at a birth; the signed number; anew; each party once; its operator; the list; key and name; the hash, beside a false dealer and a read; the held file from tell, also at a close; tell at this time; the keys of the party; these and the hash, beside a false dealer | lost |
| (D4) | the question before a close; answers on one name, beside a read place on another sharing; on the committee of the last birth; births in the ledger; the signed number of the held file; the key of this place; entries under the hash of keys; the committee that is to end ‡ | lost |
| (D5), outsider | the own key; the first file; answers for all; their list; also where the own place has only stored; no key from a file; the file | a false key; a key that cannot move; lost; lost; lost; a false key; a false file or list |

In the plays on approved numbers no dealer cheats, and the target that stays is not ahead of the clock. A target that a slip has put ahead stays under all rules, as does one alongside a cheater who deals twice within a day with other honest dealers, as stated in [the price](../specs/key-files.md#6-the-price). Not every rule has its own entry in Table A, since some lie outside the plays. Of the others without one, most are covered by a second test, the search of section 5 needs some where dealers hear nothing from new places, and the lemmas use those on hosts, except the test on due records and the count of runs, which are guards.

## 7. What Lean covers

[A state machine](../lean/Reshare/Statement/KeyFiles.lean) with any number of hosts, committees and keys has a move for every act of steps 1 to 8 except granting and withdrawing approvals. Other moves represent crashes, and faults of places, heads, files and disks. In this model a file needs one marked place that is not exposed, and a dealing one dealer that is not exposed; a bound exists only for committees that generate the key or to which an unexposed place has dealt it. The [Lean development](../lean/Reshare/Main.lean) contains proofs of claim 1 for sharings (with one report built in for each), of claim 2, of claims 3 and 4 whenever the host is idle, and of the fact that a host can finish step 7 with no message. It also proves the core of claim 5: a run of moves by sound places, uninterrupted by any move of the adversary, can reach the new file. A withheld file that closes a dealer, a retry on open places and the step to a number above all files have proofs on paper but not in Lean. Claim 3 is proved for places whose committee serves the key, which leaves the first half of (I3) to an argument on paper. For the other parts of (I1) to (I6), which are rules or premises of the machine, no reduction is given. Beyond these, the machine assumes that the order extends that of numbers, that a covered key is generated once, places that were read included (which goes beyond what (I3) gives), and that the adversary's keys live on committees reserved for them. Committees, purposes and order are fixed data shared by all hosts. Approvals are always available, and a place's memory consists of one bit. In consequence, the machine does not model the writing of the hash in step 2, cut or failed writes, reads that pass later (a failed head never recovers, and its place is faulty), the second write at a start, space and the word wiped, added parts, the refusals on a failing file, restored disks, a dealer's key, the test on the source's file, designs, public data, an operator's channel, the ledgers and tests of Table 3, the tests of Table 1 on approvals and descriptions, or the checks on position, kind and key of what is on disk. There are [witness runs](../lean/Reshare/Witness/KeyFiles.lean) of a key generation, a move to the erasure and a tie of numbers, and controls fail with one part of the rule removed.
