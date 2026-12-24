# Enrolled pads: the board as one state machine

What follows is the rule set of the board for [resharing by enrolled pads](enrolled-pads.md), cast as one state machine. It addresses how every reader of the board arrives at the same output, how old places approve, deal and erase, how candidates claim or leave and become holders, when the board writes its closing mark, and what the board keeps. These rules underlie the main file, [its commitments](enrolled-pads-commitments.md), [its signers](enrolled-pads-signers.md), [the lower bound on enrolment](lower-bounds/enrolment.md) and [the specification](../specs/enrolled-pads.md). Sections 5 and 6 of the main file are best read beforehand. The properties are supported by sketched arguments. An exhaustive search (section 8) checks the rules, but just at sizes from 2 of 3 to 3 of 5, and no proof spans all sizes.

## 1. The problem and the idea

Any $`T`$ valid deals toward one committee constitute a true sharing of the key. This leaves undecided which $`T`$ deals count in three cases: posts that arrive late, twice or not at all; a second committee named by the application; and a restart of a party. One could let a deal reach the board before the posts it depends on and wait there. Each such wait then has to be governed by two rules, a tie rule and a rule for what its maker must repeat, and wherever these rules leave a gap, [attacks](enrolled-pads.md#12-open) become possible.

In this machine nothing waits on the board. An honest party holds back each post until all that the post depends on has become final. The old parties approve the new committee first, and do not deal until $`T`$ approvals are final. A reader either takes each item straight away or skips it. Ties between events cannot arise this way, and an honest deal counts at its first copy.

Take 2 of 3, with place 3 corrupt. The application names a committee $`X`$ under order number 1, places 1 and 3 approve it, and place 1 deals on it, but the deal is slow. The application then names $`Y`$ under order number 2, and places 2 and 3 approve it. From here on $`X`$ cannot become the output. Place 1 repeats its deal on $`X`$ until the board holds it, and then deals on $`Y`$ with a pointer to it. Place 2 deals on $`Y`$, and these two deals on $`Y`$ are the output.

## 2. The board and the premises

A *naming*, as in section 5 of the main file, describes a new committee by the hash of the old committee $`K`$, the name of the source sharing, an order number $`o`$, the threshold $`T'`$ and an *entry* for every new place. An entry either is the hash of an enrolment, or carries a [*lasting key*](enrolled-pads-commitments.md#2-a-party-with-no-pad), or is empty. Lasting keys are long-term keys: an ML-KEM key plus a signing key, both of which outlive the place. The first kind of entry is the only one that waits for a post.

The hash of a committee covers its threshold, its keys and the hash of the naming that made it. A naming holds the name of its source, so no two committees in the life of a key share a hash, also when they list the same lasting keys. Marks, enrolments and lists of claims find their committee by this hash. The committee of a first record has no naming, and it serves one key. In [the specified form](../specs/enrolled-pads.md) an enrolment and a candidate's state hold the name of the source in place of this hash. A committee holds one source, and its name fixes $`K`$, so the rules below read the same with that name. In a form with marks a candidate also stores the hash of $`K`$.

The board is a list of *items*. An item is the bytes of one post, from anyone, or a *closing mark*, which the board writes when it drops the items of a finished resharing (section 6). A prefix of the list is *final* if it never changes again. The *view* of a party is a final prefix, less what section 6 lets the board leave out. It may be old, and after a restart it may be older than the one that the party read before. Honest parties act only on their views.

- **Order.** Of two final prefixes, one extends the other.

  Order is a premise on the board; what can fail if final prefixes part is set out under Forks in Section 11.

- **Fairness.** A post that an honest party keeps repeating becomes final, and the view of an honest party grows to hold each final item that the board keeps. There is no bound on the delay.
- **Keeping.** The board keeps what section 6 lists.
- **The mark.** Only the board writes a closing mark, and readers can tell it from a post with the same bytes. It writes at most one for $`K`$, when section 6 allows it, with the name of the final output that it has read on the record that it keeps.
- **Places.** Fewer than $`T`$ old places are corrupt or have been read, and the honest ones hold shares of one source. $`K`$ is the committee of the first record or of a final output. A place that is read runs on as an honest one, but its reader can sign for it (section 11).

  A place that is read counts as faulty for progress (property 3); section 11 gives the limits that follow.

- **Storage.** A party's state is stored whole in one write, survives a crash and never rolls back. One process runs each place, and one makes the claims under each lasting key.
- **Cryptography.** Signatures are not forged, not even as a second signature on a signed post, and hashes do not collide. Verify and the test of Name are functions of their inputs.

Agreement among readers uses only Order, Keeping, the mark and Cryptography, so it holds beside any number of corrupt parties. Fairness is used only where something must happen at last (properties 3, 6 and 8 of section 7).

Tables A to C are [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) for complaints and lasting keys, the mark, and the forms of section 9. Steps and fields not in these tables are read as in the *base* (Tables 1 to 3 below, together with section 5 of the main file), with the tests of form in [the specification](../specs/enrolled-pads.md) and the hash of a committee as above. Beyond that, the form of a key settles how namings are approved, whether shares take a degree other than $`T`$, and whether the board writes marks. The one-post form has no degree other than $`T`$. The first record fixes the form. Holders look it up in their store, and other parties learn it from their application. Items that fail a test are skipped unless Table 1 assigns them a slot. A party that refuses is left as it was and may be shown any other view.

## 3. The posts

| Kind | Signer | What it holds | What tells it from others |
|-|-|-|-|
| enrolment | a candidate | the hash of $`K`$, form and code, order numbers, keys, ciphertexts and roots | the hash of its bytes |
| approval | old place $`j`$ | $`j`$ and the naming in full | $`j`$ and the hash of the naming |
| deal | old place $`j`$ | a signed *header* (source, hash of the naming, $`j`$, a *pointer* to its last deal or none, the hashes of its complaints, $`O_j`$, the hash of the rest), then the rest (offsets, roots and proof) | the hash of the header |
| complaint | a place of $`K`$ that was [served with no pad](enrolled-pads-commitments.md#2-a-party-with-no-pad) | the hash of $`K`$, its place, the shown keys, and the deal that it accuses | the hash of its bytes |
| greeting | a new party | the hash of the new committee, the name of the output, and ciphertexts for pairwise keys | the signer and the name |
| closing mark | no party: the board writes it | the hash of $`K`$ and the name of the output | the hash of $`K`$ |

The [signers](enrolled-pads-signers.md) add two kinds, a post of the first record and a seed statement. The reader takes neither, and each belongs to the committee whose hash it holds.

A place signs with the signing key of its entry, which is the key that signed its enrolment or the signing part of its lasting key. One key may thus sit in two committees, so each post states under its signature the committee or source for which it is made.

A copy of a post is *authentic* if its signature holds and, for a deal, the rest has the hash that the header states. A mark is authentic if the board wrote it. Anyone can repeat a post, put a true body under a junk signature or a true header before a false rest, and post the bytes of a mark. An approval holds one signature and $`N'`$ hashes, and each lasting key that it carries comes with its signature.

An item is *well formed* if it is the one encoding of an item of its kind: the kind, each length, each count and each flag lie in range, and no byte is left over. For a deal this test reads only the header, which must also name a place of $`K`$ and hold a pointer that is empty or one hash. The tests on the size of $`O_j`$ and on the rest belong to Verify.

## 4. The reader

A reader runs on $`K`$, the record of the source (with the headers of the deals that made it) and a view. The record must fit its own name, $`K`$ and $`T`$, with each count at most 1,024, so that one name has one body. If the record does not fit or is gone, the reader takes no item but the mark, for which it needs only the hash of $`K`$, and the posts of a key generation below. Its state has seven parts, all empty at the start:

1. the enrolments and complaints that it keeps;
2. for each naming, the places whose approvals it has taken;
3. the list of *approved* namings, of which the last is *live*;
4. the *slots* used, one for each old place and order number, and one for each old place and deal that it may accuse;
5. the *standing* deals, with what Verify returned;
6. the output;
7. the mark.

It reads the items in order. It takes any item that is well formed, authentic and passes its row of Table 1. Beyond these, it takes each post of $`y`$ and each word *stored* or *dropped* of a key generation that states $`K`$ and is signed by a place of $`K`$, even while no record stands yet ([Table A of the main file](enrolled-pads.md#5-the-protocol), row *end*). They leave all seven parts unchanged. After the output the mark is the one item it still takes, and after the mark it takes none. Anything else is skipped and changes nothing.

**Table 1.** The step of the reader for one item. An item that fails a test of the middle column uses no slot.

| Item | It is taken if | Then |
|-|-|-|
| enrolment | it states $`K`$ and is new | it is kept |
| complaint of $`j`$ | it states $`K`$ and carries a deal that made the source, and the slot of $`j`$ and this deal is free | the slot is used; it is kept if it passes its test on that deal |
| approval of $`n`$ by $`j`$ | $`n`$ states $`K`$ and this source; its order number is above that of the live naming; each post that it names is kept already; it passes the test of Name; $`j`$ has not been counted for $`n`$ | $`j`$ is counted for $`n`$, and at $`T`$ places $`n`$ is approved and becomes live |
| deal of $`j`$ on $`n`$ | its header is well formed and states this source; $`n`$ is approved; $`O_j`$ is given by as many flags as $`n`$ has entries; the slot of $`j`$ and the order number of $`n`$ is free; the pointer is empty or names a standing deal of $`j`$ under a lower order number; each complaint that it names is kept already | the slot is used; the deal stands if it passes Verify; if $`n`$ is live and now has $`T`$ standing deals, $`n`$ *ends* |
| closing mark | it states $`K`$ | the reader forgets parts 1 to 6 and keeps the mark, so each later item is skipped |

When $`n`$ ends, the output is $`n`$ with the set $`S`$ of these $`T`$ deals, listed by rising point, and the record that section 5 of the main file makes from them. The name of the record hashes its body and the headers of $`S`$. The reader reports the output or none, the approved namings and the standing deals. After the mark it reports only the mark. A reader may stop at the output, since it has then read a shorter view.

**Slots.** A signed header that is out of form, states another source or has a wrong count of flags is skipped and leaves its slot free. So is a deal whose pointer names a deal of another dealer, a deal under no lower order number, or a deal that does not stand. The same holds for a deal that names a complaint which the reader does not keep, also one that is posted but failed its test or found its slot used. A deal that passes these tests and then fails Verify uses its slot. All readers must draw this line at one place. Otherwise a corrupt dealer posts such a header before a valid deal, and two readers take different sets $`S`$.

**First copies.** A post counts at its first copy that meets its row. Earlier copies leave no trace, so a junk copy or an early copy blocks nothing, and later copies are skipped.

**Ties.** There are none to break. An item approves at most one naming or lets at most one deal stand, a naming ends only at one of its deals, and approved namings have rising order numbers, so that each order number has at most one.

**Dropped namings.** A naming is *dropped* once another of the same or a higher order number is approved. Deals on an approved naming that was dropped still stand, since a later deal may point to them. A reader may put off their verification until a pointer asks for it, with the same result.

A dropped naming still bears on secrecy; the condition it must meet is given under Limits (Section 11).

**The same rule in closed form.** Let $`c(j, n)`$ be the first authentic approval of $`n`$ by $`j`$ after all posts of $`n`$, and $`a(n)`$ the $`T`$-th smallest $`c(j, n)`$ for a naming that passes its test. Then $`n`$ is approved at $`a(n)`$ unless another naming $`n'`$ of the same or a higher order number has $`a(n') \lt a(n)`$.

Take a deal on an approved naming $`n`$ whose header passes the tests on form, source and flags, and whose pointer is empty or names a deal of the same dealer under a lower order number. It is read at its first authentic copy after $`a(n)`$, the item where its last deal stands and the items at which its complaints are kept. It stands there if it is valid and is the first read for its slot. Let $`e(n)`$ be the $`T`$-th item at which a deal on $`n`$ stands. The output is the naming with the least $`e(n)`$ among those that were not dropped before $`e(n)`$.

## 5. The parties

Each step reads the party's view, writes the new state in one write, and only then lets a post leave. A crash returns the party to its stored state. A party that can take no step waits. An old place or a candidate runs the reader on the hash of $`K`$ that it has stored, and an old place also on its stored source, never on those that the board offers. Otherwise a made-up committee with an output or a mark of its own would make it erase.

**An old place** stores its keys, its share with the secrets of its own roots, the hash of $`K`$, the name of its source, its complaints, its last approved naming in full, and its *note*. The note holds the source, the order number and naming of its last deal, that deal's pointer and the hash of its header. In the forms where one statement admits [several proofs](enrolled-pads-commitments.md#3-the-note-of-a-deal) it holds the whole deal. Whether the last deal stands is read from the view, and is not stored.

**Table 2.** The steps of an old place.

| Step | It waits for | It stores | It posts |
|-|-|-|-|
| complain | no output or mark; the reader does not yet keep a complaint that the place stored at its claim | nothing | this complaint |
| approve $`n`$ | the word of the application; no output or mark; the reader would take this approval now; an order number above that of its last approval | $`n`$ | the approval |
| deal | no output or mark; a live naming $`n`$ whose order number is above the note's; its last deal stands; the reader keeps its complaints; $`\lvert O_j \rvert \lt T'`$ | the note, whose pointer names the last deal | the deal on $`n`$ |
| repeat | no output or mark; the reader would still take its approval, or its last deal does not stand | nothing | the same post, made again with the naming, source and pointer of the stored state and never those of the board; a deal is held back unless it has the stored hash |
| erase | the output, or the mark | nothing is left | nothing |

A place deals on the live naming whether or not it approved it. Fewer than $`T`$ places are corrupt or read, so the application approved this naming at some honest place, and the premise of Theorem 2 on committees is a premise on such approvals. A place may hold back its deal while its own last approval has a higher order number, at the cost of property 3(i) below. A note of the last deal is enough, since order numbers rise and each earlier deal already stands.

**A candidate** stores its keys, the encapsulated keys and its post. It need not repeat the post, since a post that never becomes final is never named. **A holder** is what a claim makes of it: an old place of the next resharing, with the output as its source and an empty note, which follows Table 2 from then on.

**Table 3.** The steps of a candidate and of a new holder. A naming *lists* a candidate if it names a post with the body and signing key of the candidate's own post (before the output, any post under this key), and it lists a lasting key if it carries this key.

| Step | It waits for | It stores | It posts |
|-|-|-|-|
| enrol | $`K`$ is the committee of the first record or of a final output | the candidate's state | the enrolment |
| claim | no mark; an output whose naming lists the candidate | the holder's state, in place of the candidate's | nothing |
| claim under a lasting key | the word of the application on $`K`$; $`K`$ is not in its list of claims; no mark; an output whose naming lists the lasting key | the holder's state with a fresh seed and the lasting key as the place's keys, and the hash of $`K`$ in the list | nothing |
| leave | an output whose naming does not list the candidate; or a live naming that does not list it, with no order number of its post above the live one's; or the mark | nothing is left | nothing |
| greet | the holder's state is stored | nothing | the greeting, until it is final, with [coins from the holder's seed](enrolled-pads-signers.md#13-pairwise-keys-from-posted-ciphertexts), so that a repeat holds the same ciphertexts |

Every other result (no output yet, a refused record, a missing item) leaves the candidate as it was. A reader that reports the mark reports no output, so no view allows both a claim and a leaving. A claim builds the record from the deals, and never takes it as given. The holder keeps the place's keys, the pair secrets of the output's order number and a seed for its own trees. It also stores its complaints in full, so that it repeats them from its stored state. If a candidate derives its coins of encapsulation from a seed, the claim erases that seed, and nothing that the holder keeps may give it back.

For a party served under a lasting key, no candidate's state exists for this claim to consume. To make up for this, it keeps a *list of claims* alongside this key for the life of the key, and erasing a place touches neither. Were the list missing, the party could deal, erase, restart on an older view and claim again. Its empty note would then let through another first deal, one that opens its trees a third time. On messages the outcome, after up to three further claims, is a sum on the key, which all rules refuse.<sup>[computed](../code/calc/variants/enrol_forms_inputs.py)</sup> A lasting key serving a place of a first committee also puts this committee into the list, under a word of its own. Otherwise the dealer of some other key could deal to this committee, whose hash matches, and deals on its known shares would meet the pads of the true ones. Where no place is corrupt and both dealers have the application's word, this gives a sum on the key, and all rules refuse it.<sup>[computed](../code/calc/variants/enrol_forms_inputs.py)</sup>

Such a party may also hold an enrolment for $`K`$ that came late or is spent. The candidate and the lasting key then follow their own rows, each with a state of its own. If a naming that carries the key also listed the candidate, the party could claim by both rows, or its candidate could not leave and would keep the pads of a dropped naming.

**Table A.** Complaints and lasting keys. [Table A on commitments](enrolled-pads-commitments.md#2-a-party-with-no-pad) holds the tests on keys and pieces.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step of a party | view | trusted | a final prefix, read on the hash of $`K`$ and the source of its own state |
| reader, a complaint | hash of $`K`$ | formed | equal to its own |
| | place | picked | a place of $`K`$ whose entry in the record lists sealed roots; its signing key tests the signature on kind, $`K`$, place, positions, keys and the hash of all bytes of the carried deal |
| | carried deal | picked | its header is one of those that made the source, and its rest has the hash that this header states |
| | positions, keys | tested | the slot is used first, and the complaint is kept if all are good |
| reader, a deal | hashes of complaints | picked | each is kept already, or the deal is skipped |
| first record, under a lasting key | dealer, or run of key generation, and committee | trusted | the word of the application |
| | share, secret, name, record | as the base | the committee is not in the list under the word for first records, and enters it in the write that stores the share; it stays there after a failed hand-over, so a new dealing lists other keys |
| claim under a lasting key | hash of $`K`$, form, code | trusted | the word of the application; not in the list |
| | description of $`K`$, record of the source | tested | the description has this hash, and the record fits its name, $`K`$ and $`T`$; a false record finds no approved naming |
| | none | formed | its entry, the output and the hash of the new committee, which covers the naming; a seed from fresh bytes; holder, signed complaints and the entry in the list are one write |
| complain | none | formed | the stored bytes with their signature, until the reader keeps them |
| deal | none | formed | it waits until its complaints are kept, and names them only where the pointer is empty |
| erase a place | none | formed | all of the place goes, the secret of a first tree too; the lasting key and its list stay |
| restart | state of each place; key with its list | trusted | one process makes all claims under the key |

*Free fields.* There are none. The game gives the word on $`K`$ to the adversary, and form and code only for a committee that it made up. A party refuses a code outside the bounds of section 4 of the main file and of [section 2 on commitments](enrolled-pads-commitments.md#2-a-party-with-no-pad). A claim from a committee that it made up gives a place whose share it names, as Theorem 2 allows, and whose labels name another source.

## 6. What the board keeps

An item *belongs to* the committee or source that it states. An enrolment, complaint or greeting belongs to $`K`$ if it holds the hash of $`K`$, and an approval or deal if it states the source that $`K`$ holds. The signer plays no part. Otherwise a key that sits in $`K`$ and in the next committee would lose its posts for the next one when the board drops those for $`K`$. The time plays no part either. Posts of $`y`$ and the words of a key generation belong to the $`K`$ that they state. The board refuses none, and keeps them in their order with the other items of $`K`$, also if the run is dropped. Apart from these, no honest party posts for a committee or source before the first record or a final output has made it, and a board may refuse such a post. A board that takes it may leave the item out only once no output can make what it states.

The board keeps the description of $`K`$ (all that its hash covers), the record of the source, and the items that belong to $`K`$ up to the one at which the output ends, in their order. Of these it may leave out the items that the reader on $`K`$ skips, greetings apart, and no others. An approval that carries no deal can decide the output, and so can the order of two items.

It keeps them until the next resharing, from the new sharing, has its own final output. Then it may add the closing mark to the list, where it stays for good. Once the mark is final, the board may remove the earlier items that belong to $`K`$. It removes all of them in one step, also those that came after the output, or none. Order speaks of the whole list, with the mark as one more item. So a view holds all kept items of $`K`$ as far as it reaches, or none before the mark.

A new place can claim until the next output, which needs a deal from an honest place that was not read. If the mark could follow the greetings of all new places, the reader of a late place would sign its greeting, and the place would then leave with no share. The wait costs nothing in the worst case, since one corrupt party could hold back its greeting for the whole term.

The record of the output stays until the items of the new committee, its greetings among them, are dropped in turn. Four things stay with the record: the description of $`K`$, the $`T`$ signed headers of $`S`$, the naming, and the enrolments that it names, which tie the keys of the new places to the naming. They stay beside the list, and the reader on $`K`$ does not take them as items.

The headers let a later reader take $`S`$ and each $`O_j`$ from signed data. They do not show that the naming ended before it was dropped, so no party claims or erases on headers alone. A reader that starts after a mark takes the name of its source from $`T'`$ approvals by places of the new committee or from the mark, and so relies on the premise on places or on the board's own reading. To have Theorem 1(a) beside any number of corrupt parties, it must read from the first record or hold a name that it made itself.

**Why the board writes the mark.** Old places erase and candidates leave on the mark, so a mark from anyone would destroy the key. The mark says that the items may be gone, which only the board knows, and it comes a term after the output, when the old places have erased their signing keys. Signatures that $`T`$ old places make before they erase could vouch for the name of the output, with a third post from each. They could not vouch for the drop, and the board would still have to remove the items in one step.

The mark is therefore a premise on the board; what a false mark does is told under Limits.

On a chain, the mark is an entry created by the chain's rules themselves, which no transaction can create. These rules run the reader; without doing so they could not know what may be dropped. Since a board that merely orders posts cannot write a mark, it drops nothing, and its readers take no mark.

Parties cannot keep the items in place of the board; why, and why signatures of $`T`$ old places on the name of the output do not help, is told under Limits in Section 11.

**Table B.** The board, the mark, and readers that come late.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| board, take a first record | form, code, description of $`K`$ | trusted | the word of the application |
| | record | tested | it fits its name, $`K`$ and $`T`$, and this name comes with the word or under the keys of $`T`$ places of $`K`$; until it holds one, the board leaves out nothing that states $`K`$ or a source that it does not know |
| board, take a post | bytes | free | it belongs to the committee or source that it states; it is left out only if the reader on $`K`$ skips it, and not while an output can still make what it states; greetings stay |
| board, write the mark for $`K`$ | none | formed | its reader on $`K`$ and the kept record gives an output, and its reader on this output gives a final output; no mark for $`K`$ stands yet |
| board, drop | none | formed | the mark is final; all earlier items that belong to $`K`$, in one step; record, description, headers, naming and named enrolments stay until the next drop |
| reader, a mark | who wrote it | trusted | the board, in a form with marks; a post with these bytes is skipped |
| | hash of $`K`$ | formed | equal to its own; no later item is taken |
| erase, leave | none | formed | the reader on its stored $`K`$ reports the mark |
| start after the mark for $`K`$ | form, code, and the hash of $`K`$ or of the new committee | trusted | the word of the application |
| | name of the output | trusted; tested | the mark that states $`K`$; or $`T'`$ approvals (in the forms of section 9 the item of a block, or signed headers with their namings) whose namings state the new committee and one source, under the keys of a description that has its hash |
| | record, headers, naming, enrolments | tested | record and headers hash to the name, each header names this naming, and each enrolment has the hash of its entry; the new committee is formed from these, fits the record and has the hash that the word names, if it names one; no claim and no erasure follow from them |

*Free fields.* Skipped posts change no reader (property 1), and they cost the board room only until it leaves them out.

## 7. The properties

Each property has an argument, and section 8 lists rules whose change breaks it. Of the work in property 9, the search of that section counts only the runs of Verify. In Lemma 1, property 3 and the first part of property 6, an honest place is one that has not been read.

**Lemma 1 (an honest deal stands at once).**<sup>sketch</sup> Until the output, the first authentic copy of an honest deal in a final prefix stands. *Argument.* Its naming, its last deal and its complaints were taken in the dealer's view before the deal left, so by Order they come before each final copy of it. Its slot is free, since only the dealer signs headers and by its note it signs one for each order number. An honest deal is well formed and passes Verify.

Lemma 1 does not hold for a place that has been read; section 11 gives the reason.

**Lemma 2 (the mark changes no output).**<sup>sketch</sup> A view reads as a final prefix of the whole list, or it reports only the mark. In the second case the output is final and has the name in the mark, and the next output is final too.

*Argument.* Each item that the reader on $`K`$ takes belongs to $`K`$, and no other committee has the hash of $`K`$, so the drop and the mark of another committee do not touch it. A view with all kept items and no mark reads as the whole prefix, since skipped items change nothing. A view with none of them and no mark reads as the empty prefix. At the mark the reader forgets its state, so its report does not depend on what was dropped, and it takes no later item. The rest is the premise on the mark.

**1. Agreement.**<sup>sketch</sup> Beside any number of corrupt parties, readers of one prefix that run on one $`K`$, record, form and code take one output, and a longer prefix keeps it or holds the mark, which has its name if the board's own reader runs on these too. *Argument.* On one form and code, each step of Table 1 is a function of the state and the item, and the first state is a function of $`K`$ and the name of the source. After the output each item but the mark is skipped. Skipped items change nothing, so the kept items give the same output as the whole prefix. For the record that the board keeps, the mark holds the name of this output.

**2. One output per source.**<sup>sketch</sup> All honest claims, leavings and erasures act on one output. *Argument.* Each reads a view for its own stored $`K`$, and by Lemma 2 this view reads as a final prefix or reports the mark. By Order the shorter of two prefixes is a prefix of the longer, and agreement applies. A reader of a false record finds no approved naming, since honest places approve only for their own source and fewer than $`T`$ are corrupt or read. This holds for the board too, so the mark names the same output, and it allows no claim.

**3. Progress.**<sup>sketch</sup> Let $`T`$ honest old places keep running, and let the application name finitely often. (i) If, at each of these places, fewer than $`T'`$ entries of the last approved naming are empty or name a post that fails there, an output ends. (ii) If these places have approved one naming $`Z`$ with this bound, and no honest place approves another of the same or a higher order number, an output ends, on $`Z`$ or on a lower naming. No new party and no other old place has to act.

*Argument.* Each approved naming has an honest approval, so a last one exists. Call it $`L`$, and suppose that no output ends before it. The last deal of each of the $`T`$ places lies on an approved naming and is repeated, so it stands by Lemma 1. It lies on $`L`$ itself or under a lower order number, and then the place deals on $`L`$, once the complaints that it repeats are kept. So $`T`$ deals stand on $`L`$. For (ii), the $`T`$ approvals of $`Z`$ left after its posts were final, and no naming that would make the reader skip them is ever approved. So $`Z`$ is approved and is the last, unless an output came first.

The condition that the application names finitely often is needed; the reason is given under Limits (Section 11).

**4. No revival.**<sup>sketch</sup> A dropped naming is never the output. *Argument.* Only the live naming ends, and the order numbers of approved namings rise. This is what lets a candidate leave before the output. Old posts that come again once the board has removed them follow the mark, and are skipped.

**5. One claim per place.**<sup>sketch</sup> *Argument.* An entry lists a candidate or a lasting key, so one row of Table 3 serves it. The one write of a claim removes the candidate's state, or enters $`K`$ in the list of claims, and a holder has no step of claiming. A crash before it leaves no trace, and the claim is made again from the same output. A second claim after it would be harmful even on this output, since it would make a holder with an empty note, which is a rollback.

**6. No honest party is out for good.**<sup>sketch</sup> Until the output, an honest old place can always bring its last deal to stand, and can then deal on the next live naming with $`\lvert O_j \rvert \lt T'`$. An honest party that the output lists can claim until the next resharing has ended, under a lasting key once it has the word of the application on $`K`$. *Argument.* The first part is Lemma 1, and the repeat reads only stored state and kept items. For the second part, the board keeps the items, and writes no mark, until the next output. A list of claims holds the hash of $`K`$ only after a claim from $`K`$, and a lasting key lives until then by the word on [a change of key](enrolled-pads-commitments.md#2-a-party-with-no-pad).

A listed candidate that is asleep for all of its committee's term is left with nothing to claim.

**7. No erasure of what a claim still reads.**<sup>sketch</sup> If an honest old place has erased, the output is final. Until the next output, each honest party that it lists holds its share or can still claim it as in property 6. *Argument.* Erasure waits for the output or for the mark, which follows it. A candidate leaves early only if each naming that could list it is dropped or will be skipped, and property 4 applies. By Lemma 2 a listed candidate meets the mark only after the next output, and a holder meets the mark of its own committee only after the output of that committee. The rest is property 6.

**8. No pads are left.**<sup>sketch</sup> Honest deals under one order number go to one naming. Once the output is final and each honest candidate and old place has woken, no honest party holds a pad for an honest deal outside the output's naming, and once the holders have woken after the next resharing none holds a pad of this resharing at all.

*Argument.* By Lemma 2 honest places deal only on namings that are approved in the whole list. A holder keeps the secrets of one order number, which has one approved naming. Each other candidate leaves, on the output or on the mark, which stays for good, also if its party is named under a lasting key. An old place, whose key opens the pads of its deals, erases in the same way, and so does a holder when the next resharing has ended. A lasting key is not covered, since it opens the pads that were sealed under it for as long as it lives.

**9. One statement, and bounded work.**<sup>sketch</sup> An honest place signs one deal for each order number, leaves the pointer empty in its first deal only, and points to each of its deals at most once, which is what the count of openings in Theorem 2 needs. A reader checks at most one signature per item, apart from those in the test of Name, runs Verify at most $`N`$ times per approved naming, and tests at most $`N`$ complaints for each deal that made the source. *Argument.* The note is stored before the deal leaves, and a repeat reads it. Slots bound the tests, and corrupt places alone approve nothing.

These bounds exceed the $`T`$ deals of the output, as set out under Limits (reading costs).

## 8. What changed rules break

[A search](../code/calc/variants/enrol_board.py) replaces cryptography by two flags on each item (authentic, valid) and visits every state that a small model can reach.

Safety is checked at each state and step. Progress is checked at each state *at rest*, where no honest step is due. Every step but a crash moves a party or the board forward, so a fair run with finitely many crashes ends at rest. The key counts as lost where too few honest places hold a share or can claim it.

The checks of Lemma 1 and of progress fail when two consecutive resharings have a committee at 3 of 4 between them, with one place corrupt and one read, for the reason given under Reads in [section 11](#11-limits).<sup>[computed](../code/calc/variants/enrol_board.out)</sup>

**Table 4.** With any one of these rules turned, the search finds a run that breaks the property, and the output prints a shortest one (in row 1, apart from the two rules on pointers, a shortest one among the lists drawn from eight or nine fixed items).<sup>[computed](../code/calc/variants/enrol_board.out)</sup>

| Property | Rules whose change breaks it |
|-|-|
| 1, agreement | the board is kept without approvals that carry no deal, or sorted by order number; a second reader lets a header out of form, a pointer to a deal of another dealer or a pointer to no lower order number use the slot; on the parallel rules of section 9, four readings that they leave open (ties of namings, ties of deals, copies, complaints) |
| 2, one output | the reader goes on after the output, or after the mark; items that came after the output stay before the mark; a claim reads posts that are not final; an item belongs to each committee that lists its signer's key |
| 3, progress | junk approvals count; a place approves on posts that are not final; no post is repeated; a holder does not post its complaint; a place that is read counts as honest |
| 4, no revival | any approved naming may end; the reader goes on after the mark; the board drops its items with no mark |
| 5, one claim | a claim takes two writes; a naming lists a party by its post or by its lasting key |
| 6, not out for good | a junk deal takes the slot; a place deals on its own approval; it deals again before its last deal stands; a place that is read counts as honest |
| 7, no erasure | erasure on $`T`$ valid deals, or on an output that is not final; a claim on any $`T`$ valid deals; a candidate leaves at any refusal; the board drops its items after $`f' + 1`$ greetings; anyone may write a mark; any approved naming may end |
| 7, with the key lost | the hash of a committee covers only threshold and keys, with marks or with none; the mark may follow the greetings of all new places; an item belongs to each committee that lists its signer's key; the board leaves out an early post |
| 8, no pads left | two namings may be approved under one order number; a claim keeps a copy; a candidate that is not listed keeps its state; a naming that carries a lasting key keeps the party's candidate from leaving; the reader goes on after the mark; the board drops its items with no mark |
| 9, one statement, work | a deal leaves before the note is stored; the note lacks the pointer; no slots; a deal is read on a naming that is not approved; no list of claims; a naming lists a party by its post or by its lasting key |

A deal that stands without Verify is found as well. The search covers only small sizes, from 2 of 3 to 3 of 5. It does not model forks, rollback of storage, encodings, made-up committees, false complaints, the deal that a complaint must carry, or what stays with the record. That the board wrote a mark, and that a header is out of form, are flags in it.

Lasting keys appear only in a second search (parts 6 and 7 of [the same program](../code/calc/variants/enrol_board.py) and of [its output](../code/calc/variants/enrol_board.out)), over two resharings in a row (from $`K_0`$ to $`K_1`$ and on to $`K_2`$), and they are not tried with crashes or with items that are posted again after their own drop. There the hash of a committee is the tuple of what it covers. No item of $`K_1`$ then goes with the drop for $`K_0`$, so only the turned rules of Table 4 test the rule on what belongs.

No game in Lean is played on these rules; [section 11](#11-limits) sets out what the arguments and the search cover.

**On messages.** A toy runs board, reader and parties on messages, one form of Table C at a time, with the tests of Tables A to C, and the moves of Table D act in it.<sup>[computed](../code/calc/variants/enrol_forms_inputs.py)</sup> In the toy a flag on an item stands for the fact that the board wrote a mark; the path in a block is an ideal test. [Their limits](enrolled-pads-commitments.md#4-what-dropped-rules-give-away) stand beside the moves on commitments.

**Table D.** Moves of the network and the cheaters. Each move ran at two sizes between 2 of 3 and 5 of 7, failed under all rules, and worked at both sizes with the rule of its row dropped.<sup>[computed](../code/calc/variants/enrol_forms_inputs.py)</sup> Rules joined by "with" are dropped together.

| Rule dropped | What showed or passed |
|-|-|
| the list of claims; the entry of a first record | a sum on the key; the same with no corrupt place, from the dealer of another key |
| the word on the dealer of a first record | the true record was refused |
| the signature on a complaint; it covers the whole carried deal; its storage with the signature | no output ended |
| the carried deal made the source; its rest has the stated hash; the entry in the record lists sealed roots, with the count of sealed parts in a deal | a false share moved on |
| the description has the hash that the application names | an honest party lost its claim |
| a complaint states the own $`K`$; the board tests the name of its record; the board wrote the mark; it states the own $`K`$; it follows the next output; the hash of a committee covers its naming; an item belongs to what it states | the key was lost |
| no item after the mark, with the wait for no mark at a claim | a claim from a dropped naming, by a candidate and under a lasting key |
| record and headers hash to the name; the committee fits the record, with the test on headers or on enrolments | a late reader formed another committee |
| a vote follows the row approve; one naming in a block, where a voter would test only the first; $`T`$ votes; distinct voters; their keys from the description; a vote names its block, and its $`K`$; a voter forms the hash of the block; the path ends in the field for namings | a sum on the key |
| votes are part of the item; the item belongs to one $`K`$ | the key was lost |
| the row on order numbers at a block; the same beside one cheater fewer, alone at $`N = T + 2`$, and with the store before a vote at $`N = T + 1`$ | a sum on the key, after one more read of a new place, and, beside one cheater fewer, of an old one too |
| the base from $`f'`$ | a false share moved on |
| $`f`$ in the hash of a committee, with the test that the record fits $`f`$ | a claim from one deal, at both sizes; either rule dropped alone gives none |
| $`\lvert O_j \rvert \le f'`$ at a dealer, with at most $`f'`$ empty entries in a naming; $`f'`$ in the hash of a naming; $`f' \lt T'`$ | a sum on the key |
| the word at this place; one naming for each order number | a sum on the key, in the second after one more read of a new place |
| each reader counts a false deal as an approval, dropped at one reader and kept at the others; the board keeps a deal that used its slot and failed | claims from two outputs |
| the carried naming has the hash in the header; a place may deal on the live naming | an honest party took a false share; no output ended |

The move on empty entries lies outside a premise, since the application approves $`f' + 1`$ of them, against [the bound on <i>C</i><sub><i>K</i>′</sub>](enrolled-pads.md#7-the-key-stays-secret), which section 9 puts at $`f'`$. Without the stop after the mark alone the reader reports a dropped naming, and this rule as turned in Table 4 also lets parties deal and claim after the mark: its shortest runs hold a deal and a claim after the drop.<sup>[computed](../code/calc/variants/enrol_board.out)</sup>

## 9. Two forms with one wait fewer

A deal in this machine waits for a final naming, so an old place posts twice in sequence. Where the old committee's chain is itself the board, a final block with the naming in it can do the job of the $`T`$ approvals. For this, $`T`$ places must have voted for this block, each honest one by the row approve or repeat of Table 2, and the naming must pass its row of Table 1. The two posts then shrink to one.<sup>sketch</sup> The signers at degree $`f`$ use the same rule, counting $`f + 1`$ deals at the end rather than $`T`$. In all but the count of approvals, $`f + 1`$ and $`f' + 1`$ take the roles of $`T`$ and $`T'`$ (the base parties, the test on $`O_j`$ and the bounds on corrupt, read or empty places among them), and namings and the hashes of committees record both numbers.<sup>sketch</sup>

Where there is no such chain, the wait can be avoided in two other ways. In the *one-post form* a deal carries its naming, counts as approval by its dealer, and goes by the application's word at that place. Under the *parallel rules* a deal leaves with its approval and waits on the board for whatever it lacks. Table 5 says which properties each set of rules gives up.

**Table 5.** Properties that fail in a full search at 2 of 3, with two namings and no false deals for the parallel rules, and three or four namings for the others.<sup>[computed](../code/calc/variants/enrol_board.out)</sup>

| Rules | Fail |
|-|-|
| the machine | none |
| the machine, where a place holds back its deal below its own approval | 3(i) |
| the one-post form | 3(i); 8, if the application approves two namings under one order number at different places; bounded work |
| the parallel rules with the repairs that section 12 of the main file lists | the same, and Lemma 1 |
| the parallel rules without the repairs | these, 3(ii), 6, and 8 also with one naming per order number |

The fixes listed in section 12 of the main file bring back properties 3(ii) and 6 at this size, and property 8 when each order number has one naming. The application is then still bound to one naming for each order number across all places, and the parallel rules still need rules for breaking ties.

**Table C.** What changes in the two forms, on the committee's chain and with one post. The parallel rules fail Lemma 1 even with the repairs (Table 5) and take no table.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| vote for a block | namings that state its $`K`$, in the field of the block for namings | tested | at most one; it meets the row approve or repeat of Table 2 on the view of this place, and is stored before the vote leaves; the vote signs its kind, the hash of $`K`$ and the hash of the block |
| | hash of the block | formed | from all bytes of the field that the place read, where each entry is a well-formed naming, and leaves and inner nodes hash under words of their own |
| | all else in the block but the root of this field | trusted | the rules of the chain |
| propose a block | each naming of the field | tested | the proposer holds a place of the $`K`$ that it states, and it passes as for the vote of this place |
| post the item | votes | tested | as at the reader; the proposer repeats it until it is final, unless the chain keeps it with the block |
| reader, a block | votes | tested | $`T`$ distinct places of $`K`$, under keys that the description of $`K`$ lists, on this $`K`$ and this block; the item is the naming that states $`K`$, from a field of its own, with these votes and its path in the block, so all readers count the same, and it belongs to this $`K`$ alone |
| | hash of the block, path | tested | the path leads from the bytes of the naming, at a place in the field for namings, to the hash that the votes sign |
| | naming | tested | the row approval of Table 1; it is then approved at this item |
| degree $`f`$: each step | $`f`$ | formed | from the description of $`K`$, which its hash covers; the record states it beside $`T`$, and a record that states another value does not fit |
| test of Name | $`f'`$, $`T'`$ | tested | $`f' \lt T' \le N'`$ and the conditions of the signer; both stand in the hash of the naming |
| deal, verify, output, claim | none | formed | base $`\lbrace 1, \dots, f' \rbrace`$, $`\lvert O_j \rvert \le f'`$, an end at $`f + 1`$ deals, weights over their points |
| one post: deal | naming | trusted | the word of the application at this place, which gives one naming for each order number to all places; the waits of approve and of deal, where the naming is the live one or lies above it |
| reader, a deal | carried naming | tested | part of the rest; its hash stands in the header; it states $`K`$ and this source, names kept posts and passes the test of Name |
| | none | formed | slot, pointer and Verify as in Table 1; once it has used its slot it counts as an approval, also if it fails Verify and before the test on the end, if its order number lies above the live one; approvals as posts are skipped, here and with blocks |

*Free fields.* There are none. The row on votes is met by any chain that accepts no block lacking such votes. Finality through a later block meets that row only if the rule holds for every block beneath it.

## 10. The open points of the main file

**Table 6.** The rules of this file that answer each question raised in [section 12](enrolled-pads.md#12-open) of the main file. Each answer is a rule with its argument and its check, but where the row says otherwise, and none is a claim about code.

| Point | Answer |
|-|-|
| 1, a candidate's state outlives its claim | the claim is one write, also for a seed (Table 3; properties 5 and 8) |
| 2, a candidate that is not named keeps its pads | the step leave, apart from every refusal (Table 3; 7 and 8) |
| 3, two descriptions under one order number | one is approved, and deals follow approval (Tables 1 and 2; 8) |
| 4, erasure on valid deals | erasure waits for the output (Table 2; 7) |
| 5, a false first record | not a rule of the board: the dealer gives the name in private (section 5 of the main file), and the search does not cover it |
| 6, deals that stand unchecked | authentic copies, Verify and the test of Name (Table 1) |
| 7, a count that the name does not fix | the reader's test on its record (section 4); the search does not cover encodings |
| 8, copies and the order of deals | first copies, one deal per item, and the stop (section 4; 1) |
| 9, ties under one order number | none arise (section 4) |
| 10, what the board keeps | section 6 (1 and 7) |
| 11, a late complaint | a deal is read only after its complaints are kept (Table 1) |
| 12, a named post that is withheld | an approval follows final posts (Tables 1 and 2; 3) |
| 13, an honest party out for good | Lemma 1, and the reader reports the deals that stand (6) |
| 14, work before the output ends | slots on approved namings bound the deals (9); the tests of Name stay a limit (section 11) |

## 11. Limits

- **Forks.** When final prefixes diverge, properties 2, 3 and 6 to 8 can fail, and the key itself can be lost. Secrecy is still underpinned by the notes and by the fitness of every approved naming. Two namings can then win approval under one order number only if $`2T \le N + c`$, with $`c`$ the number of places that are corrupt or read, as each of the remaining places approves at most one. At $`c = f`$ and $`3T \gt 2N`$, as at 17 of 25, this is impossible.
- **A false mark.** A board that writes a mark without an output makes every old place erase, even when no resharing is under way, destroying the key. This premise is not needed for a board that drops nothing.
- **Keeping by parties.** The items cannot be kept by parties on the board's behalf. A list handed on by a party does not show its order. A corrupt keeper can deliver true posts in a different order or hold some back, and late parties end up claiming from an output other than the early ones', as in the first row of Table 4. Signatures by $`T`$ old places on the output's name would expose such a list. For a late old place on a board that has forgotten all, though, they are no help: old approvals posted again make it deal on a dropped naming, and with $`T - 1`$ corrupt places taking part this ends a second output,<sup>[computed](../code/calc/variants/enrol_board.out)</sup> whose name these $`T`$ places then sign. So a board that has forgotten all is not covered.
- **Approvals that stop a resharing.** We need the application to name finitely often. If $`c`$ places are corrupt, a higher naming with $`T - c`$ honest approvals drops the live one, so an application that never stops naming lets no naming end. A live naming that cannot be dealt is displaced only by a higher order number, so the application should raise order numbers in small steps.
- **Dropped committees.** A naming that was approved and then dropped may have honest deals, and so it must stay within its threshold until its candidates have claimed or left. Theorem 3 is stricter in that it counts a place that falls after its claim in each naming that lists it. A candidate that never wakes is left with its pads.
- **Reads.** A read stops a dealer but costs no share. Lemma 1 fails for a place that has been read: the reader of the place can sign a false deal filling its slot. The true deal then never stands, and the place is lost to this resharing. That is why progress treats a place that is read as faulty (property 3), and if more than $`f`$ places are faulty or read, the key may stay with $`K`$ forever.<sup>[computed](../code/calc/variants/enrol_board.out)</sup> Even if read, a new place can claim until the next output, and that output needs a deal from an honest place that was not read. The reader of the new place can contribute an approval and a true deal toward ending that output, and the key has moved on once that output ends.<sup>sketch</sup> A read of a lasting key counts in each committee that lists the key, whether that committee comes earlier or later.
- **Late claims.** A listed candidate that sleeps throughout the term of its committee has nothing left to claim.
- **Reading costs.** Before the output a reader may verify up to $`N`$ deals on each approved naming, some of them false, whereas the output holds $`T`$. As an approval has no slot, each naming that a single place signs can cost a reader the test of Name, and each such approval that the reader takes stays on the board. The board keeps each enrolment for $`K`$ from any sender, named or not, so the application must limit who may post one. It holds the items of two resharings at the end of a term.
- **Scope of the arguments.** The arguments are sketches, and no proof covers all sizes. The only sizes at which the search tries the rules run from 2 of 3 to 3 of 5, and it tries them only on what section 8 says it models. In Lean no game is played on these rules. [The form with a public coin](enrolled-pads.md#9-the-form-with-a-coin) adds a second post to each deal, a post that the machine does not hold.
