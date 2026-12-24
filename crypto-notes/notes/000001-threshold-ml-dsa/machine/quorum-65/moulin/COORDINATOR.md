# Rules of an honest coordinator

An honest coordinator of Moulin on a quorum, at ML-DSA-65 and ML-DSA-87, follows the rules in this file. They cover how it runs batches and online phases, when it names a party or drops it as late, how it schedules polls, deadlines and returns, and what it does with pairs of parties in dispute. The file expands on [section 10 of the specification](../../../specs/moulin-quorum.md#10-the-honest-coordinator). Trust in the coordinator is limited to progress and findings, and its computations are free of faults. The claims on the key are independent of it. Corruption is static throughout the claims.

Part A underlies findings, and Parts A and B together underlie output and progress. Part C sets the rules for pairs. The three parts presuppose [D8](../RULES.md#d8), [D11](../RULES.md#d11) and the caps of [D13](../RULES.md#d13), and make no claim of a bound on how many runs fail. Part D sets out the changes that apply under the option of [disputes that open a pairwise key](../../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag), which is disabled.

The theorems are stated without reference to this text. The functions in [PhaseCoord.lean](../lean/Coordinator/PhaseCoord.lean) define the steps and findings of one phase, those in [Ledger.lean](../lean/Coordinator/Ledger.lean) define the tests that name a party in a batch, and [DisputeCoord.lean](../lean/Coordinator/DisputeCoord.lean) defines the decision of one dispute (at ML-DSA-87, these are the identically named files in [its folder](../../quorum-87/lean/Coordinator)). It is proved ([THEOREMS.md](../THEOREMS.md)) that the coordinator's programs follow these functions, and this text yields to the functions. No theorem covers the schedule, nor the rules on pairs save for `pairs` and `pairs_name` of THEOREMS.md. [The README of the C programs](caller/README.md#rules-that-are-not-implemented) states which rules the program `coord` implements.

Findings, lateness, names on form, seeds, decoded lists and replay, handed tags, pairs and covers, keyed salts and assembly from $`f + 1`$ responses are adaptations of [majority Moulin's specification](../../../specs/moulin-majority.md) (sections 2, 9, 10 and 15). The full statements are in this file and in [SPEC.md](SPEC.md) (sections 3 and 8 to 10), and steps are not to be taken from any page under `specs/`. [Further credit](../../../ideas/test-hidden/moulin-quorum.md#credit) is on the idea page.

## Notation

Notation is that of the specification. The coordinator's batches have no helpers, so $`m`$ is the number of holders, $`n_{\mathrm{q}}`$ the quorum, $`N_0 = \max(T, 2f + 1)`$, $`A`$ the set of holders asked to approve and $`U`$ the named set. Replies 1 and 2 are the coordinator's replies to messages 1 and 2 of a phase. Reply 2 carries a byte `lk` whose bit $`g`$ asks for the whole encrypted response of challenge $`g`$. The call `free` carries a challenge $`g`$, a bit that asks for the whole response, and a key; $`g = 6`$ ends the phase and reclaims nothing. Labels 77 and 83 of SPEC.md are the hashes of run keys and of expected view tags.

A party is an order number with an index. It is *named* if it is certainly corrupt or its link key was read. It is *left out as late* if it missed an answer that a good party gives in time, which proves nothing. Named parties and those left out as late are *out*. At most $`N - N_0`$ parties can be left out of a batch.

## A. Runs, phases and findings

### Ground rules

- A missing answer, or an empty one where bytes are due, is lateness and never more. No bytes are due after reply 20 of a batch, a reply in a phase or `free` with bit 0.
- An answer without the expected hash chain (D11) is lateness too, and its form is not judged. The coordinator continues the chain from its own value and no longer reads this store.
- Any other answer of false form names its sender. A tag of zeros is a false tag and not a false form.
- Only the shares of phases and of round 19 of a batch are *decoded*; elsewhere a failed Fit names nobody. A list is decoded on $`2f + 1`$ agreeing entries that came, never fewer, and only if more than $`(c + f)/2`$ of its $`c`$ entries agree. Decoding names the senders off the polynomial. A list that is not decoded by the deadline is *open*.
- A point off a release polynomial (degree $`2f`$) names nobody.
- Counts are of distinct parties.
- Emptiness is tested before form, in key runs too, and names are kept apart from absence.
- Link, slot and hash chain are kept for each batch and party. Each answer is matched to its own request, and answers to closed calls are hashed and dropped.
- Slots that the coordinator filled, and tickets on them, are never judged.
- A verdict $`b_j`$ outside $`\lbrace 0, 1, -1 \rbrace`$, or more than $`f`$ names under one order number, cancels all findings, pairs included.

The rounds of key runs name nobody, since an empty answer or a missing report may be a victim's.

### Batches

A batch takes $`S = W`$ as all parties that answer a ping and are not out, less a cover of the pairs if there are any. The coordinator chooses the cheapest $`\kappa`$, draws salts from a keyed hash and keeps two ready batches in reserve. In each round it looks for the following kinds of event in order, and the first kind found ends the batch.

1. Lateness, false forms and complaints. A complaint on a party $`j`$ that had no tag in the last reply is a false form. Any other complaint makes a pair.
2. In round 2, unequal hashes of a run key at its two ends make a pair. In later rounds and at `close`, a seal can stay shut on all its tags: the coordinator then calls `handed` with these tags, or compares them with the hashes of expected tags if the message is a last message or a disclosure (Part C).
3. False forms inside a seal, and seeds and run keys that miss their hashes.
4. The public tests, made before a reply leaves. A failure up to round 17 leads to `close` and replay, and one in round 19 or 20 to decoding or comparison, as in section 10 of SPEC.md.

The answers to reply 20 count as a round.

Apart from pairs, a name in a batch needs a test of Ledger.lean:

- A seed is false at once only if it meets none of the 40 hashes of its sender.
- A replay runs only if all disclosures came and none of them names, and it names each party whose message differs in any round up to 17.
- More than $`f`$ false lengths in one round are no finding and cancel nothing.
- Round 19 decodes cells of nine bytes, up to 16 that miss, and names for certain only with $`2f + 1`$ true entries in a cell. At ML-DSA-87 the last cell holds the last three values and overlaps the one before.
- Message 20 is compared with the symbols of round 19 and is not decoded.

### Steps of a phase

A short grace period passes before unseal, a first reply, a check of terms and `free` with bit 1. Any finite wait keeps the claim on output, and the costs of a phase without faults count on this wait. No call leaves out of turn: unseal comes before reply 1, reply 2 goes to senders of message 2 only, a check of terms lies between message 3 and `free`, and no call on phase number $`p`$ follows its `free`.

1. *Message 1.* Where the seal of a message 1 stays shut, the coordinator calls unseal with all tags that came, once $`n_{\mathrm{q}}`$ holders have answered, $`T`$ of them in $`A`$, and again as more tags come. Reply 1 goes to holder $`i`$ only with a seal key that opens the message of $`i`$.
2. *Openings.* A reply holds the decoded list and the tags of all senders of true entries ($`2f + 1`$ or more that are read). It goes again, as more tags come, to each holder that answered the last one empty. The byte `lk` assigns each challenge to $`f + 1`$ or more prompt holders. If a place has no pair of challenges, `free` with $`g = 6`$ (always with bit 0) ends the phase. The challenges are formed in the wave after the late coin opens, so this happens after the replies 1 have left.
3. *Verdicts and keys.* For $`j = 0, 1, \dots`$ the coordinator decodes $`b_j(X)`$ from the open parts. If $`b_{n-1} = 0`$, the phase ends with $`g = 6`$. For each owner $`\ell`$ the release polynomial $`\mathsf{F} = \mathsf{A}_j b_j + \mathsf{Z}_j`$ has degree $`2f`$. Its value is the own point at $`\ell`$, and at each peer with a true entry $`x`$ the term, plus $`x`$ times the correction of $`\mathsf{A}_j`$, plus that of $`\mathsf{Z}_j`$. The key $`K_j(b_j)`$ is $`\mathsf{F}(0)`$ plus the key $`K_{j-1}(0)`$ of part $`j`$ (0 for $`j = 0`$), and is tested on the zero bytes of the one string under this key. The candidates for $`\mathsf{F}`$ are the polynomial through the first $`2f + 1`$ points, then unique decoding on all points, then the own point with the points of $`2f`$ passed terms.
4. *Check of terms.* If no candidate passes, the coordinator asks $`\ell`$ to check these terms, with $`x'_k`$ the decoded value of $`b_j`$ at peer $`k`$ and with the slots of senders without a true entry filled, and asks again as more parts open. Passed terms still count after their sender is out. A term with a ticket is not used for this polynomial.
5. *Signature.* At $`b_j \ne 0`$ the coordinator opens the responses of this challenge and assembles from $`f + 1`$ of them.
6. *Reclaim.* The call `free` carries a tested key, and has bit 1 until the verifier accepts or the response is decoded. With bit 1 it leaves after a refusal by the verifier, or, if a response is missing, once $`2f + 1`$ keys are tested, or when no other call leaves. If no nonce is reclaimed, $`g = 6`$ suffices once the outcome stands.

At a deadline, holders with an open call are late and get only the last `free`, as do those with an empty answer to unseal or to a check of terms. A deadline after which no call leaves, or the ninth deadline, ends the phase. A phase that is over ends by $`g = 6`$ at all holders that have no key. A phase that is over without an outcome has *failed*.

The byte `lk` and the deadlines are inputs of the proved program. It does not test whether $`M'`$ starts with the byte 255, on which honest holders would be late (G5 in [RULES.md](../RULES.md)). At ML-DSA-87 an empty $`M'`$ opens no phase.

### Findings in a phase

Beside false forms and decoding, the following name holder $`i`$:

- a seal key from unseal that does not open its message, or a set $`U'`$ that holds $`U \setminus \lbrace i \rbrace`$ together with a seal key other than the XOR of these slots of this call;
- a false form inside an opened string, or a whole response that differs on the bytes sent first;
- after a check of terms, an own point and points of passed terms (term and corrections, as in step 3) that do not fit degree $`2f`$, or a key that fails although $`2f`$ terms passed.

Decoding the responses names only until the outcome stands. A view tag outside $`U'`$ and a term with a ticket make a pair. An empty answer to a reply is no lateness, since leaving out the victim of a false tag can stall all phases, and a false echo tag in a phase makes no pair.

Late holders are left out if the phase fails, or if fewer than $`n_{\mathrm{q}}`$ holders get the reclaimed nonces. Otherwise lateness costs nothing, until a phase has failed behind a wait that was cut short (Part B, choice of items). A key that a holder missed by lateness counts only when a phase is over that gave no other finding.

## B. Schedule

### Deadlines

Each call has a deadline, counted from its sending or from the answer before it on this link, and it is late at once behind an unanswered call that is late. The claim on output reads no deadline, but polls and reclaims do. A holder that misses a deadline is late for this phase. The phase is *over* when no call can still end in time.

### Polls

A poll carries the message and is answered by one byte: yes, no, or that the party cannot take this $`M'`$. The coordinator polls until all have answered, or $`n_{\mathrm{q}}`$ have answered and $`T + m - n_{\mathrm{q}}`$ approve, or the deadline has passed. A party with no answer by then is *absent*, and so is one that cannot take $`M'`$. If more than $`f`$ cannot take it and fewer than $`N_0`$ answered, $`M'`$ is refused, the batch stays, and nobody counts as absent at this poll. The rules on $`A`$ and on what can be taken are the same for the whole committee, and a party that differs is faulty.

A phase begins only if $`n_{\mathrm{q}}`$ holders that are not out answered, $`T`$ of them approving. Otherwise the batch is *stranded*, and it is dropped when its open phases are over.

If only approvals are lacking, the coordinator also polls all other parties that are not named. If $`T`$ approve among those that are not out or were left out once, these return: it builds a batch with all of them in $`S`$, pinged or not, waits for them at the next poll, and leaves out as late each that does not say yes. Otherwise $`M'`$ waits, and if $`T`$ approve in all, the approver that has been left out longest returns at each expiry of a batch, until the approval ends.

Parties that are out are neither called nor read in phases. The others get the same calls, in order for each phase, with a request behind the `free` that reclaims its nonces there. A slow holder takes them later.

### Choice of items and sets

The coordinator lists reclaimed nonces if $`n_{\mathrm{q}}`$ holders that are not out hold all of them, $`T`$ of these approving, and each other holder is out, was late in the phase that reclaimed them, was cut short (the phase ended within its time) or was not called in it. Otherwise it lists fresh nonces. With none left it waits until the phases that can reclaim are over, and then the batch is used up.

Let a phase on reclaimed nonces fail with no name, lateness or new pair of its own. A holder that was late is then left out. If a holder was only cut short or not called, the items that it lacks are spent, the batch stays, and no late party returns. This serves once until a restart of the coordinator. From then on reclaims wait for their deadline, and a holder that misses it is left out.

The set $`A`$ is all holders that approve, or, where the committee asks for it, $`T`$ of them that hold the items, prompt ones first. The set $`U`$ is those that hold the items and have answered promptly, widened until it is a quorum for $`A`$. A holder that fails in $`U`$ waits twice as long each time.

### Declined approvals

A holder that declines `begin` in time is not late (the decline is a byte in its hash chain, and the coordinator tries both values). Its yes counts as no for a wait in time that doubles and is kept over batches, and this is a finding. If approvals are lacking only by such waits when a poll ends, all of them end, for each party once for each $`M'`$, and the next wait still doubles. The message $`M'`$ is refused if more than $`f`$ decline in one phase and fewer than $`T`$ of those that said yes have never declined it; otherwise it is polled again. Silent holders are judged as before.

### Lateness and return

Parties that were absent at the ping or at a poll of a batch are left out as late when the batch is stranded. If more than $`N - N_0`$ are late at once, nobody is left out.

One late party returns if more than $`N - N_0`$ parties are out, absent or in the cover, or after a failure with no finding (none of the parties of the run went out since it began). It is the oldest of those left out for the first time, or else the oldest. This drops the batches in reserve. If nobody is left out as late, nobody returns. In all other cases a party returns, with a full reserve, after a wait that doubles each time it is left out and halves after many batches in which it took part. Parties return into new batches only, and lost and retired parties are dropped.

### Tests, expiry and state

The test of a sharing ([D9](../RULES.md#d9)) runs until it has passed, never for clients, in a batch of the parties that say yes. A batch is dropped before it expires, after a failure with no finding, and at a restart of the coordinator. Names, pairs and the late parties, with the number of times each was left out, are kept on disk for one name of a sharing and one coordinator. A new link key drops all findings (G6 in [RULES.md](../RULES.md)).

## C. Pairs

Only the following make a *pair*, on a value that came from its sender in a batch or phase:

- a complaint;
- unequal hashes of a run key;
- a view tag outside $`U'`$;
- a ticket;
- for a shut seal, the tag that `handed` shows or that the hashes of expected tags show (SPEC.md, section 3).

The answer to `handed` is judged on the handed tags, and an empty one is lateness. A seal that stays shut on tags that meet the sender's own hashes of expected tags names the sender.

A new pair is a finding. It is kept on disk and counted for one name of a sharing, with its $`f`$. Under D11 it holds a corrupt party. A pair rests on the links alone, so for pairs a party counts among the $`f`$ if its link key was read, its store was moved or it computed a false value, and pairs are dropped with the other findings (G6 in [RULES.md](../RULES.md)). A party in pairs with $`f + 1`$ distinct others is named, after Algorithm 12 of [majority Moulin's specification](../../../specs/moulin-majority.md#10-choosing-the-next-set).

The sets of later batches leave out one end of each pair, within $`N - N_0`$ parties in all. Lists are still decoded on $`2f + 1`$ entries only. After an open list or a failed phase with no finding, the coordinator takes another cover. A cover meets all pairs, those of parties that are out or absent included, and has at most $`f`$ parties. No cover is taken twice before all that fit were tried. The corrupt parties form one such cover. There can be $`2^f`$ covers, so a decoding that sets pairs aside (compare Algorithms 11 to 13 of that specification; it is not specified here) should steer the choice of covers, and never the names.

## D. Option: disputes on tags

The calling program never calls `hear`, and `coord` opens no dispute. The binaries keep the entry `hear` and the coordinator's entries for disputes, with their theorems. This part gives the rules that a coordinator would follow under the option. It needs the calls of SPEC.md, section 9, and D11 to D13 with the further duties of [section 8 of the specification](../../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag). With it the rules aim at the count of failed runs in the abstract theorem `Threshold.Count.counts` ([THEOREMS.md](../THEOREMS.md)). No bytes are due after *accuse*, *show* or a request for a table.

### The table of fingerprints

Here and in D12, $`f`$ and $`N`$ are those of the new stored share. After each key run the coordinator calls *row* at all holders of the new share, then *witness* on each row at all others, with $`j`$ the witness itself. If $`f + 1`$ answer 0, the owner of the row is named. It then calls *witness* with $`j`$ each party that said 0, for the slots of *held*. If a row is missing, two ends differ or fewer than $`N - f`$ calling programs keep a table, the key run has failed.

A later coordinator takes each entry on $`f + 1`$ equal values in the tables of the parties (D12). Without an entry after the deadline for tables, it calls *row* at both ends. Equal values are the entry. Unequal values leave both ends out as late if $`2f + 1`$ tables came (both are then corrupt), and otherwise make a pair as in Part C: no batch holds both ends, and an entry from tables strikes the pair. The coordinator asks for tables, and for rows where neither an entry nor a pair stands, at each ping and before a batch. A party without a row is absent.

### One dispute

A claim names the accuser $`i`$, the accused $`j`$, the inputs that the code of $`j`$ reads for the value (in round 19 the symbols for $`i`$, in message 1 $`\mathsf{th}_2`$ for echo tags), the string $`\upsilon'`$ as it came from $`j`$ for $`i`$, and the fingerprint from the table. Each claim is heard once. Parties, $`f`$ and $`N`$ are those of the stored share that the claim names.

1. The coordinator calls *accuse* at $`i`$. Without a full reply by the deadline there is no claim, and nothing more is asked or taken.
2. After a claim it calls *witness* at all other parties, $`j`$ too, out or not. One dispute runs at a time for each $`i`$ and each $`j`$, and a claim by an $`i`$ or on a $`j`$ that is out stands unheard.
3. After the deadline of *witness* it calls *show* at $`j`$, once, and only if $`j`$ has answered *witness*.
4. The accuser $`i`$ is named on $`f + 1`$ answers 0, or on a key that meets the fingerprint with $`\upsilon' = \upsilon`$, where $`\upsilon`$ comes from the routine of `hear` and is formed twice. Another key counts as no answer. Naming $`i`$ ends all its claims.
5. If neither has come by the deadline of *show*, the dispute is over. Then $`j`$ is left out as late, and so is $`i`$ unless $`j`$ or $`2f`$ others answered 1.

All calls of `hear` that are sent together share a deadline, long enough for their number. The next ping or poll waits for all disputes. Of the head of the stored share, the proved program tests only that the byte $`192 + f`$ is 192 or more and that $`N \le 128`$, so its caller makes the full test.

### Changes to Parts A to C

- In a batch, a complaint leads to a dispute on its tag, unequal hashes of a run key to disputes in both directions, and a shut seal to a dispute on each of its tags. The call `handed` is not used. A party that complained, sent a shut seal or sent one of two unequal hashes, and makes no claim, is left out as late.
- In a phase, a view tag outside $`U'`$ and a term with a ticket lead to a dispute, and the holder is left out as late if it makes no claim. At each empty answer to a reply the tags of this reply go to disputes, and the holder is left out at the deadline of *accuse* if the claims that stand leave it $`2f`$ tags of this reply from parties that are not out.
- A phase is over when no call and no dispute can still end in time. Disputes go on at parties that are out. A claim counts as a finding of its phase, and the parties that are late at once are counted after all claims are heard.
- The table is kept on disk with the other state. Pairs arise from unequal rows only.
