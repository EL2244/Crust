# Gyre under copied processes

We bound what Gyre tolerates when the adversary supplies random draws, copies running processes and restores disks, in [the model of copies](../security/randomness.md#3-model) of the analysis of bad randomness. A *copy* is a cloned or reset party. Sections 1 to 7 treat [Gyre on a coordinator](../specs/gyre.md) and build on [section 8 of Gyre's proof](gyre.md#8-engine). As specified, that version does not tolerate copies. A virtual machine cloned in the middle of a batch leaves two processes sharing one set of seeds. One of them votes and reveals its seed $`\sigma_i`$. From that seed come the keys of all tags that the other process expects. Next the coordinator impersonates the committee as a whole toward that process, and with that the party's share is lost. On the crate the attack extracts a share at 5 of 5 when no party is corrupt, and forges at 3 of 3 with one corrupt party.<sup>[measured](../code/experiments/attacks-gyre/tests/copies.rs)</sup> Deriving the keys of tags from the lasting links, which no disclosure reveals, removes this attack without adding any bytes. After this change, the worst a copied party can do is count twice in a quorum, and the remaining analysis is a counting argument. This change and two others make up a variant, to which sealed rounds can be added as an option. Neither the specification nor the crate contains the tags under link keys, the quorums from the list or the sealed rounds of [section 3](#3-the-variant) (both offer its hedged link seed to callers); the plays of section 6 run on a copy of the crate with the variant's rules added. No part of this file has a Lean counterpart. Section 8 proves that [Gyre on an untrusted log](../specs/gyre-async.md), as it is specified, tolerates the same moves on ideal links, provided each session of $`M`$ members, $`n_c`$ of them corrupt and $`e`$ doubled by copies, keeps $`n_c + e \lt 2T - M`$ (Theorem 4).

## 1. Results

Let a batch list $`m`$ members, of which $`c \le f`$ are corrupt and $`e`$ are honest and run twice. Three quorums matter: $`h_{\rm lock}`$ for the echo before the ends open, $`h_{\rm use}`$ for the echo of each use, and $`h_{\rm vote}`$ for a disclosure. The specification sets all three to $`T`$.

1. With tags under link keys and a hedged link seed, Gyre's bound on forgery holds as printed, term by term, as long as each batch that is used has $`m + c + e \le h_{\rm lock} + 2f`$, $`m + c + e \lt 2h_{\rm use}`$ and $`m + c + e \lt h_{\rm use} + h_{\rm vote}`$ (Theorem 1).<sup>[proof](#5-proof-of-theorem-1)</sup> With all quorums at $`T`$ this reads $`m + c + e \le T + 2f`$.
2. Each of the three conditions is needed: one party more gives the key (Theorem 2). The case of two messages is proved here.<sup>[proof](#6-the-budget-is-exact)</sup> The other two are proved too, (B1) for a matrix of full column rank and (B3) with chance over 0.87,<sup>[proof](resets-lift-gyre.md#7-the-budget-is-exact)</sup> and the plays of section 6 run all three on the crate.<sup>[measured](../code/experiments/attacks-gyre/tests/copies.rs)</sup>
3. A committee picks a count $`e_0 \le f`$ of copies to tolerate, and the quorums follow from $`m`$. Any $`T`$ parties still sign. Without faults, no message of a batch grows and no round is added after the message. The price is progress: a full list tolerates fewer silent members, and the coordinator needs three more rules so that each batch that fails still names a faulty party (Theorem 3, [proved](gyre-progress.md#7-the-variant-for-cloned-processes)).
4. *Sealed rounds* remove the first condition for $`32(m - 1)`$ bytes a round. Then the budget is $`m + c + e \lt 2h`$, which is [the limit](../security/randomness.md#5-limits-without-a-good-party) for any signer that prepares nonces and finishes on any $`h`$ of $`m`$ members, unless a log fixes the order of messages. Any $`T`$ parties still sign while $`f + e_0 \lt T`$.

The table gives the trade at $`T = 17`$, $`f = 8`$ and 25 listed members, with 8 corrupt ones.

| copies tolerated, $`e_0`$ | 0 | 2 | 4 | 6 | 8 |
|-|-|-|-|-|-|
| $`h_{\rm lock}`$; silent members tolerated before the lock | 17; 8 | 19; 6 | 21; 4 | 23; 2 | 25; 0 |
| $`h_{\rm use} = h_{\rm vote}`$; silent members tolerated after it | 17; 8 | 18; 7 | 19; 6 | 20; 5 | 21; 4 |
| with sealed rounds: $`h_{\rm lock}`$; silent members tolerated before the lock | 17; 8 | 18; 7 | 19; 6 | 20; 5 | 21; 4 |

## 2. The game

The game is that of [Theorem 3](gyre.md#8-engine) on the real primitives of [Theorem 4](gyre-links.md#2-classical-queries). Up to section 7 we call these two, with Theorems 2 and 5 of the same files, the *printed* theorems, and "as printed" means as in their proofs. In section 8 the word points to [the proof for the log](gyre-async.md). In each committee at most $`f`$ parties are corrupt from the start, and the adversary is the coordinator. Master seeds are drawn soundly. The adversary gets three more moves.

- *Supply.* It chooses the bytes of any later draw: those behind a link seed, the 64 bytes $`v_i`$ of a hello, and the 64 bytes that hedge a signature outside a batch.
- *Copy.* It copies a running process at any moment. The copy has the same memory, and goes on with the party's disk or with an image of it.
- *Restart.* It starts a process from a disk, or from an older image of it.

It reads no honest memory or disk. The *host* is the machine or program, with its store and all processes on that store, that runs a party or a coordinator. Processes of one party in one batch are *twins*. An approval that a caller gives to any process counts for its party, and a party has *echoed*, *tagged*, *voted* or *locked* once one of its processes has taken that step on a message, whether or not its answer leaves. Budget and forgery read these steps. A forgery is as in the printed Theorem 3.

A *node* is a value of the transcript hash $`V`$. Each node absorbs the one before it, so the nodes of a batch form a forest, and $`V \preceq V'`$ says that $`V`$ lies on the chain that leads to $`V'`$. An honest member is *good* in a batch as long as all nodes that its processes have held there lie on one chain, and it has not both voted and locked. Otherwise it is *doubled*.

A member with one process in the batch is good, since it takes one set of headers and one vector of sums a round, never returns, and never both votes and locks. So is a member whose copy only takes its place, or repeats its inputs. A draw $`v_i`$ that comes back years later can still double its party in the old batch, as long as its caller approves the task and its disk or an older image holds the name or, in key generation, an image holds the seed with no name.

**The budget.** A batch is *used* once an honest process has counted $`h_{\rm use}`$ tags or signatures at the echo of a use, whether or not its answer leaves. The first share that leaves would come too late: clones disclose, the originals take the echo's tags and a request to attest in one delivery, and $`\psi`$ opens with no share of $`\mathbf{E} - 1`$ sent ([the schedule](resets-lift-gyre.md#1-game-and-counts)). Let $`m = \lvert M \rvert`$, let $`c`$ count the corrupt members and $`e`$ the doubled ones, and let $`T \le h_{\rm use} \le h_{\rm lock} \le m`$ and $`T \le h_{\rm vote} \le m`$. A used batch keeps the budget while

```math
\text{(B1)}\ \ m + c + e \le h_{\rm lock} + 2f, \qquad \text{(B2)}\ \ m + c + e \lt 2h_{\rm use}, \qquad \text{(B3)}\ \ m + c + e \lt h_{\rm use} + h_{\rm vote} .
```

A resharing has no products, and needs neither $`h_{\rm lock}`$ nor (B1). The game ends with no win at the first step after which a batch is used and outside its budget, before the message of that step leaves. Batches that are never used have no budget, since nothing in them reads a key.

This stop reads the batches of all keys, but it can be read for one key alone. The *line* of a used key generation holds this batch and each batch whose task names the name from a batch of the line. Let a forgery under its key win if each used batch of the line has kept its budget so far, and let only batches of the line excuse a message. The classical bound of Theorem 1 holds in this form, with $`N_G`$ and all other counts running on where other lines break their budgets.<sup>proof</sup> Games 1 to 10 of section 5 read no budget. The reduction guesses the line with its key generation, takes games 11 and 12 on the line alone, and runs all other batches on the polynomials that it drew. Their dealings, pads, seals and gifts lie under another $`\mathit{sid}`$. A name hashes the $`\mathit{sid}`$ and node of the batch that gave the share, so the shares that they read come from other key generations.

## 3. The variant

Anything not named here is unchanged from [the specification](../specs/gyre.md#part-b-the-engine). There are four changes, V1 to V4, followed by the tests in Tables 1 and 2.

**V1. Tags under link keys** (B.2). The key of tags from $`i`$ to $`l`$ is $`\mathsf{PRF}(K_{li}; \mathit{ct}_{li}, \mathit{sid}, l, i)`$, under a label of its own. Member $`l`$ computes the link from its seed, and $`i`$ decapsulates the ciphertext in $`l`$'s parcel, as it does to unmask $`k_{li}`$. A pair whose key $`k_{li}`$ came under a spare key keeps the rule of the specification. A disclosure shows no key of this kind, so the replay of B.5 can neither form nor test a tag.

**V2. Quorums from the list** (B.1, B.2). The purpose holds one more byte, which we call *the byte*, with a count $`e_0 \le f`$. It names the variant too, since no purpose of the specification has this length. With $`m = \lvert M \rvert`$, each member puts

```math
h_{\rm lock} = \max(T, m - f + e_0), \qquad h_{\rm use} = h_{\rm vote} = \max(T, \lfloor (m + f + e_0)/2 \rfloor + 1) .
```

The echo of B.4 waits for $`h_{\rm lock}`$ tags, or $`T`$ in a resharing, each echo of B.6 for $`h_{\rm use}`$, and a disclosure for $`h_{\rm vote}`$. Robust openings keep $`2f + 1`$. These quorums meet (B1) to (B3) whenever $`c + e \le f + e_0`$, on every list. They keep $`T \le h_{\rm use} \le h_{\rm lock} \le m`$, they equal $`T`$ at $`m = T`$, and at $`e_0 = 0`$ they are the specification's. An honest coordinator reads each count of B.7 with the quorum of its step. Where a quorum of the batch is above $`T`$, the $`T`$ honest members no longer fill it, so the coordinator takes three more rules. First, it asks for signatures as soon as one member lacks tags. Second, it names a member that withholds its tags with no ground. Third, it may repeat a key generation or a resharing that fails between the lock and the first share that it relays.

**V3. A hedged link seed** (B.1). The advice of B.8 becomes a rule: the link seed is the hash, under a label of its own, of the second half of the master seed, $`\mathsf{Hash}(\mathit{vk}_i)`$, the purpose and 64 fresh bytes. A raw draw that the adversary knows opens all links of its party, so all its points, and the party then counts as corrupt.

**V4. Sealed rounds** (B.3, an option that gains where $`h_{\rm use} \gt 2f + 1`$). A spare bit of the byte names the option. Put $`h_{\rm lock} = h_{\rm use} = h_{\rm vote} = h`$, by the second formula of V2. Now $`e_0`$ may pass $`f`$, and a list then needs more than $`f + e_0`$ members, so any $`T`$ parties sign only while $`f + e_0 \lt T`$. Each request for parts also names a *seal set* $`S \subseteq P`$ of $`h`$ or more members.

With its parts in a round of B.3, also if the request asks none of it, $`j \in S`$ sends a *token* $`a_{ji} = \mathsf{PRF}(\text{pad key of } i, j; \mathit{sid}, V, S, j, i)`$ of 32 bytes for each other member $`i`$. Member $`i`$ adds to its parts of a block the stream of $`(\bigoplus_{j \in S \setminus \lbrace i \rbrace} a_{ji}, \mathit{sid}, i, V, S, \text{group}, \text{block})`$, and the coordinator takes it off with the tokens. Tokens and this stream have labels of their own. Then (B1) becomes $`m + c + e \lt 2h`$, which is (B2). The stream must read the group (section 6).

Tables 1 and 2 are [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They hold each step that the variant adds or whose inputs change, and part B of the specification is the base for all other steps and fields. A refused message changes nothing but the count of calls, and earlier messages of its delivery stay taken; a complaint closes the batch but for objections and B.5, as in the base. The proof bears each refused try, since a copy can try again. The byte is *in range* if $`e_0 \le f`$ without V4, and if $`f + e_0 \lt \min(N, T + f)`$ with V4. Outside this range no list locks a key generation or a signing, and from $`f + e_0 \ge \min(N, T + f)`$ on no resharing ends either, so a move to such a record would lose the key. Inside it, honest parties sign alone under V4 only while $`f + e_0 \lt N - f`$. A signature in place of tags names no receiver, a vote no node and an objection no batch, as in B.2.

**Table 1.** The inputs of callers, members, newcomers and verifiers.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| *Caller:* take a label | the byte | trusted; tested | chosen with $`N`$, $`T`$ and $`f`$, in range, and noted with them in the step that stores the master seed |
| | the caller's 32 bytes in the label | free | Theorem 1 reads a label as a public name; a known draw lets another committee use the label up (B.1) |
| | master seed | trusted | a sound draw for this label (section 2) |
| take a purpose | the byte | tested | it is the noted one, so a purpose with no byte is refused; the purpose hashes it after $`N`$ |
| approve a move | the byte of the new record | trusted | each byte in range passes, so callers compare it with their own choice |
| draw a link seed | 64 bytes | free | they enter the hash of V3, and never serve as the seed |
| *Each party:* load | seeds, the caller's note and the record with their bytes, share, name | as the base | B.1; an older image may come back |
| sign outside a batch: link key, approval, acknowledgement, the opening of a link | 64 bytes | free | hashed with the second half of the master seed and the digest (sign-coins, B.10), and never the coins themselves |
| take a task | records | as the base | B.1; each has a byte in range, so no key moves between the specification and the variant; link keys are tested on the purpose that the party forms with it |
| | whether the seed holds a name | formed | from its own store; a seed that holds a name, whole or damaged, joins no key generation |
| | the rule for tags (V1), $`e_0`$, option | formed | from the record whose parties run the batch, in a resharing the old one; no message names them |
| *Member:* each delivery | the link on which it comes | trusted | that of the one coordinator which its caller names, one link for each process (B.8, here a rule); only names and progress read this, also if its draws are supplied |
| hello | $`v_i`$ | free | hashed with the link seed and the task (B.2) |
| list | $`M`$, hellos | as the base | B.2, step 2 |
| | objections, here and later | as the base | signed by the maker, on its link key and the identity key of the dealer, both from the record |
| | quorums | formed | from $`\lvert M \rvert`$, never from $`\lvert P \rvert`$, and from $`T`$, $`f`$ and the byte |
| test, at $`i`$ | $`P`$, headers, parcels, answers | as the base | B.2, step 4 |
| | key of tags to $`l`$ | formed | V1, on the ciphertext that the signed header of $`l`$ fixes; the rule of the base if $`k_{li}`$ came under the own spare key |
| | key of tags from $`l`$ | formed | V1, on the own link to $`l`$; the rule of the base once the list holds an objection of $`l`$ to $`i`$, or $`i`$ has answered one |
| a round of B.3, folds too | active members, blocks, sums | as the base | B.3, B.10 |
| | $`S`$ | picked | under V4 each request in a round of B.3 has it, and the request beside the last sums and those of a resharing have none; a member that has complained reads no request; $`h`$ or more distinct members of the own $`P`$ |
| | tokens, seals | formed | V4; a member of $`S`$ sends one token for each other member of $`P`$, in the answer that holds its parts, so after all tests of B.2 |
| echo of B.4 | tags or signatures | tested | on the own statement, from $`h_{\rm lock}`$ distinct members of the own $`P`$, itself among them; $`T`$ in a resharing |
| robust opening | vectors; tags or signatures | as the base | $`2f + 1`$, under the keys above |
| disclose | tags or signatures | tested | as at the echo of B.4, with $`h_{\rm vote}`$ in each task; it shows $`\sigma_i`$, and no key of a link or of tags under V1 |
| echo of a use | message, approval | as the base | B.6; signed approvals stay at $`T`$ |
| | tags or signatures | tested | as at the echo of B.4, with $`h_{\rm use}`$ in each task |
| call for votes; give; store | all fields | as the base | B.5, B.6 |
| attest | a statement | as the base | B.2; a process that has sent its certificate, gift or seed still signs its last two statements, until the coordinator closes the link or the seed is erased |
| *Newcomer:* take gifts | task, gifts | as the base | $`2f + 1`$, by the $`f`$ and the keys of the old record |
| | the link on which they come | trusted | that of the one coordinator which its caller names; only progress reads this |
| *Verifier* of a key | task, record, purpose, certificates | as the base | it also finds the byte of its own record there, which says nothing of later committees |
| *Host* that erases | proof of a move | as the base | B.6 |

**Table 2.** The inputs of an honest coordinator. Only names and progress rest on it. The rows on the three rules hold where a quorum of the batch is above $`T`$, and else B.7 stands. There they replace four sentences of the base: that signatures wait until fewer than $`T`$ members went on, that a member which declines is never named, that one batch of a purpose passes the lock (B.7), and that no reply to the lock is read (B.10). A bare end in a signing or a resharing is taken out first and brings no name, as in B.7.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| load | batches opened, names, drops, objections, purposes past the lock, a *mark* for each purpose from which a share was relayed, kept gifts | trusted | its own store, never an older image; the mark, with the gifts that it keeps, is written in one act before the first share or gift leaves, and a restart counts as a failure of each open batch; after the mark such a failure in key generation spends the purpose |
| open | task, records | trusted | its host |
| | hellos | as the base; tested | it opens no $`\mathit{sid}`$ twice; if all hellos repeat, it opens nothing and names nobody |
| | quorums | formed | from the list that it sends, which must be able to fill them; dealers fill both echoes, openings and gifts count $`2f + 1`$, and certificates $`T`$ |
| ask for parts (V4) | $`S`$ | formed | $`h`$ members of the active list, so none that is named or dropped, or has not taken the last message |
| take parts (V4) | tokens | free; tested | in a round of B.3 only, it names one of $`S`$ that does not send one token for each other member, unless it objects at the test or complains |
| | seals | formed | from the tokens of all of $`S`$; if one is missing, it forms $`S`$ anew, which after an objection may give the same set, and asks for the round again |
| *First rule:* a lack | count | as the base | it points at a message with the tags of an echo, a vote or an opening, the ends among them; so it also reads the replies to the delivery that locks a signing batch, where a bare end is the answer of a locked member and drops nobody |
| | what it asks | formed | if the lack is at the last message, signatures at once, as B.7 limits them; it relays nothing further until that member has gone on, is named or is dropped; an older lack draws nothing |
| | signatures | tested | it names each member asked that sends no valid one, also for a bare end in key generation, and ends the batch if fewer sign than the step needs |
| take a message | $`M'`$, approval | tested | $`T`$ signatures as in B.6, or the public predicate of the record's callers, which its host gives and it judges itself; a message that fails counts as having no transferable approval |
| *Second rule:* answers to a call for votes | tags | free; tested | it names a member that sends no tags |
| answers to an echo | tags | free; tested | the same, unless that member objects at the test, complains at the echo of B.4, lacks the tags of a message that it has not yet answered, or declines a message that has no transferable approval (B.6) |
| *Third rule:* a key generation or resharing fails after the lock | none | formed | if the purpose has no mark, it drops all that it holds of the batch, gifts too, and may take one further batch of the purpose past the lock, for each such failure |
| replay | seeds | as the base | B.5: headers, items and answers to objections first, and no replay if one fails |
| | messages | formed | compared without their tags, and with tokens and seals; it takes each quorum that the member was sent as met, and leaves out each lack and each count that the member sent |

The third rule needs members that take deliveries, and newcomers that take gifts, from this coordinator alone, since shares or gifts of the dropped batch may have left.

The changes cost the following.

| Change | Bytes | Rounds | Work |
|-|-|-|-|
| V1 | none | none | one hash for each pair and batch |
| V2 | one byte in the purpose; where signatures stand in for tags, $`h`$ of 4,627 bytes in place of $`T`$ | one wait in each signing batch where a quorum is above $`T`$, before the message; no other without faults | none |
| V3 | none | none | one hash for each sharing |
| V4 | $`32(m - 1)`$ up and $`h + 1`$ down in each round of B.3: 13 kB up in the 17 rounds of a batch of 16 attempts at $`m = 25`$, beside 9.9 MB | none without faults; a silent member of $`S`$ repeats its round whole | one stream beside the $`2f`$ pads of a part, at the member and at the coordinator, and under $`m + h`$ hashes for tokens at a member in each round |

The bytes are computed from the formats, and 9.9 MB is 16 times the [measured](../ideas/test-opened/gyre.md#security-and-cost) cost of an attempt.

A second key for tags, drawn from a seed that is never revealed and sent under the link, admits the same proof as V1 and costs 32 bytes for each pair. It brings no gain, as the link seed on the disk also opens it. Neither a lower cap on the list nor a larger quorum of votes helps as long as tags come from the batch seed, since the key falls at $`m = T`$ and with all quorums at $`m`$ (section 6). A good member already votes or locks but never both, so under V1 the quorum of votes need only satisfy (B3). Combined with V1, capping the list at $`T + f - e_0`$ members, with quorums at $`T`$, matches the budget of V2 but forfeits blame after the lock (section 7).

## 4. The claims, and each message

The counts are those of the printed Theorems 3 and 4, read over all processes, copies included: $`Q`$ calls of cSHAKE256, $`a`$ steps and $`N_T`$ tested tags. $`N_L`$ counts distinct link seeds of honest parties, $`N_P`$ distinct triples of link seed, $`v_i`$ and task, and $`r`$ caps the link seeds of one party for one purpose, which is 1 unless a disk is restored or a process is copied at that draw. $`\mathcal{P}`$ numbers the honest links by the receiver's seed and the order of arrival, so $`\lvert \mathcal{P} \rvert \le 2NrN_L`$. $`N_G`$ counts the batches of key generation that are used. Put $`\varepsilon_0 = (\binom{T+f}{f+2}\Lambda + 16^6)/q^{16}`$ and $`\delta = 2^{-174.8}`$.

**Theorem 1.** Take V1 to V3, with or without V4, and cSHAKE256 as a random oracle. For every adversary in the game of section 2 there are explicit solvers, each of which runs it once, with

```math
\Pr[\text{forgery}] \le N_G \Pr[\text{online game}] + ((f + 1)Q + Na)\varepsilon_0 + \sum_{i \in \mathcal{H}} \mathsf{Adv}^{\mathsf{euf}}_{87}(\mathcal{F}_i) + \sum_{(i,l) \in \mathcal{P}} \mathsf{Adv}^{\mathsf{cca}}(\mathcal{C}_{il}) + \lvert \mathcal{P} \rvert \delta + \mathsf{new} + \frac{Q + N_T + \lvert \mathcal{P} \rvert^2}{2^{256}} + \frac{(2(T + f)^2 + 3)Q^2 + (N_L + N_P)Q + N_L^2 + N_P^2}{2^{512}} .
```

This is the sum of the bounds of the printed Theorems 3 and 4, less the term $`N_LQ/2^{512}`$ for the fresh bytes behind a link seed, which the adversary now supplies. As there, the term for new link keys is $`\mathsf{new} = (n + N_L)N_L/2^{249}`$ for $`n`$ honest calls, if no link key comes from more than 128 of the $`2^{256}`$ values of ML-KEM's seed $`d`$. The online game sees each attempt once, however many processes spend it. The same holds for band opening and for the strong form on released signatures, each with its own online game.<sup>[proof](#5-proof-of-theorem-1)</sup> For quantum queries take the terms $`x`$, $`x_0`$, $`e`$ and $`p`$ of [Theorem 5 on links](gyre-links.md#3-quantum-queries) at these counts, and its premises but for one seed a purpose. This $`e`$ is not the count of doubled members. Then $`\sqrt{\Pr[\text{forgery}]} \le x_0 + x_P + x + \sqrt{e + (2x + \sqrt{p})^2}`$ with $`x_P = 2\sqrt{D_aQ_aN_P/2^{512}}`$.<sup>[proof, Theorem 3](resets-lift-gyre.md#2-the-theorems)</sup> The search for a 32-byte key costs $`36D_aQ_a/2^{256}`$, with 36 in place of 16.<sup>[computed](../code/calc/security/resets-lift-gyre.py)</sup>

The budget does not pay for $`N_G`$, $`r`$ or $`N_L`$, which the adversary sets by its moves. A caller's cap on reruns of a key generation (B.8) does not cap $`N_G`$: copies made after one approval take new draws $`v_i`$ and join batches of their own, in which every member is good. Each doubling of $`N_G`$ costs one bit on the online game. Copies at the draw of a link seed raise both $`r`$ and $`N_L`$. At 25 parties and $`2^{15}`$ resharings, with $`r`$ seeds for each party and purpose, the cap on $`\lvert \mathcal{P} \rvert`$ is $`2^{25.3}r^2`$. The failure term then passes $`2^{-128}`$ at $`r = 2^{11}`$, and the sum of IND-CCA terms spends [the reserve of ML-KEM-1024](../security/margins.md#reserves) at $`r = 2^{16.7}`$ in gates and at $`r = 8`$ at depth $`2^{64}`$.<sup>estimated; [computed](../code/calc/terms/graupel_long.py)</sup> A link arises only in a record of a task that its sender's caller approved, from the seed behind the sender's entry. So if approved tasks hold at most $`R`$ records of one purpose, $`\lvert \mathcal{P} \rvert \le 2N\min(r, R)N_L`$, which for fixed $`R`$ grows only as $`r`$.<sup>proof</sup>

The table goes through each message of an honest member $`i`$. A *second branch* is a second process of $`i`$ that was fed other inputs.

| Message | A function of | Leaves under | A second branch shows |
|-|-|-|-|
| link key, signed | master seed, purpose, draw | nothing | another independent key, or the same one |
| hello | link seed, $`v_i`$, task | nothing | another independent hello, or the same one |
| header, parcels | $`\sigma_i`$, links, $`\mathit{sid}`$ | masks under links, streams, $`\chi`$ | in the same batch the same bytes; in another, an independent dealing |
| objection, complaint, refusal | what corrupt dealers and the coordinator sent | nothing | a verdict on the adversary's own data, or on a fresh value at a copied ciphertext |
| answer to an objection | $`\sigma_i`$, the objector's spare key | the objector is corrupt | the same bytes |
| parts, in ten rounds and the folds | the node, group and block | pads of the group, which read node and group; with V4 the seal | at the same node and group the same bytes; at a node off the used chain, uniform values (Lemma 2 (b)) |
| tokens (V4) | pad key, node, $`S`$ | nothing | fresh strings that open a seal only beside all others of $`S`$ |
| tags of an echo or a vote; signatures in their place | the statement | keys that are never shown | a tag on another node, which counts twice and is paid by the budget |
| shares of the ends | the node | $`h_{\rm lock}`$ tags | nothing: no second node closes (Lemma 2 (a)) |
| $`\sigma_i`$ | link seed, $`v_i`$, task, $`\mathit{sid}`$ | $`h_{\rm vote}`$ votes | the tape of a batch that is never used (Lemma 2 (c)), and no key of a tag between honest parties |
| shares of $`\mathbf{E} - 1`$, or of $`\rho`$ | the node, which holds $`M'`$ | $`h_{\rm use}`$ tags of locked members; for a later set of attempts, $`2f + 1`$ tags on the opening before | nothing: one message a place (Lemma 2 (d)) |
| shares of $`\psi`$, $`\psi'`$, of masks on a band, or of $`\mathbf{t}`$ | the node, the stored share | $`2f + 1`$ tags on the opening before | the same bytes, since openings are true |
| shares of $`\mathbf{m}`$ | the node | the member's own test on true values | the same bytes |
| certificate, acknowledgement, the bare end of a step | the name, true values, whether the disk holds a name | nothing | the same text, or a refusal to store twice |
| signed approval | the record, the key, $`M'`$, the caller | nothing | an approval, which counts for the party |
| gift | the node, the stored share | $`h_{\rm use}`$ tags; a stream under the link that reads the node | the same bytes |
| "lacks", "declines", a count | tags received, the caller | nothing | what the adversary sent, or an approval |

The [seven requirements](../security/randomness.md#implementation-requirements) of the general analysis are met as follows.

- *Late coins.* No step draws after the hello. The coins of a signature hash the master seed, a hedge and the text, so a twin that signs the same text in the same call repeats the signature.
- *Labels.* The draw $`v_i`$ is never sent, and each value that comes from it has a label of its own.
- *Aborts in the clear.* Complaints, void attempts and failed checks read public values or the adversary's own. The public test runs on one chain.
- *Disclosure.* It needs (B3), and V1 keeps the keys of tags out of it.
- *Blame.* No name rests on a tag (section 7).
- *Leaving early.* Each message has an echo of its own, and openings between two echoes are true whoever has left.
- *Later corruption.* Adaptive corruption is [proved](resets-lift-gyre.md#2-the-theorems) (Theorems 1 and 2 there), with each member that is ever corrupted counted in $`c`$.

## 5. Proof of Theorem 1

Games 0 to 8 are those of the printed Theorem 4, and games 9 to 12 are steps 1 to 9 of the printed Theorem 3. Each game says what changes. Two lemmas carry the change, and each holds at every moment of a run up to the first stop, with the counts $`c`$ and $`e`$ of that moment.

### 5.1 From real links to ideal ones

| Game | As printed | What changes | Cost |
|-|-|-|-|
| 0 | the real game | it has the moves and the budget of section 2 | |
| 1 | one process for each hello | Equal draws no longer stop the game. Stop if two different inputs of honest processes give one nonce, or one link seed. The chance is counted in game 3, where these values are fresh. | $`(N_P^2 + N_L^2)/2^{512}`$ |
| 2 | digests | Nothing, but for its last sentence: now all processes that join one pair $`(\mathit{sid}, i)`$ have one link seed, draw and task, since $`\mathit{sid}`$ fixes the nonce. | as printed |
| 3 | seeds | Link seeds are values at the second half of the master seed, which has 32 bytes and an address. Each distinct input gives one fresh value, also where the adversary chose the draw. | as printed, since a call has one label; the term for the fresh bytes falls away |
| 4 | signatures | $`\mathcal{F}_i`$ keeps each signature under its hedge and digest, and repeats it on the same pair. | as printed |
| 5 | no failure | nothing | as printed |
| 6 | lasting keys | Every process of $`l`$ uses the oracle, at most $`f`$ times for each test or delivery of gifts that it takes. No honest process objects to an honest dealer, since that dealer has one header in the batch (Lemma 1 (a)). So spare keys, and the tags of their pairs, serve only pairs with a corrupt end. | as printed |
| 7 | hidden keys | The key of tags between honest parties is a value at $`K^\ast_{li}`$, and is never shown. A corrupt dealer that copies $`\mathit{ct}_{li}`$ makes $`i`$ read a fresh value, at an input that names that dealer. | as printed |
| 8 | tags | Stop if any honest process accepts a tag from an honest $`j`$ that no process of $`j`$ made for its party, also after that party has disclosed. This is the step that fails without V1. | $`N_T/2^{256}`$ |

The *ideal game with copies* is the ideal game of the printed Theorem 3 with three changes. An honest hello is a draw, and all processes on that draw read one dealing in each batch. A pair has one table of pads. And a statement counts for a party once one of its processes has made it, also after a disclosure. The simulator of the printed Theorem 4 plays game 8 inside it with no other change: it copies an ideal process where the adversary copies a real one, repeats a string that it has shown when a twin sends it again, and at a disclosure sets no tag between honest parties.

**Lemma 1 (one state at a node).** (a) All processes of an honest $`i`$ in one batch have the same $`\sigma_i`$, header and parcels. (b) Those that hold one node and have not complained have the same points, ready attempts and share of $`\mathbf{s}_1`$, and the same place in the program unless one has voted. (c) So at that node they send the same part for each group and block, the same statements, vectors and gifts, or nothing.

*Proof.* (a) One draw gives one batch seed (game 2). The dealing reads $`\sigma_i`$, the task, the list with its objections and the links, which the link seed and the record fix. (b) A node fixes its chain down to $`\mathit{sid}`$, $`P`$ and the headers. A header's digest fixes $`\kappa_{ji}`$ and the item, and $`\kappa_{ji}`$ fixes the key, whichever encapsulation carried it. Later values are linear maps that read absorbed values.

For the share, induct on names, outside the stop L1 below. A name from key generation hashes the node at which the share was taken. A newcomer decodes $`2f + 1`$ vectors signed on one node, of which $`f + 1`$ are honest and so the true ones. This reads no rule on one name for each seed, so older disks do not touch it. (c) No step draws, and local inputs only start or stop a step. $`\square`$

### 5.2 Quorums

An echo *closes* at a node when an honest process counts its quorum there. After games 4 and 8 that many members are then corrupt or have tagged the node. A group *closes* at a node, for a block, once each of its honest members has sent its parts there. All honest processes of a batch form the same quorums, since $`\mathit{sid}`$ hashes the list and the task, whose record fixes the byte. Each process counts distinct members of its own $`P \subseteq M`$, so two such sets of sizes $`a`$ and $`b`$ share $`a + b - m`$ members, and a good one if $`a + b - m \gt c + e`$.

**Lemma 2 (one chain).** Work outside the stop L1 below, and let a batch be used and keep its budget. If it has products, let $`V^\ast`$ be the node at which the first process to count the echo of a use closed the echo of B.4; each answer that a process computes counts as sent, but for the shares of step 4 of A.7 and step 5 of A.9 (answers of kind 10), which count only when sent. (a) That echo closes at no other node. (b) Each group that closes, at any time, closes at a node $`V \preceq V^\ast`$. (c) No honest process discloses, before or after the use. (d) The nodes at which echoes of a use close lie on one chain, one for each place. Each node at which an honest share of a use leaves lies on it, and each opening on it is true.

*Proof.* (a) By (B1), $`2h_{\rm lock} \ge h_{\rm lock} + 2f + 1 \gt m + c + e`$. A good member tagged both nodes, and a chain has one node at this stage. (b) The group has $`2f + 1`$ members, so by (B1) a good member sent parts at $`V`$ and tagged $`V^\ast`$. Both lie on its chain, and parts come before the echo. (c) By (B3) a good member would be among the voters and among the locked members that echoed a use.

(d) By (B2) a good member tagged any two such nodes, so they lie on one chain, which has one of them at each place. Above such a node a process moves on by robust openings. Its $`2f + 1`$ tagged points hold $`f + 1`$ honest ones on the same node, which are the same bytes at all twins (Lemma 1) and fix the true value. So all honest processes absorb the same vectors and reach the same verdicts up to the next message. $`\square`$

Items (a) to (d) replace steps 1, 5 and 7 and the first half of step 9 of the printed Theorem 3. The large quorum $`h_{\rm lock}`$ is needed at the lock and nowhere else, the step at which each closed group must have a good member in common with the echo of B.4.

### 5.3 The ideal game

*Game 9: luck (steps 2 and 6).* Stop at L1, if $`f + 2`$ honest members pass one header on points that fit no polynomials of degree $`f`$, and at L2, if an honest process locks on a doomed chain. Both steps hold as printed, for each input of $`G`$. The points of a member under a header are the same at all its processes, so the sets of members are the same, and twins only add inputs, which $`Q`$ and $`a`$ count. A node at which a group or an echo closes has $`f + 1`$ honest members that passed, which define its true values. The cost is $`((f + 1)Q + Na)\varepsilon_0`$. From now on $`V^\ast`$ holds only true values.

*Game 10: lazy pads (step 4, exact).* Take a node, a group and a block. An honest member's parts are drawn uniform when they first leave, unless all other honest members of the group have sent theirs. In that case they complete the sum, which is the true value at that node less terms that the points at $`C'`$ fix. A twin repeats the stored parts (Lemma 1 (c)). At the first disclosure in a batch, all its pads are drawn to fit what was sent. This is exact: the group has $`f + 1 \ge 2`$ honest members, the pads among them serve only this triple, and together they are uniform among the vectors with sum zero.

Until a disclosure, the view reads the honest polynomials through the points at $`C'`$, the values $`\Sigma`$, the sums of closed groups, the ends at closed echoes and the shares of a use. A test on any branch passes for an honest dealer, and reads what the adversary sent for a corrupt one.

*Game 11: redrawing (steps 3 and 8, exact).* At the first use of a batch, draw its ready values afresh. Fix the view at that moment. By Lemma 2 nobody has disclosed, each closed group lies below $`V^\ast`$, and the ends have opened only above $`V^\ast`$. By L2 all sums on the chain are true, also those that no group has shown. So the honest polynomials are uniform among those that fit the points at $`C'`$, the values $`\Sigma`$, the absorbed sums and the ends. Step 3 makes the tape uniform, since a doubled dealer's rows are as hidden as a good one's, and the bijection of step 8 acts on this set.

Later messages do not read what it moves. Off the chain no group ever closes, so parts there stay uniform. On the chain a late group completes to a sum that is absorbed already. L1 reads only the points of corrupt dealers, and L2 cannot fire again in this batch, by Lemma 2 (a).

*Game 12: use (step 9).* By Lemma 2 (d) each attempt meets one $`\mu`$ and one challenge, and a share of $`\mathbf{m}`$ leaves only after the test on true values. Each honest share is the interpolation of the opened value and the points at $`C'`$, the same at all twins. A batch of key generation opens one $`\rho`$ and one $`\mathbf{t}`$, so the guess costs $`N_G`$. Each message that is sent to the online game has $`h_{\rm use} - c \ge T - \lvert C \rvert`$ honest echoes at one place.

Gifts leave at one node, so each stream hides one vector. Several names under one seed come from resharings with fresh $`\mathbf{v}_k`$ each, or from key generations, which $`N_G`$ counts. The reduction sees every draw and copy, and stops where the budget breaks. $`\square`$

*Free fields.* The bytes behind a link seed, the draw $`v_i`$ and the hedge of a signature enter hashes beside a secret (games 1, 3 and 4). A corrupt party may show any ciphertext, link key or spare key, also a copy, and honest processes then read known keys or fresh values (games 6 and 7). Game 10 bears all groups and sums, at each node, and section 5.4 each $`S`$ that passes. An objection moves a pair to the rule of the base only under its maker's signature on both names, so only where an end is corrupt (games 4 and 6). A refused delivery tests public values, signatures, tags or the fit of gifts, which the simulator computes as printed, and $`N_T`$ counts the tags.

The proof reads the circuit only through the printed Theorem 2, and the verdicts only as functions of true values. So band opening and the strong form carry over, with a signature released when the first honest share of its mask leaves.

### 5.4 Sealed rounds

Add two rows to the table of keys. A token is a value at the pad key. The *seal key* at the address $`(\mathit{sid}, i, V, S)`$ is the sum of the tokens, and is hidden until it is *out*: each honest $`j \in S \setminus \lbrace i \rbrace`$ has sent its token, or a member of the batch has disclosed. Such a $`j`$ exists, as $`h - 1 \gt f`$. While one token is unsent the key is uniform, so game 7 covers calls at it within $`Q/2^{256}`$. Call a part *visible* once it has left under a seal whose key is out, and let a group close once the parts of all its honest members are visible.

Lemma 2 (a) and (c) now follow from (B2). In (b), take an honest member $`i`$ of the group and its set $`S`$. All of $`S`$ and $`i`$ are corrupt or have held $`V`$, which makes $`h`$ distinct members of $`P`$ by the tests on $`S`$, and (B2) gives a good one that also tagged $`V^\ast`$. In game 10 a sealed part is drawn uniform. When its key comes out, the part below it is drawn by the rule for pads, or taken from the store if it was visible under another $`S`$, and the stream is set to the difference. The stream has one use, since it reads node, set, group and block, and nobody has read it before. Nothing else changes.

### 5.5 Quantum queries

The steps are those of Theorem 5. *Step 1* takes three uses of the hiding rule, in this order: the second halves of master seeds ($`\eta = 2^{-256}`$, cost $`x`$), then link seeds ($`x_0`$), then batch seeds ($`\eta \le N_P/2^{512}`$, the new root). After each use the next seeds are values that only honest code reads, so they are drawn ahead as one list, in the order of distinct inputs. *Step 2* stops at equal nonces or link seeds from different inputs. *Step 3* takes two uses of the rule, each at the cost $`x`$, since an entry can be set to a value drawn ahead [only after its key is hidden](resets-lift-gyre.md#5-proof-of-theorems-2-and-3). The first hides the keys of the printed step. Tag keys under links are then values that only honest code reads, so the second use draws one ahead for every address $`(\mathit{sid}, l, i)`$, sets it under the hidden link key and hides it. Honest processes that join $`\mathit{sid}`$ read a key of tags at one input, which the record fixes, and it leaves the hidden set only if an end is corrupt.

With V4, the first use has hidden the pad keys too. So until a disclosure only honest code reads the entry behind a token between honest members, and the second use also hides a seal key that is drawn ahead for every address. If $`i`$ seals while the key is hidden, the last honest token is set to fit it. If all honest tokens leave first, the drawn key is dropped unused. Tokens read $`S`$, so addresses share no token, the set only shrinks, and no honest process tests such a key. So $`\eta`$ stays $`2^{-256}`$. *Step 4* counts the calls of copies in $`n`$. *Step 5* is classical, and takes Lemmas 1 and 2 and games 10 to 12. The first table at a seal key counts as a message at the moment when the key comes out. $`\square`$

## 6. The budget is exact

**Theorem 2.** Take V1, any quorums as in section 2, and $`c \le f`$, $`c + e \le m`$. An adversary with $`c`$ corrupt members and one copy of each of $`e`$ honest ones gets $`\mathbf{s}_1`$ from one batch in each of these cases.
- (i) (B2) fails, and two messages are approved.<sup>proof</sup>
- (ii) (B1) fails, rounds are not sealed, and one message is approved.<sup>[proof](resets-lift-gyre.md#7-the-budget-is-exact)</sup> The proof needs a matrix of full column rank at each root, which fails for under $`2^{-37}`$ of matrices,<sup>[computed](../code/calc/security/resets-lift-gyre.py)</sup> and with band opening an attempt that passes. With short masks the plays on the crate forge at (4, 3, 1) and (7, 5, 2).<sup>[measured](../code/experiments/attacks-gyre/tests/copies.rs)</sup>
- (iii) (B3) fails, and one message is approved. The key is then in range under $`\mathbf{t}`$, and signs.<sup>[proof](resets-lift-gyre.md#7-the-budget-is-exact)</sup> It comes with chance over 0.87, and over 0.97 at 17 of 25. With short masks the plays on the crate forge at (7, 5, 2) with $`c = e = 2`$.<sup>[measured](../code/experiments/attacks-gyre/tests/copies.rs)</sup>

*Proof of (i).* Copy after the lock, and split the good members in two. Each side has $`h_{\rm use}`$ members, closes its echo and opens $`\psi`$ to the coordinator. This is [Claim 2](../security/randomness-gyre-chain.md#security-under-the-rules), and it needs no corrupt member. $`\square`$

*For (ii)* see [Proposition 5](resets-lift-gyre.md#7-the-budget-is-exact), which takes round 4 and chosen false roots.

*For (iii)* see [Proposition 6](resets-lift-gyre.md#7-the-budget-is-exact), which counts the chance of a second solution.

The table shows these attacks, or *plays*, run on a copy of [the crate](../code/gyre/README.md) to which [attacks-gyre](../code/experiments/attacks-gyre/README.md) adds the variant's rules from [its tables](../code/experiments/attacks-gyre/variant). There quorums and the count of copies are settings of a play, not a byte of the purpose, and rounds are sealed in signing alone. A copy is a second process on the same disk, draw and inputs. Each cell came out as printed, and each key gave a signature that the stock verifiers take.<sup>[measured](../code/experiments/attacks-gyre/outcomes/copies.txt)</sup>

| Play | $`(m, T, f)`$ | Key or share recovered at $`(c, e)`$ | Play fails at $`(c, e)`$ |
|-|-|-|-|
| a twin discloses, and tags are made from its seed | (3, 3, 1), (5, 5, 2), (7, 5, 2) | tags of the specification: (1, 1); (0, 1), a share; (2, 1) with all quorums at 6 or 7, and (0, 1), a share, with quorums at 5 | V1, each of these settings: the twin locks, and its echo of the use does not close |
| split views | (4, 3, 1) | quorums 3: (1, 1) and (0, 2) | quorums 3: (0, 1); quorums 4: (1, 1) |
| split views | (7, 5, 2) | $`h_{\rm lock} = 6`$: (2, 2); $`h_{\rm lock} = 7`$: (2, 3) | $`h_{\rm lock} = 7`$: (2, 2), with one good member misled or none |
| split views, sealed | (7, 5, 2) | $`h = 6`$: (2, 3) | $`h = 6`$: (2, 2); $`h = 7`$: (2, 3) and (2, 4) |
| five groups on one false view, $`h = 7`$ | (7, 5, 2) | a seal that does not read the group: (2, 4) | V4: (2, 4) |
| two messages | (7, 5, 2) | $`h_{\rm use} = 5`$: (2, 1) and (0, 3); $`h_{\rm use} = 6`$: (2, 3) | $`h_{\rm use} = 6`$: (2, 1) and (2, 2) |
| votes with a use, $`h_{\rm use} = 6`$ | (7, 5, 2) | $`h_{\rm vote} = 5`$: (2, 2) | $`h_{\rm vote} = 6`$: (2, 2) |

The fifth row shows why a seal reads its group. With four honest members on the false view, four groups of three give $`4v + 3s`$ for the value $`v`$ and the sum $`s`$ of their seals, and one group of all four gives $`v + s`$.

## 7. Blame and progress

**Theorem 3.** Take V1 to V3, or V1 to V4 with $`f + e_0 \lt T`$, and the premises of [the theorems on progress](gyre-progress.md#1-model), the rules of Table 1 there among them, as [section 7 there](gyre-progress.md#7-the-variant-for-cloned-processes) reads them. Add these premises: the coordinator follows B.7 with Table 2 of this file, and so opens no $`\mathit{sid}`$ twice, does not restart while a batch is open, all honest parties hold the sharing and answer in time, each message has a transferable approval, members take deliveries, and newcomers gifts, from this coordinator alone, some listed member has a new $`v_i`$ in each batch, and at most $`\min(f, N - T)`$ parties are faulty. No party is then doubled in the sense of section 2, but it may have twins. Count such a party as faulty once no reply for it comes within the wait, or a reply that the coordinator's host passes for it comes from a process that lacked its caller's approval of a message asked on the predicate or has not taken all messages before the last numbered one sent to the party, or is a refusal to store what a twin has stored. A party with one process that lacks such an approval is faulty too. Each used batch of the key that this coordinator does not run keeps its budget. All claims hold up to the terms of its proof, among them $`N_PQ\delta`$ for a sought failure.<sup>[proof](gyre-progress.md#7-the-variant-for-cloned-processes)</sup>
- (a) While at most $`f`$ parties lie, however many are silent or have twins, no honest party is named that runs one process, answers in time and holds these approvals, and no replay names an honest party with twins.
- (b) Each batch that fails names a faulty party, or drops one that says it has erased the name, so at most $`fk`$ fail if $`k`$ are open at a time.
- (c) A batch with at most $`m - h_{\rm lock}`$ faulty members fails only as in the specification, by a missing dealing that leaves the tape too short, a complaint, an unanswered objection or a false part, or with V4 by a false token. After the lock no step fails with at most $`m - h_{\rm use}`$ faulty members.

Compared with the specification, the variant gives up three things. A replay no longer names the sender of a false tag; the specification names that sender only in a batch that fails for another reason. A batch can fail after the lock if more than $`m - h_{\rm use}`$ members stop, and the message then goes to another batch without them. Where a quorum is above $`T`$, one member that claims to lack tags draws the two rounds of signatures at each echo and each opening without being named. In addition, a party whose twins answer in turn can be named as silent, and as a liar if a stale twin gives its count of messages. On the crate with the variant's rules added, such a party was named both ways at 5 of 7, and not without the copy; one member that claimed to lack tags drew signatures at both echoes and both openings of an attempt, with no name; and a batch failed after the lock beside two members that stopped.<sup>[measured](../code/experiments/attacks-gyre/tests/copies_blame.rs)</sup>

A list capped at $`T + f - e_0`$ members, with quorums at $`T`$, has a budget equal to that of V2, but blame after the lock is lost. When that many members are listed, the honest ones may number fewer than $`2f + 1`$. This lets $`f`$ cheaters lock and send false shares, leaving no $`2f + 1`$ vectors that agree, no seed to show and nobody named. The same limit applies to the specification when $`N \le 3f`$ and more than $`N - 2f - 1`$ parties cheat.

On the crate with the variant's rules added, at 5 of 7 with $`e_0 = 2`$, two senders of false shares were named and the batch signed, where a list of five failed three times with no name. The second rule of V2 is needed, and so is the first, or a weaker one that asks for signatures once fewer than $`h_{\rm use}`$ members went on. Without them, three batches in a row failed with no name beside two members that claimed to lack the tags of an opening (each batch signed one message first), or two that declined an approved message. With them each case cost at most one batch and named the cheaters. A key generation with two members that stopped at the echo of its use passed the lock twice, which only the third rule allows; [Theorem 3 (b) on progress](gyre-progress.md#7-the-variant-for-cloned-processes) covers that rule, and the toy of Table 3 plays it.<sup>[measured](../code/experiments/attacks-gyre/tests/copies_blame.rs)</sup>

[A toy](../code/calc/variants/gyre_twins_inputs.py) that mounts the attacks of Table 3 tests the rules of Tables 1 and 2. It computes over a prime field of 31 bits with one fold of the check, an ideal KEM and ideal signatures, and each response is the nonce plus a scalar times the key. In place of the slots of A.3 it has a product for each pair of nonce bits, and this product carries the last step of the plays on split views, which [section 6](#6-the-budget-is-exact) plays on the crate's circuit.

**Table 3.** Plays of the toy at 5 of 7 with $`f = 2`$ and $`e_0 = 2`$, unless the row says otherwise. Each works with the rule of its row dropped. Those on Table 1 keep the budget of the byte that the callers, or the verifier, had noted, but for one that says so.<sup>[measured](../code/calc/variants/gyre_twins_inputs.py)</sup>

| Step | Rule dropped | What showed | Twins |
|-|-|-|-|
| label, purpose | both tests on the range ($`e_0 = 5`$, nobody corrupt) | a move loses the key | none |
| | the noted byte; both tests on a purpose with no byte; $`e_0`$ in the hash; the byte at a verifier | the key, from two messages | 1 |
| | the option in the hash | the key, from split views | 2 |
| link seed; hello | the hedge; the link seed beside $`v_i`$ | the key | none |
| task | V1 from the record | the key, by forged tags | 1 |
| | no key generation under a seed with a name, if all sources repeat (outside the budget) | the key, from a disclosure | 5 |
| | the byte of the old record | the key, from gifts together with a disclosure | 1 |
| list | the signature of an objection; the dealer in it | the key, by forged tags | 1 |
| | $`\lvert M \rvert`$ in the quorums ($`B = 2`$, which shrinks to 1) | the key, from two sets of dealers | 1 |
| tags | keys under links; apart from the mask on $`k`$; not shown at a disclosure | the key, by forged tags | 1 |
| | $`\mathit{sid}`$ in a statement; in key, tag and statement together | the key, from signatures on the votes of an older batch; from their tags | none |
| rounds under V4 | $`S`$ in each request; its size; distinct members; the seal; node, and sender with receiver, in a token; the block in a seal | the key, from split views | 2 |
| | the group in a seal, at $`e_0 = 4`$ | the same | 4 |
| quorums | $`h_{\rm lock}`$; $`h_{\rm vote}`$; $`h_{\rm use}`$; distinct senders; senders inside $`P`$ (5 of 8) | the key | 2; 2; 1; none; 2 |
| links, life of a process | one link at a member; at a newcomer; signing after the last reply | four honest holders and no further batch; two names among newcomers; a false name | none |
| *Coordinator:* open | no $`\mathit{sid}`$ twice, if all sources repeat (outside the budget) | the key | 5 |
| counts | the quorum of the step; $`2f + 1`$ for an opening | a false name; a purpose spent with no key | none |
| tokens | no named member in $`S`$; no dropped one | a batch fails with one silent member, or one bare end | none |
| | the same $`S`$ again (5 of 6); the count of tokens | five, and six, batches fail with no name | none |
| | tokens with no part (6 of 7, $`f = 1`$, $`e_0 = 0`$); in rounds of B.3 only; the two grounds | a false name | none |
| first rule | asking at once; reading the replies to the lock; names for a false signature, and for a bare end in key generation | six batches fail with no name | none |
| | holding the relay; a bare end at the lock | a purpose spent with no key; all members leave the list | none |
| | a bare end in a signing; nothing for an older lack ($`e_0 = 1`$) | a false name; a purpose spent with no key | none |
| second rule | names at a vote, at an echo, and for declining an approved message | six batches fail with no name | none |
| | each of the four grounds; the test of an approval | a false name | none |
| third rule | the further batch; dropping gifts; the stored mark | a purpose spent with no result; two names among newcomers (twice) | none |
| replay | answers first; no tags; quorums as met; no lack | a false name | none |
| | tokens compared | six batches fail with no name | none |

## 8. Gyre on an untrusted log

In this section we prove [Claim 1](../security/randomness-gyre-chain.md#security-under-the-rules) of the analysis of bad randomness for [Gyre on an untrusted log](../specs/gyre-async.md), at the quorum $`h = T`$ of rule R7 and to the extent that [the printed proof](gyre-async.md) goes. No change is made to the specification. In that analysis, rules 1 to 3 are the derived keys, salts and nonces of A3 and the silence rule of D13. Rule 4 places a duty on links, and, like the printed proof, this one assumes ideal links.

### 8.1 Game and theorem

The game is that of the printed Theorem 1, under Few and Exact, with duty 6 of the specification's section 8.2 and the clause of duty 7 on fresh bytes dropped. Identity keys and storage seeds are drawn soundly. The adversary supplies every later draw: lives, the 64 bytes $`x`$ of a join, and the randomness of identity signatures. It copies running processes at will, and processes of one party in one session are *twins*. No rule writes to a disk, so a restored disk is a restart. Operators keep their other duties, on records that lie outside disks and memories. Frames between honest parties stay private and authentic, and the adversary also learns whether two frames of one name have equal bodies, as a deterministic cipher under copied keys would show.

*The rule on answers.* Each leaf in an answer is preceded by a u32, the count of values of $`\mathbb{F}_q`$ in its slice, and an answer is refused whole if a count is not the one that the ask and the own header give (A5, A12). The proof needs this rule. An answer does not name its ask, so a twin can be handed the answer that was made for another twin. With no count, leaves then parse shifted, and whether the answer is refused whole reads bits of a hidden $`k_l(h)`$. The twin's forwards show the outcome. At 67 of 100, with 99 members listed, statements of corrupt members steered this outcome to a whole key $`k_l(0)`$ from 2,000 answers in one run, with no echo, on a set $`\mathcal{Z}`$ that marks have steered (D3), in a model of bytes with no count. With the counts all 2,000 were refused on a public count.<sup>[computed](../code/calc/security/randomness-gyre-shifted-answer.py)</sup> Such keys open the shares of honest dealers.

An honest position is *good* in a session as long as its processes have echoed at most one hash under each name of a hold (R7), and *doubled* otherwise. A position at which one process joins, and is not copied until it erases the session, is good by R5 and J4.

Let a session have $`M`$ members, $`n_c \le f`$ corrupt ones and $`e`$ doubled ones. It keeps its budget while $`n_c + e \lt 2T - M`$. The game ends with no win when a session in which an honest process holds a hash breaks its budget. Let $`n_d`$ cap the distinct dealings that processes of one party make under one sid and number $`b`$. Let $`\mathsf{Adv}^{\mathsf{sig}\ast}`$ be forgery against ML-DSA-87 by an adversary that picks the signer's randomness, which the secret $`K`$ of FIPS 204 hedges. Write $`q_{\mathbb{K}}`$ for the size of $`\mathbb{K}`$, at least $`2^{275.9}`$.

**Theorem 4.** For all $`H`$ and ExpandA, a classical adversary in this game forges with chance at most

```math
N_G B(Q_s) + N_C \mathsf{Adv}^{\mathsf{hide}} + N'_C 2^{-1742} + N_{\mathrm{id}} \mathsf{Adv}^{\mathsf{sig}\ast} + Q_h \bigl(\varepsilon_e + 2^{-256} + 2n_d/q_{\mathbb{K}}\bigr) + Q_h^2 2^{-505},
```

where $`Q_h`$ counts the calls of copies too. The strong form and the printed Theorems 2 (true shares) and 3 (no false blame) hold in the same game.<sup>[proof](#82-proof)</sup>

The term for equal lives in the printed bound is gone, and one term for twin dealings is added, which stays below $`Q_h2^{-256}`$ up to $`n_d = 2^{18}`$. The budget does not cap $`n_d`$, since twins that deal apart and echo one hash leave their position good. At 17 of 25 the term passes $`Q_h\varepsilon_e = Q_h2^{-247.3}`$ from $`n_d = 2^{28}`$ on.<sup>[computed](../code/calc/terms/graupel_long.py)</sup> [Claim 2](../security/randomness-gyre-chain.md#security-under-the-rules) shows that the budget is exact on a false log with one corrupt member or more. With $`M`$ picked by the log, a full list tolerates no copies: at 17 of 25 with $`f = 8`$ it leaves $`e = 0`$. As a variant, let R7 hold on $`h = \max(T, \lfloor (M + f + e_0)/2 \rfloor + 1)`$ echoes, with $`e_0`$ fixed in the deployment identifier ns. The proof below needs the overlap of two quorums only in the printed Lemma 2, so the budget becomes $`n_c + e \lt 2h - M`$, which holds for $`e \le e_0`$. A list then needs more than $`f + e_0`$ members, and progress needs $`h`$ steady ones.<sup>sketch</sup> The theorem takes links as ideal, asks that the premises Time and Choices hold for all twins jointly, and makes no claim about later corruption or about progress with copies. [Section 8.3](#83-open-steps) collects these steps.

| Message of an honest member (Table A2) | A function of | Leaves under | A twin shows |
|-|-|-|-|
| hello, ask, report, note | public state | nothing | other public state |
| deal: header, key, item | seed, $`x`$, sid, held DEALs, $`b`$, $`\mathcal{Z}`$, the stored share | streams, $`\chi`$, the masks of its proof | the same bytes, or a dealing on independent keys |
| answer, forward | a dealing, the places asked | leaf $`h`$ of $`l`$ goes to $`h`$ and then to $`l`$ | other leaves at its own place; $`C`$ gets at most $`f`$ points of a key |
| statement | frames taken, tests | nothing | other headers and verdicts, each true for one process |
| echo | the first valid input | nothing | a second echo, which the budget pays |
| complaint, help, relay | a corrupt dealer's bytes | a held DEAL and a conviction | what the adversary sent |
| parts | held DEAL 1, true values | pads under counted headers | the same bytes |
| sums of a king | parts taken | nothing | the true values plus other errors of the adversary |
| check, its proof | the held digest | $`\nu`$, masks | the same bytes |
| vector, salt, proof of box M | seed, held DEALs, true values | zeros, $`\phi`$, masks, a derived salt | the same bytes |
| ends | the held proof | masks | the same bytes |
| up, down, points, give | held decisions, true values | the gate R8 | the same bytes |
| acknowledgement | seed, sid, the true share | a derived nonce and pad | the same bytes, apart from the signature |
| endorsement, signature | held decisions, true values, a received signature (C5) | nothing | the same text, or a signature that it was sent |

### 8.2 Proof

We go through the lemmas, hops and games of [the printed proof](gyre-async.md), under their numbers there. One lemma on twins is new. "Honest member" now means any process at an honest position.

*Stops.* LIFE is dropped. SIG is paid under chosen randomness. A new stop SAME fires if two distinct dealings under one sid, $`b`$ and dealer have an equal hidden value at one place. FIND may now meet any of $`n_d`$ hidden values under one name. A call fires it with chance at most $`\max(n_d/q_{\mathbb{K}}, 2^{-256})`$. A dealing makes a call for each of its hidden values, so SAME costs at most $`Q_hn_d/q_{\mathbb{K}}`$.

| Printed step | What changes |
|-|-|
| Lemma 1 | (a), (b) and (d) stand. (c) is dropped, and the rows below replace each of its uses. |
| Lemma 2 | Two sets of $`T`$ echoes share $`2T - M \gt n_c + e`$ members, so a good one, and one hash is held. (b) and (c) stand. In (d) a held proof of an honest prover was made by one of its processes. |
| Lemma 3 | It speaks of one process at a time, and stands. |
| Lemma 4 | (a) counts statements inside one entry, and stands. In (b) each good was signed by a process at which key, item and path passed. (c) now says that a process of $`i`$ made the counted header, on the held DEALs. The silence rule can bind, and each process of $`i`$ that uses points or pads of its own dealing $`b`$ has made this header. |
| Theorem 3 | The counted header is a true dealing of a process of $`i`$, and the argument reads only that header. |
| Lemmas 5, 6 (a), 8, 14 | They read calls of $`H_e`$ and what these fix. Some $`f + 1`$ goods outside $`C`$ exist as printed, each from a process that passed. An honest family is the one under the counted header, which the held DEAL fixes before the call. |
| Lemma 6 (b) | The four sources of points stand. A dealer's own points lie on the counted family by D13. A twin with another own header uses only what it rebuilds or decodes under the counted one. |
| Lemma 7, Shape, Lemmas 11 to 13 | Each is an induction on events at single processes, from held decisions and true values. "A copy has other sids" is no longer needed: a twin holds the same MSG, and counts sets on the same true values. FIX is held once, so one set of shares is revealed. |
| Lemma 9 | The adversary chooses which of a dealer's dealings counts. Nothing reads their values at 0 before the first hold (hop 3), so the counted rows are uniform. |
| Lemma 15 | (a) to (c) count parties and approvals, and stand. In the sketch (d), processes take the place of lives. |

**The twin lemma.** Outside the stops, two frames of one name from processes of one honest party have equal bodies, if the type is part, check, vector, proof, end, up, down, points or give. Two dealings under one sid, $`b`$ and dealer are equal, or have independent keys.

*Proof.* By the printed Lemma 7 the points, parts, checks, vectors and ends are those of the true polynomials, on one list. Pads read keys under counted headers (K2, D13). A check reads the one held digest. A salt is a function of the seed, the vector and the member's point of $`\iota`$ (M1). This point lies on the families of the held DEALs, like each point in use, so call 0 of a proof of box M has one input. Masks come from held DEALs, so each prover has one chain for each step and run. The inputs of hedge hold $`x`$, the earlier DEALs and $`\mathcal{Z}`$. The plan and the stored share are fixed by sid and these DEALs, and the keys fix all else in a dealing (D3). $`\square`$

The salt must read nothing that twins can hold apart. If it read $`x`$, each twin would send a new proof under the same masks, a party would still count once as doubled, and at most about $`2^{16}`$ twins would give the key within the budget, scaled from runs at four sizes.<sup>[measured, scaled](../code/calc/security/randomness-gyre-log-salt-copies.py)</sup>

*Lemma 10, and steps of the first run after a fallback.* One twin may fall back while the other starts later steps by box K. So the frames of both runs of a step can leave in any order, also after MSG. The printed simulator does not read the order. Items 1 and 2 read values of DEAL 1 and items 3 and 4 those of later DEALs, each with one use, so the two runs are independent given the step's true values and the points at $`C`$. By the twin lemma each value is drawn once and repeated.

Parts are drawn lazily, as in game 10 above: a member lacks a key only from a corrupt dealer, and whichever honest parts leave show their sum once all have left. Each set of masks opens under one chain, by Lemma 2 for a corrupt prover and the twin lemma for an honest one. A king's sums are true values plus errors in corrupt parts, for each twin apart. True values show from the first honest start in either run, as game 4 allows.

*Repair.* An honest dealer is never convicted, so no honest complaint, help or relay concerns any of its dealings, counted or not. A member that got an uncounted header rebuilds under the counted one from leaves that reach no other member but their forwarders. Twins of a dealer may answer more asks than one process would, but leaf $`h`$ of $`l`$ still goes only to $`h`$.

On a corrupt dealer all frames of repair follow from what the adversary sent. Two twins that relay from different helps send the same slice, outside LUCK. If one twin passed under the counted header, each valid stub of its position is true, so the other cannot convict by its own rebuild. If neither passed, one may rebuild while the other complains on other leaves. Outside LUCK both end on the family, and the second lacks the key and holds back parts.

*Answers.* Twins of an asker can ask apart, and each can be handed the answer to the other's ask. Each item of an honest dealer's answer is read from where its writer began it: flags, statements and counts are public bytes, a statement ends where its own options say, and one count gives one shape of leaf (A5). So the answer is read or refused whole on public data alone. A leaf that is read at another position fails outside COL, since its path ends in the key hash of another member. One for a member outside $`C`$ that is read under the header of a twin dealer fails outside COL and SAME, also in a forward that D14 tests under the counted header. The calls of these tests count for COL in hop 1, and are dropped after it. For a member of $`C`$ the test reads nothing hidden, and runs as it is. No other frame is read by the receiver's own state: deals and forwards carry their header, complaints, helps and relays concern corrupt dealers alone, and counts of values follow from held decisions and true values (Shape).

*Hops.* Hops 0 and 1 stand, with LIFE dropped and SIG paid as above. SAME is paid beside FIND in hop 2, in the game that tests neither. Once COL is paid, hop 1 drops the test of a leaf at another member's position. In hop 2 a name of hedge has up to $`n_d`$ entries, each fresh, since the call holds the storage seed. A name of salt, share-nonce or share-pad has one entry, by the twin lemma and Lemma 13 (c). Hop 3 runs for each distinct dealing apart. Each has its own $`\chi`$, masks and streams, so any number of dealings of one share show nothing of it.

In hop 4 names hold sid, so sessions share no value. The simulator knows which frames of one name are equal: the twin lemma settles nine types, deals are equal exactly when their inputs to hedge are, leaves of two members differ in their key hashes, and the rest follow from these and from public or adversarial data. Hops 5 to 9 start from game 4, which is unchanged, and $`Q_s`$ counts an attempt once. $`\square`$

### 8.3 Open steps

Four steps lie outside Theorem 4.

1. *Links.* There is no written proof that the links of section 8.1 of the specification, as they stand, give these frames, with or without copies; when there are no copies, [a classical proof](adaptive-gyre.md#3-gyre-on-an-untrusted-log) is available under three more premises (U1 to U3). When keys are copied, a deterministic cipher on whole frames discloses equality and nothing more, and rules out splicing the records of two twins. Hashed coins protect the secrecy of keys, and a repeated KEM key calls for IND-CCA. There are as many KEM terms as there are distinct exchanges.<sup>sketch</sup> For links derived from lasting pair secrets, this step has [a proof](gyre-async-links.md#5-copies-and-bad-sources).
2. *Time and Choices.* Each premise must now hold for all twins jointly: two timings, or two choices, on the same secrets tell nothing.
3. *Later corruption.* The inner pad of a link assumes that each name has one body, yet twins send two for deals, answers, forwards and complaints. The variant with lasting pair secrets does without an inner pad.
4. *Progress* with copies is not claimed.

Quantum queries are covered: [the quantum form](gyre-async-quantum.md#2-the-theorems) holds, taking $`\max(2^{-256}, n_d/q_{\mathbb{K}})`$ for the rate of a search for keys and salts.<sup>[proof](gyre-async-quantum.md#5-proof-of-theorem-2)</sup>

## 9. Limits

A copy is charged against the budget throughout the lifetime of the key of the batch. On the coordinator, twins on a false branch need not run at the same time: the coordinator fabricates the sums. A source that repeats at several parties over the years fills $`e`$ for an old batch whose task callers still approve. The boot and call numbers that B.8 hashes into $`v_i`$, combined with tasks that lapse, bound this for restarts, but not for a frozen copy of memory or a restored disk that sets the counter back. If all sources repeat, an honest coordinator opens one batch for each task and list and then stops without naming anyone. These numbers also put an end to this.

Restoring a disk brings back an erased name, whose committee can sign again once $`T - c`$ honest members approve. The game does not count this as a forgery.

Counting holders tells less than it does in the specification. A restored disk stores a second name under one seed, and a copy can certify or acknowledge on a disk that is lost afterwards. Thus no count of certificates establishes that a key is unique for its purpose or that it is held by $`T`$ parties, and erasing in response to acknowledgements can lose the key. None of these counts enters Theorem 1.

Master seeds are drawn for each label (B.1), and the game regards each such draw as sound. The hedge of B.8, with its rows in [Table A](gyre.md#10-options-that-no-code-has), puts a long-term secret of 64 bytes in their place in this premise, provided corruption goes by hosts. In this premise a host is a store with all its images, wherever they run, and all identity keys that it draws, before or after, are corrupted with it. Counting replacements, $`N_H`$ secrets cost $`(Q + N_H)N_H/2^{512}`$, or, for quantum queries, one more root at $`N_H/2^{512}`$ and $`(n + N_H)N_H/2^{512}`$. No bound then needs that a host refuses a used label; the refusal in B.1 stays.<sup>[proof](resets-lift-gyre.md#2-the-theorems)</sup>

Under later corruption, $`c`$ must include each member that is ever corrupted, as the link seed opens the keys of tags; under V3 the master seed and a known draw also restore a link seed that was erased. Counting this way, the bound on ordinary forgery from the [adaptive proof](adaptive-gyre.md#2-gyre-with-a-coordinator) holds for classical queries, at $`((N - 1)r + N)N_L`$ links, because each group at a node off the used chain has a good member who never sends its parts, or, with V4, each seal set there has one who never sends its tokens. For quantum queries the bound has one more root, or two with sealed rounds, which puts the cost of a search for a 32-byte key at 104 or 146 times $`D_aQ_a/2^{256}`$, up from 67.<sup>[proof](resets-lift-gyre.md#2-the-theorems); [computed](../code/calc/security/resets-lift-gyre.py)</sup> With $`c \lt f`$ and no seals, the key falls to one late corruption at the edge of (B1), as in case (ii) of Theorem 2.<sup>[proof](resets-lift-gyre.md#7-the-budget-is-exact)</sup>

The game does not model faults. When a fault leads an honest party to object to an honest dealer, the party moves that pair to the old rule for tags. The party then counts among $`e`$ in each later batch of that record, since the coordinator can list or relay the objection there. Twins repeat signatures under equal coins, and with such repeats [one fault](../security/randomness-faults.md) can reveal an identity key.

Twins run one secret on several branches. The proof assumes that nothing leaks through their timing.

None of this file is checked in Lean. V1, V2 and V4 are absent from the specification and the code, which offer callers only V3.

In sections 2 to 7 the game, the games and their steps come from [Gyre's proof](gyre.md#8-engine) and [its proof on real links](gyre-links.md#2-classical-queries). Section 8 borrows the game, the stops, the hops and the numbered lemmas from [the proof for the log](gyre-async.md). The model of copies and the seven requirements come from [the analysis of bad randomness](../security/randomness.md#3-model).
