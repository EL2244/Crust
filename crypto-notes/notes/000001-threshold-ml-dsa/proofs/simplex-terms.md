# Terms: from nodes to the game, and from one committee to the next

This page proves that nodes following [the rules of terms](../specs/simplex-terms.md) play the game of [the proof of safety](simplex-lists.md) under the premises that section 1 lays down for the engine, stores, operators and words. Consequently the theorems of that proof on safety, finality and accountability hold for real nodes, even across restarts, and the rule on restarts prevents a key that is not exposed from casting two conflicting votes. Across committees, a bound on break-ins before old keys are erased (premise B) ensures that each entered term is Few until its time $`\tau_z`$ and Settled after it. The turns entered by clients and by nodes that are not held thereby lie on one chain. The headers that those clients and nodes take in an entered term, on any list up to $`\tau_z`$ and on $`T`$ attestations at any time, lie on the same chain.

In the model the adversary is adaptive. It corrupts operators and breaks into machines whenever it chooses, and a break-in may read everything on a machine. The adversary may be quantum. Each key counted by the bound is drawn either by its node or by the party that installs a name's first key, and the setting has no shared dealer. The bound is reduced to EUF-CMA security of ML-DSA-65 under each own key, to collision resistance of $`H`$, to cSHAKE256 as a PRF at each draw, and to the channel that carries operators' words.

The page goes on to show that fewer attestations suffice once enough members have erased their keys, to specify a form of evidence on attestations, and to extend its results to node variants that add services of their own. Terms and symbols are as in sections 1 to 4 and Table B of the proof of safety.

## 1. The model

**Names and machines.** Each name has an operator and one machine, which runs a node. The adversary is the network and the clock. It launches genesis, stops and starts nodes between any two writes, corrupts operators and breaks into machines between two steps, all at times of its choice. A stop loses the memory. A machine is held from the corruption of its operator on, and no install ends this. A name is the adversary's if it has no honest operator, if genesis lists a key for it that its operator did not install, or once the key under which its operator sends words has leaked.

**Break-ins.** A *read* shows both stores, the memory and the path between operator and node, and *holds* the machine for that moment. Any other departure from the rules holds it until the operator *installs* it anew on an empty key store, which [opens an empty chain store](../specs/simplex-terms.md#4-what-a-node-keeps): a write to a store or on that path, a second process, a breach of E or S below, or a fault in signing that spoils both runs of `SignBody` alike or their comparison. After any other fault the two runs differ or both are right, so only `Sign(sk, m)` leaves. A call of `SignBody` that reaches step 4 and returns no signature counts as a read, unless a stop of the adversary's choice ends it.

An install comes while the node is stopped, and erases its keys. A *snapshot* is an earlier state of the chain store of the present key store. A chain store is *empty* if it holds no state, block, finalization or record of votes. Its *history* is the run of steps that led from an empty store to its present state, so a start on a snapshot goes on from the history of the snapshot. A start is *safe* if the chain store is the one that the node wrote last (the *true* one), is empty, is a snapshot whose counter fails the test of the rule on restarts, or is the true one less the whole record of votes of the epoch that the node resumes, if the key store notes this epoch. A start on another snapshot counts as a read, and a start on any other store as a write.

**Keys.** A key is *own* for a name if its node, or the installer of its first key, drew it while the machine was not held. It is *exposed* from the first time between its draw and its erasure at which the machine is held. $`N_{\mathrm{keys}}`$ counts all own keys. A key *gives* a signature when the node first writes it to a store or sends it. It gives an approval when the operator keeps it, and the operator drops one on another domain than the tested one in the same step. A signature that is still in memory when its key is erased counts as given just before. Votes have kinds 0 to 2, so signed seeds and Freshet lie outside. Their theorems over terms ([Varve](varve-terms.md#2-the-theorems), [Freshet](freshet-adaptive.md#5-a-chain-of-terms)) take Few or Settled as premises.

| Premise | What it asks |
|-|-|
| E1 (votes) | The engine of an epoch signs votes that name this epoch alone, and a notarize or finalize vote only under its rule in [section 1 of the proof](simplex-lists.md#1-the-model), for the origin, the voters and the test of a block that the node gives it. |
| E2 (blocks) | A finalization that the store of blocks holds passed `Check` under the voters that the node gave, in the history of its chain store, to the epoch that it names. Blocks are handed to the node in the order of height, one for a height, the same after a restart on the true store. |
| E3 (record) | On a record from which only the engine has removed anything, the engine gives no two conflicting votes, and signs none against a vote that it has given, or signed since its start. |
| S (stores, coins) | A write is whole, and lasts once it has returned. The key store is never duplicated or set back. An erased seed or key is gone from memory and disk. The fresh bytes of each draw, the installer's seed and the bytes that name a chain store are uniform and independent of all other coins. A seed acts on the run only through its public half, its signatures and the later draws of its key store, apart from a hold on its own machine between draw and erasure. A seed that is drawn a second time, or that can be rebuilt from bytes which repeat or are known, counts as exposed from its first draw and as never erased, and its name counts as compromised from then on. |
| O (operators) | An honest operator keeps duty 6 of the node and the rows of [Table B](simplex-lists.md#8-inputs-of-the-parts-with-no-code), but for the row on names at an approval, whose place B takes. Its node starts at the launched genesis or at an entered turn, and so do clients. Judges count as clients. |
| W (words) | A word for a name that is not the adversary's is taken only if its operator sent it, outside a chance $`\mathsf{Adv}^{\mathrm{word}}`$. |

E and S say what *not held* means, since a machine on which they fail is held. [The interface](../specs/commonware-interface.md#4-the-voters-rules-in-the-proof-of-finality) names lines of the published crates for E1, E3 and the checks of E2. The order of blocks is duty 3 of the node.

**Entered turns.** Genesis is *entered*. A turn is entered once a client, or a node that is not held, takes it on $`T`$ attestations (Turn, Pass, OnTurn, a walk) in a term whose turn is entered. We name a term by its turn $`z`$, with $`K`$, $`N`$, $`f`$ and $`T`$ of that term, and $`\kappa_z(x)`$ is the key that $`K`$ lists for the name $`x`$.

**Sound names.** Follow $`x`$ back from $`z`$, through the entered turns whose digests these turns name as their domains, to the last one at which genesis or a ripe change listed a key for $`x`$. This is its *seating key*. Let $`s`$ be the time of its draw if it is own, and else the start of the run. The *line* of $`x`$ holds its own keys that were drawn from $`s`$ on. Let $`e`$ be the time at which $`\kappa_z(x)`$ is erased if it lies in the line, and else $`\infty`$. The name is *compromised* for $`z`$ at time $`t`$ if it is the adversary's, or if its machine was held at some time from $`s`$ to $`\min(t, e)`$. Otherwise it is *sound*.

**Premise B (break-ins).** Each entered turn $`z`$ has a time $`\tau_z`$, not before its first entry, up to which at most $`f`$ names of $`K`$ are compromised. If $`\tau_z`$ has passed, $`f + 1`$ names that were sound at $`\tau_z`$ had erased their keys $`\kappa_z`$ by then.

**Good runs.** A run is *good* if, under an own key that is not exposed, each signature that passes at a client or at a node that is not held is on a message on which this key has given a signature before (the check inside `SignBody` excepted); if no collision occurs among the inputs these parties hash; if own keys are distinct; if no new key store opens a chain store written before its first start; and if no false word is taken. $`X`$ denotes the hash of [Draw](../specs/simplex-terms.md#4-what-a-node-keeps), and $`m`$ is the sum, taken over the first starts of new key stores, of the names under which the machine already holds parts of a chain store. A run is good except with the chance

```math
\varepsilon = \sum_{i \lt N_{\mathrm{keys}}} \mathsf{Adv}^{\mathrm{euf\text{-}cma}}_{\text{ML-DSA-65}}(\mathcal{B}_i) + \mathsf{Adv}^{\mathrm{coll}}_{H}(\mathcal{C}) + \mathsf{Adv}^{\mathrm{word}} + \sum_{i \lt N_{\mathrm{keys}}} \mathsf{Adv}^{\mathrm{prf}}_{X}(\mathcal{D}_i) + m/2^{128} .
```

The terms in $`\mathcal{D}_i`$ are those of Lemma 0 (a) below, after which each draw gives uniform bytes. Then $`\mathcal{B}_i`$ plays the run once, with the challenge key at the $`i`$-th draw and seeds of its own elsewhere. After this step a node reads a seed only to sign and to compare public halves, so $`\mathcal{B}_i`$ needs this one only at its exposure, where it stops. It asks its signer when the key gives a signature, and plays each call of `SignBody` under this key as if it succeeded, which is the run up to the exposure. It outputs the first signature that passes on another message, or signs itself if a key that it drew equals the challenge key. $`\mathcal{C}`$ plays the run and compares the hashed inputs. So a corruption may show the whole machine, and the bound holds for quantum adversaries as that of Theorem 1 on lists does.<sup>proof</sup>

**Lemma 0 (draws).** A node forms the seed of a vote key, and the secret of a service beside it, as the first 64 bytes of $`X`$ on 64 fresh bytes, the record of its key store, its name, genesis and the digest of its newest final block.<sup>proof</sup>

- (a) If the fresh bytes of each draw are uniform and unknown, and $`X`$ is a PRF under them, then the seeds and secrets drawn are jointly indistinguishable from uniform, at a loss of one PRF term for each draw. Counting these terms, Theorem 5 holds, as do Corollary 5 on lists and [premise P1 for Varve](varve-terms.md#1-two-forms-and-the-game) for the secret of a service.
- (b) Bytes that repeat give no seed of an earlier draw, of this name or another, outside a collision on the first 32 bytes of $`X`$, unless record, name and block repeat too.
- (c) Here $`X`$ is a random oracle, called $`q`$ times classically. If a uniform vote seed $`s`$ is kept in the record and never read, the seed output by the draw is uniform in the adversary's view until it is read, no matter what the adversary knows of the fresh bytes or chooses for them, save for a forgery under the key of $`s`$ by a forger that runs KeyGen $`q`$ more times. When the calls are quantum, this forger's advantage $`\mathsf{Adv}`$ contributes $`2\sqrt{(q + 1)\,\mathsf{Adv}}`$ (sketch). If the hash that KeyGen applies to its seed is a random oracle too, and $`q`$ counts the calls of both, with those of honest nodes on inputs that they do not form from $`s`$, no forger is needed: the loss is $`3q\,2^{-256}`$ for classical calls and below $`q\,2^{-126}`$ for quantum ones, which is $`2^{-62}`$ at $`q = 2^{64}`$.

*Proof.* (a) Replace the outputs by uniform strings, one draw at a time in the order of the run. The distinguisher $`\mathcal{D}_i`$ makes all keys itself, so it knows record, name and block, and only the fresh bytes are the key. After the last step no seed depends on another. (b) The inputs differ. A record repeats with its name only on a copy of the key store, which counts as a leak, on a new key store with no installed key, or after a stop between a draw and its write, where nothing has used the first seed. (c) The output is uniform unless the adversary calls $`X`$ on an input that holds $`s`$. The forger answers the draw with uniform bytes, runs KeyGen on the seed at this place of each call, and signs with the secret key once the public half is its challenge key. For quantum calls this test is the measurement of the semi-classical one-way-to-hiding lemma ([Ambainis, Hamburg and Unruh](../references.md#ahu19), Theorem 1). With both oracles, give the node fresh uniform values on the input of KeyGen's hash that holds $`s`$ and on all inputs of $`X`$ that hold $`s`$ in one of the three slots. The run is then independent of $`s`$, and an input lies in this set with chance at most $`3 \cdot 2^{-256}`$. Their Theorem 3 gives $`2q\sqrt{3 \cdot 2^{-256}} \lt q\,2^{-126}`$. $`\square`$

Applied inductively over the keys of a key store, (c) keeps an erased key hidden under a source that repeats or becomes known, if the installed seed was uniform, the store held a seed at each draw, and it was not read before this erasure: of the seeds in the record at a draw, at least one is gone by the time the new key is seated.

## 2. A node plays the game

Each run gives a log of calls of the game, with a test of blocks that passes all links. The last three rows are for clients and for nodes that are not held.

| Step of the run | Call |
|-|-|
| the launch; an own key is drawn, erased, exposed | launch; draw, erase, corrupt |
| a key that is own and not exposed gives a signature of kind 0 to 3 | vote or attest, with the block, its parent and the lists that were checked |
| it gives another signature | sign a message that is no vote or attestation |
| a finalization or a list of attestations passes for a header | accept, in the term whose voters were read |
| a header is taken as final by the parent digest of a header above height 0 | take it as a parent; at a node, also accept it in the running term |
| evidence passes | accuse |

In a good run the log is Clean and Apart. While it is also Sound, [the statement on logs](simplex-lists.md#4-the-proof) applies: headers that are trusted in the sense of Corollary 3′, from genesis or from one turn at the end of an epoch, lie on one chain and are covered, and no evidence passes against a good member. Call a term *lost* once $`T`$ of its members list keys that are not honest or have leaked. A term that is Few or Settled is not lost, since $`f \lt T`$ and $`N - (f + 1) \lt T`$.

**Lemma 1 (finalizations).** Let the log be Sound, Clean and Apart so far, and let a term not be lost. A finalization that passes in it for epoch $`e`$ names a block of this epoch that stands on an origin of $`e`$ by links, and no header strictly between them is a turn.<sup>proof</sup>

*Proof.* Each list of $`T`$ members that has passed in the term holds a vote that an honest key cast under its rule, on lists that had passed before. So a finalization shows a notarization of its proposal. A notarization shows that the block lies in $`e`$ and links to its parent or repeats it, and that the parent is an origin, or has a notarization or finalization in a lower view. By induction on the view the block stands on an origin by links. A link admits a turn only at a last height, and the heights strictly between lie below the last one of $`e`$. $`\square`$

In a lost term a node can be shown a list on any header, so the log reads two cases in another way. A claim that $`T`$ members with such keys finalized a header is true in the sense of [the step on proved lists](simplex-lists.md#4-the-proof), and the statement on logs holds for true claims. (i) A block that OnFinal takes in a lost term is accepted on such a claim. (ii) All votes, attestations, acceptances and accusations in a term whose turn is not genesis and lies at no last height are left out, and a turn that is entered from this term is accepted on such a claim in a lost term. A trusted header stays so: a trusted turn above the start stands on links, and so at a last height. The claim on evidence reads only that the log is Clean.

**Lemma 2 (the log is Sound).** In a good run each call meets its rule.<sup>proof</sup>

*Proof.* By induction on the steps. Only reads have held such a node since its install, so its stores hold what it wrote. By O it holds a term only from genesis, from Pass or from a walk, where the turn was launched or accepted on attestations and the committee hashes to its field next. Only then does it give voters to an epoch (duty 2). A key gives signatures only before its erasure, and kinds 0 to 3 only from the running slot, where Settle puts the key that $`K`$ lists for this name. The launch, parents and evidence have the tests of the game. The lost term of (ii) exists: the first turn of this kind passed on $`T`$ attestations, and outside a lost term one of them was given in OnFinal after Step, which admits a turn only at a last height.

*Accept.* The tests of a client, of Pass and of OnTurn hold those of the game. [OnFinal](../specs/simplex-terms.md#5-the-steps-of-a-node) takes a block only if a finalization in the store of blocks names the epoch of its height and stands on it, or on a higher block of this epoch above it by parent digests, one height at each step. Outside the terms that (ii) leaves out, an epoch gets the voters of one term in the history of a chain store. Indeed, the state is written before any block, finalization or record, so a walk runs on an empty store alone. It gives the epoch of its newest turn the voters of the term that ends there, and the next epoch those of the new term. Later epochs get theirs at a last height or at Pass, after the state is stored.

So by E2 no block is taken while the node waits for Pass, and else the finalization passed under the voters of the running term, where the block that it names is accepted. In a lost term (i) serves, and else Lemma 1 applies. A digest has one hashed input, so the parents down to this block, which lies above the height of the origin, are links of the lemma. None is a turn, and each is accepted as a parent.

*Notarize, finalize.* E1 gives all tests but two. Step holds Follows, also on a leader's own block, so the block links. The origin is the turn of the term, which is genesis or lies at a last height by (ii), or the last block of the epoch before (duty 1), which OnFinal took in this term and which is no turn, since a turn ends the term.

*Attest.* OnFinal attests the header that it takes, which is accepted in the term of the state before it.

*Other messages.* Items have kinds 4 to 10, and a message under another context string differs in its second byte. $`\square`$

The lemma does not use B. So Theorems 1, 1′ and 4, Corollaries 2, 3, 3′ and 5 and Proposition 9 on lists hold for nodes, from these starts and outside the chance $`\varepsilon`$. A term that is Few keeps them whatever has leaked in the terms below it.

## 3. Restarts

Write $`c`$ and $`k`$ for the counters of the chain store and of the key store. A raise writes $`k + 1`$ to the chain store and then to the key store. A start that finds $`c \notin \lbrace k, k + 1 \rbrace`$ erases first, and then writes one above the larger value in the same order. Call this a *reset*. The key store also holds the *noted height* and the *flag* that the running key may have voted. Settle clears the flag only on a turn above the noted height (step 4). A write counts if it changes a key, a note, a counter, the state or a record of votes.

**Lemma 3 (restarts).** (a) While only reads hold the machine, a snapshot fails the test once two raises or resets have ended since its counter was written. (b) In a good run an own key that is not exposed has given no two conflicting votes under one domain. From its first to its last vote or attestation under one domain, each start that reached a write was on the true store. Neither part uses B.<sup>proof</sup>

*Proof.* (a) The counter $`k`$ never drops, and each raise or reset that ends adds at least 1. Both counters start at 0, and each write to $`c`$ is $`k + 1`$: the true store passes, and a store that fails is empty or a snapshot, so it has $`c \lt k`$. Hence two steps after this write $`k`$ exceeds it.

(b) While the key is not exposed, each start is safe and the key store is as the node wrote it. Only the running key gives votes and attestations. The write that makes a key the running one takes it out of its earlier slot. An offered key moves. A next key is drawn under a domain while another key is listed there, and own keys differ, so the turn that lists it has another digest, and step 3 of Settle clears the slot.

A key signs under a domain only after a Settle on its turn has set the flag. Take the first such Settle with this key. From then on the flag stays set until the key is erased or a Settle raises the noted height. After the second event the node signs under this domain no more, since the noted height never drops. While the flag is set, a safe start on another store than the true one erases the key: an empty store and a failed test by the rule, and a lost record since its epoch is noted. The erasure is the first write, so a stop before it leaves the same test for the next start. This gives the second claim. Two conflicting votes name one epoch, and a process runs one engine for it. The node stores its state before it starts the next engine, so it resumes no epoch that it has left. By E1 both votes stand on the one record of this epoch, and E3 excludes them. $`\square`$

Raises come at each start of an engine, and at a fixed interval while a running key is held.

## 4. From one term to the next

**Lemma 4 (listed keys).** In a good run let the log be Sound so far, let $`z`$ be entered and meet B, and let each name that was sound for $`z`$ at a time $`t`$ from its entry on list an own key that was not exposed by $`t`$. Let $`y`$ be the first turn that is entered in the term of $`z`$. Then there is a time $`t' \le \tau_z`$, before the entry, by which a node that was not held had run Step on all blocks from $`z`$ to $`y`$. For each name $`x`$ of the committee of $`y`$ one of three cases holds.<sup>proof</sup>

1. A ripe change lists $`\kappa_y(x)`$. If $`x`$ is not the adversary's, its operator confirmed this key for the domain of $`z`$, as the one that its node offered.
2. The name sits in $`K`$, and a post of $`\kappa_y(x)`$ passed under $`\kappa_z(x)`$ by $`t'`$. If $`\kappa_z(x)`$ was own and not exposed by then, $`\kappa_y(x)`$ is own and was drawn later.
3. The key is carried. This holds for at most $`f`$ names. So at each time up to $`\tau_z`$, at least $`N - 2f \ge f + 1`$ names of $`K`$ are sound and not carried. A node whose keys have reached $`z`$ and no higher turn erases such a key in Settle on $`y`$.

*Proof.* Among the $`T`$ signers of the attestations is a name that is sound at the check, if this comes by $`\tau_z`$, and else one of the $`f + 1`$ names that had erased. Its key gave the attestation at a time $`t' \le \tau_z`$, in OnFinal on $`y`$. The machine was not held then. So since its last install it was held by reads alone, which change nothing, and its stores hold only what the node wrote. Its state therefore comes from the block of $`z`$ by Step on each block in turn, and it checked each item. With no collision these blocks are fixed by $`y`$, and NextCommittee gives the three cases and the cap.

In case 1 the list of approvals passed by $`t'`$, so it has $`T - f \ge 1`$ sound signers. Such a key gave its approval before the entry of $`y`$. A process that runs in the term erases this key only on an entered turn, so an honest operator kept the approval, and had taken the word of $`x`$ on this key and domain. By W the operator of $`x`$ sent it. In case 2 the key gave the post, under this domain and at the index of $`x`$, and a node posts only a key that it has drawn under this domain. The draw lies between the draw of $`\kappa_z(x)`$ and the post, so the machine was not held. In case 3, Settle on $`z`$ made the key the running one, step 3 of Settle on $`y`$ erases a running key that is not listed for this name, and an own key stays in one store. $`\square`$

**Theorem 5 (terms).** Outside the chance $`\varepsilon`$, the following holds at each time up to which B has held.<sup>proof</sup>

- (a) The entered turns lie on one chain, and a term has at most one entered turn that names its domain.
- (b) A name that is sound for an entered turn lists an own key that is not exposed and has given no conflicting votes under the domain of this turn. So each entered term is Few from its entry up to $`\tau_z`$, and Settled from then on.
- (c) All headers that clients and nodes that are not held take in an entered term, up to $`\tau_z`$ on any list and at any time on $`T`$ attestations, lie on this chain with their parents and are covered. No evidence passes against a sound name.

*Proof.* Take a good run, and go by induction on its steps, with the claim that each entered turn is trusted from genesis and that (b) holds. By B and (b), each entered term has been Few from its entry up to $`\tau_z`$. The $`f + 1`$ names of B list own keys that were erased and not exposed, so it is Settled after that. By O and strict entry, clients and nodes that are not held step only in entered terms, and the log is Sound by Lemma 2.

*An entry.* A turn $`y`$ passes on $`T`$ attestations in a term that is Few or Settled, so it is trusted. So it stands above genesis by links, and its domain is the digest of the nearest turn below it, which is $`z`$. A second turn with this domain lies on the same chain, and the higher of the two would name another digest. This gives (a), so Lemma 4 applies to each entered turn.

*The keys of $`y`$.* Let $`x`$ be sound for $`y`$, and suppose that $`\kappa_y(x)`$ is not in the line. Then $`e = \infty`$, so the machine has not been held since $`s`$. Take the first turn from the seating on whose key for $`x`$ is not in the line. If it is the seating turn, the key is not own and $`s`$ is the start of the run. But a machine that was never held offers only own keys, against case 1 of Lemma 4, and at genesis the operator installed the key. At a later turn the key differs from the one before and no change lists it. So it was posted under a key of the line that is not exposed, against case 2. Hence $`\kappa_y(x)`$ lies in the line, and the machine was not held from its draw until now or until its erasure.

*Other steps.* A name that is sound now was sound before, and its key is still not exposed. Lemma 3 covers votes.

Part (c) is the statement on logs, since these headers are trusted from genesis and a sound name is a good member. $`\square`$

**Corollary 6 (what a chain must keep).**<sup>proof</sup>

- *Fixed names.* If the names never change, and at most $`f`$ are ever the adversary's or have their machines held, B holds with no erasure.
- *Healing.* Let a name not be the adversary's. If its machine is installed anew and a change seats its new offer, drawn from fresh bytes that neither repeat nor are known, at a turn, it is sound for this turn and the later ones until it is held again. So the chain bears any number of break-ins in its life, at most $`f`$ within the spans from $`s`$ to $`e`$ of each committee. A break-in that shows the key of words is healed only by a new name.
- *Reads.* Theorem 5 holds as well if B counts only the adversary's names and those whose listed key is not own or is exposed. A read exposes at most the running, the next and the offered key. So it does not count at a turn that lists for its victim a key which the victim drew after the read, from fresh bytes that the adversary does not know.
- *Erasure.* $`\tau_z`$ may be the first time by which $`f + 1`$ names that are still sound and not carried have run Settle on the next turn, with keys that had reached $`z`$ and no higher turn, if at most $`f`$ are compromised until then. [On timely links](simplex-progress.md#5-items-and-turns) this time is bounded.
- *Older headers.* Let a client take older headers only along parent digests that start at a turn which it has entered, or at a header which it took on a list in the term now in hand. This is the row on older headers of Table B. Then (c) covers all that it takes up to $`\tau_z`$ of the term in hand, whatever it took in earlier terms.

*Proof.* For healing, a later change lists only an offer of the node (case 1 of Lemma 4), which is own while the machine is not held. For reads, claim (b) is the definition with Lemma 3. The rest reads the definitions. $`\square`$

## 5. Attestations

**Corollary 7 (fewer attestations).** In the game of lists let $`f \lt a \le T`$, let the turn of a term be trusted from a start, and let the term be Few at a time by which $`N - a + 1`$ members have erased keys that had not leaked. Then a header that names the domain and holds $`a`$ attestations is trusted from this start, whatever leaks later, outside the bound of Theorem 1 on lists.<sup>proof</sup>

*Proof.* Since $`a + (N - a + 1) \gt N`$, one signer is among them. In a Clean log its key cast the attestation before the erasure, on a header of this domain, which was therefore accepted in the term while it was Few. $`\square`$

The cap on carried keys leaves $`N - 2f`$ erasures beside $`f`$ compromised names, which serves $`a \ge 2f + 1`$. At $`N = 3f + 1`$ this is $`a = T`$ alone.

A fork through a false turn holds no conflicting votes. A second form of evidence names its signers, with headers as witnesses. A judge takes `K`, `dom` and the bound on age as in the rows on accuse of Table B.

    AttestEvidence(K, dom, i, h, sig, h', sig'):
    1. refuse unless i < N, h != h', and both headers name dom
    2. refuse unless they share a height, or h is a turn and h' is higher or also a turn
    3. accept if sig and sig' verify under pk[i] on the attestations of h and h' by member i under dom

**Proposition 8 (evidence on attestations).** (a) Lists of $`a`$ and $`a'`$ attestations on such a pair hold evidence against $`a + a' - N`$ members or more. So two turns that are entered from one term name $`N - 2f`$ members. (b) In a good run no such evidence passes under an own key that is not exposed, whether or not B holds.<sup>proof</sup>

*Proof.* (a) The two sets of signers overlap in this number, and two turns with one domain pass step 2. (b) The key gave both attestations, in OnFinal. By Lemma 3 the node ran on its true store between them. So by E2 and Step both headers lie on one chain of links above the turn $`z`$ of the domain, with one header for a height. A header above a turn $`h`$ of this chain names the digest of $`h`$ or of a higher turn, which differs from that of $`z`$. Of two turns one is the higher. $`\square`$

## 6. Forms

A *form* adds to the node extra bytes in posts, marks and committees, a label in the body of a turn, further tests of a block, the removal of a post by a mark, waits and halts, a side half in votes and certificates, a rule on leaders, and services with stores and secrets of their own, which may hand blocks, and finalizations that the engine has reported since the last start or that the store of blocks holds, to this store. An install counts only if it [empties these stores too](../specs/simplex-terms.md#8-limits).

**Corollary 9 (forms).** Let a certificate count only if its list passes `Check` with count $`T`$ on a body of kind 0 to 2, let vote keys sign only what duty 1 of [lists](../specs/simplex-lists.md#3-signed-messages) allows, and let all other secrets be drawn apart from the seeds of vote keys, or as the second 32 bytes of Draw beside them. Then sections 2 to 5 hold with the same bound, also if the adversary knows all these secrets. [The adapter that runs Varve on the chain](../commonware/prepared) and the validators of [proved lists](../specs/proved-lists.md#2-what-validators-add) are such forms.<sup>proof</sup>

*Proof.* The forgers run the form themselves. Tests, waits and halts only refuse, and the game reads no rule on leaders. Extra bytes follow the key or digest in a body of kind 5 or 7, and the second signature of a post has kind 5. A name whose post is removed posts again or is carried under the cap, so the cases of Lemma 4 stand. A handed finalization was checked in the history of the chain store, as E2 asks. In the adapter a vote or certificate has a list half and a side half, and [the pair](../commonware/seeded/src/pair.rs) passes only if its list half passes. A stored certificate is taken on its list, and the secret beside the seed of a vote key is independent of it by Lemma 0 (a). $`\square`$

**Lemma 10 (external functions).** In Theorem 6 and Proposition 10 of the proof of safety let honest keys sign only strings that Algorithm 2 of FIPS 204 forms from a context string and a message, as duty 1 and Table B ask. Then each forger under [the aggregate's bound](aggregate.md#2-model) is a forger against ML-DSA.Sign and ML-DSA.Verify, for the signer that validators run and the verifier with no limit on its loops.<sup>proof</sup>

*Proof.* The forger against the aggregate refuses all other strings itself, and the aggregate's reductions forward each call to sign, so each call is an external one. The forged pair has the string $`0 \,\Vert\, 0 \,\Vert\, \mathsf{msg}(\mathrm{dom}, j, s)`$, which Algorithm 3 forms under the empty context. It differs from each signed string, so its message was never signed under this context. A verifier with limits, or with the test for blank keys, accepts less, so the forgers of Theorem 1 on lists win this game too. $`\square`$

## 7. What the premises and rules are for

Each row below states the attack that succeeds if its premise or rule is absent, with four names unless the row says otherwise. [The rules on turns and erasure](../security/chain-clients.md#protocol-rules-and-the-attacks-they-prevent) are tabulated elsewhere. The three rules on stores, the rule on draws and the rule on final blocks below are laid down in [sections 4 and 5 of the specification](../specs/simplex-terms.md#4-what-a-node-keeps) and implemented in [the code](../commonware/epochs). The duty in the last row lies with whoever calls the client.

| Premise or rule | Attack without it |
|-|-|
| The span starts at the seating key | A thief reads one running key in each of two terms. It posts keys of its own under them before the victims do, or has their posts dropped in turn, and holds two places with one break-in in each term. |
| The span ends at the erasure | After a turn is final, a thief reads two members that have not yet passed it. With one corrupt member they attest a sibling of the turn. |
| The named party confirms its key | Approvers list the adversary's key under an honest name, on a machine that was never held. |
| B counts the names of the next committee | Ten names with three compromised shrink to four, among them the three. |
| A new key store opens an empty chain store | A thief leaves a state in the chain store that names a turn of its own making. The node starts on a new key store, resumes in this term and raises its noted height there, so that Settle on a true turn erases nothing. |
| A draw hashes the record and the newest block | Seeds are raw bytes of a source that repeats two terms apart. A key that was erased after term $`z`$ returns, since the cap on carried keys compares with the sitting committee alone. One read of this member, within B, beside $`T - 1`$ keys of $`z`$ that leak late, attests a false turn to clients below $`z`$ ([test](../commonware/epochs/tests/repeats.rs)). |
| The erasure comes before the counters | The node starts on an old snapshot and stops after the write of a counter. The next start passes the test, and the key votes on the old record. |
| The flag is cleared only above the noted height | Three exposed keys attest a header at the height of the turn of their term, which lists the key of the fourth name, and OnTurn clears its flag. The node halts, starts on an empty store, returns to its term and votes on an empty record, so that evidence passes against it. |
| A final block has a finalization of its own epoch | Three members leave at a turn, attest it, stop before Pass and are read later. Their keys show the fourth member, which lags, a finalization that names its epoch, on a rival block above the true turn. The member passes the turn, takes the rival, and attests it under its fresh key at a height that its setting names. Beside one corrupt member of the new term these are $`f + 1`$ attestations, so a client that starts at the turn forks in a term that is Few. |
| Parents only from turns and from the term in hand | Late leaks forge a step on $`f + 1`$ attestations at a client that lags. Its parent field names a rival of a block of the next term, which the client takes after the turn. |

## 8. Limits

- Premise B concerns whom the approvers admit and what the adversary breaks into. It is not tested by any step of the protocol, and $`\tau_z`$ is visible to no party.
- A thief with a running key can post first, so nothing short of a change ends an active break-in.
- A seedless key store (a new one, or one whose last key was erased on leaving or after a lost record) holds no secret, so its next offer draws on the source and nothing else. A node that the network holds back, or that is not admitted, is at genesis or at its trusted turn. If the bytes repeat, it then makes, on a new store, the same offer as an earlier new store. Both the installer's seed and the 16 bytes naming the chain store are taken raw from the source. One read of the key store, combined with knowledge of the source's bytes, is enough to learn each later key of this store.
- The keys of a lost term can steer a node that lags in it onto any branch of the term or to a false turn, and can halt it above the true turn.
- The span of an offered key begins when the key is drawn. An approval lasts for the term, which lets a key that was read and withdrawn still be seated, until a change with a number as high is recorded.
- The rule on restarts does not catch a snapshot from the last two raises or the partial loss of a record. If the whole record of the epoch that the node resumes is lost after the node has voted in that epoch, the loss shows at the start, since the key store [notes an epoch](../specs/simplex-terms.md#4-what-a-node-keeps) before the first vote in it.

## Credit

The game of lists and its votes are the ones defined in [the proof of safety](simplex-lists.md), and they track Simplex by [Chan and Pass](../references.md#chan-pass23) as Commonware runs it. [The interface](../specs/commonware-interface.md#4-the-voters-rules-in-the-proof-of-finality) ties premises E1 and E3, and the checks of E2, to lines in Commonware's published crates. The proof assumes nothing of the engine beyond E1 to E3.
