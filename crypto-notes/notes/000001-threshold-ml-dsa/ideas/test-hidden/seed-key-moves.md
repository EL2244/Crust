# Transferring a seed-based key between committees

Here we describe how [Frazil](frazil.md)'s long-term key is handed to each new committee of a chain when both the old and the new committee contain corrupt parties, without making a signature any more expensive. The construction draws on [the engine on seeds](../across/seed-engine.md) and [majority Moulin for changing committees](../chain/moulin-majority-ahead.md).

A Frazil committee consists of $`N = 3f + 1`$ parties, no more than $`f`$ of them corrupt, and signs under a single long-term key. Every party keeps secrets of two kinds:

- the key, in the form of Shamir shares, which may be re-dealt as many times as needed;
- seeds, which the engine expands into signing material non-interactively. Each set of $`f`$ parties is assigned a seed, known to every party outside the set. Any $`f`$ corrupt parties make up one of these sets and do not know its seed; the absence of that seed hides the honest parties' material from them.

When a committee's term is over, its seeds become a liability. Possession of a group's seeds allows one to recompute every value the group derived from them and, from these, everything the group computed. They have to be erased along with the group, and fresh seeds are needed for the next committee. Producing them requires a large protocol run, and one corrupt party can abort that run without being identified.

For this reason the key and the seeds are transferred separately. The key is small and valuable. It moves by [the resharing on rows of majority Moulin](../../proofs/adaptive-moulin-majority-ahead.md#6-resharing-by-rows). Seeds, in contrast, are large and worthless until combined with the key, so a failed run that generates them can be opened and thrown away. A brief final step, the *load*, then puts the key onto the new seeds.

Some terminology: a *place* is a party within a single committee. A machine sitting on both the old and the new committee occupies two places, and each place has separate keys. By "at most $`f`$ corrupt" we mean that each committee has no more than $`f`$ corrupt places up to the point where those places erase.

## Resharing with symmetric bivariate polynomials

The resharing is the one used in majority Moulin. The old parties choose a random symmetric polynomial $`S(x, y)`$, meaning $`S(x, y) = S(y, x)`$. New party $`i`$ gets its *row*, the univariate polynomial $`S(i, y)`$. The old parties verify the dealing and then open the key minus $`S(0, 0)`$. As a result the new committee holds the key, shared via the rows.

Symmetry means that every entry occurs in two rows, since $`S(i, j)`$ in row $`i`$ is equal to $`S(j, i)`$ in row $`j`$. Every new party that takes part also publishes a list of the hashes of its entries. This lets any $`f + 1`$ such holders rebuild the row of a party that joined late, no matter what the rest claim, because a false entry would not match its hash. An old party erases once the new committee has voted and $`N - f`$ of its parties claim to hold the key, and not earlier.

Nothing in the resharing depends on the value of the key. Frazil holds its key in three rings, namely modulo $`q`$ for the response, modulo $`2^{17}`$ for the product with the nonce, and modulo a larger prime for the product $`\mathbf{s}\mathbf{s}^\ast`$ read by its test. Although the integers modulo $`2^{17}`$ are not a field, the argument relies on only two properties: that differences of evaluation points are invertible and that a polynomial has few roots. Both hold in a Galois ring, which extends these integers in the way that $`\mathrm{GF}(2^w)`$ extends $`\mathrm{GF}(2)`$.

For [large groups](../across/large-robust.md), which run Frazil without seeds, the transfer amounts to this resharing together with fresh pair keys, and nothing more (an idea, which the proof does not cover). Everything below deals with the seeds.

## Seed set-up and dispute handling

New seeds are derived from fresh *pair keys*. Two parties agree on a pair key, each contributing a secret. The *set-up* is the run that generates the pair keys and seeds.

When the set-up ends, each pair of parties hashes all the seeds held by both of them into one *root*, a step that [robust Pingo](pingo-robust.md) also takes. The coordinator compares the two roots that the ends of each pair report. Each party then either accepts the run or opens it.

- *Accept.* If all roots agree, the coordinator returns one list with one root for each pair. A party accepts only if all its own roots stand in this list. In one step it then stores its pair keys and seeds, erases the secrets behind its pair keys and signs the list. It waits for the signatures of all parties of the run on that list before using the new seeds.
- *Open.* If two roots differ, all parties reveal the secrets behind their pair keys, and the coordinator replays the run to locate the first false message. A party reveals them from its memory of this run only, and in the same step erases the run and stops. An honest coordinator names the cheater and restarts the set-up without it. If the cheater stays silent until a timer expires, the coordinator marks it as silent and restarts without it.

Every party takes one of the two actions and never both. [Two guarantees](../../proofs/key-moves-by-rows.md#3-a-set-up-that-opens-whole) follow: no honest party has opened a run whose list carries all signatures, and a run opened by an honest party is discarded and its seeds are never used.

Every pair key needs a secret from both of its ends, so if a single party is cloned and one copy opens while the other signs, it reveals no pair key that it shares with an honest peer. [The theorems](../../proofs/key-moves-by-rows.md#8-limits) do not cover cloning, though, and it has consequences elsewhere: two cloned parties can reveal the only seed that the corrupt parties do not hold, and in the signer, $`f`$ corrupt parties aided by one cloned process can compute the key.

Under this rule, no policy is needed on which individual key may be revealed when two roots differ. The downside is that a failed set-up restarts from scratch, and a party that missed the set-up waits for a later run.

## Distributing seeds with one message each

For 25 parties, $`f = 8`$. A set $`U`$ of eight parties has a seed held by the 17 parties outside $`U`$. In the set-up that comes with the engine, two of these holders derive the seed from their pair key, and one of the two forwards it to the other 15.

There is a less costly arrangement:

1. Start from a set $`W`$ of nine parties that contains $`U`$ and has a key known to the 16 parties outside $`W`$.
2. Every one of these 16 parties holds the seed of $`U`$, which it derives from the key for $`W`$ using a PRF.
3. The seventeenth holder, the party that is in $`W`$ but not in $`U`$, receives one message.

Secrecy is unaffected: when $`U`$ contains all the corrupt parties, $`W`$ contains them as well, and the seed stays hidden from them.

Not every set of nine needs a key. Each set of eight need only be contained in some set of nine that has a key. Any family of nine-element sets with this property is [a covering](../across/large-groups.md).

The construction can be applied recursively. Keys for the sets of nine can be derived from a covering by sets of ten, the keys for those from a covering by sets of eleven, and so forth. Putting each set below the larger set whose key it is derived from arranges the sets into a forest. The key at the root of a tree is derived by two holders from their pair key. Able to derive every key below that root key, these two send all of the tree's messages in one round. A party stores nothing for its seeds beyond what it is sent and the keys at the tops of the trees that it derives.<sup>[computed](../../code/calc/variants/seed_forest_sets.py)</sup>

Alternatively, a signer can run directly on a covering, in which case it holds seeds only for the members of the covering and its Shamir shares are of higher degree.

## Loading the key onto the seeds

Once the resharing is done, a single sharing holds the key $`k`$, as the value at zero of the rows. This is not enough for Frazil's signer. Across its batches and its packed response it packs many values into one polynomial, placing each at a separate evaluation point, called a *slot*, and it needs a copy of the key in every slot.

The load supplies these copies in three steps.

1. From the seeds comes a random mask $`m`$ for each value of the key, and every party derives its share of $`m`$ in any slot from the seeds it holds.
2. The parties open the offset $`\delta = k - m`$, which is public.
3. In any slot, a party's share of the key is $`\delta`$ plus its share of $`m`$ in that slot.

The offset can be opened either in the clear or under pads.

- *In the clear.* Here seeds are needed for all sets of $`f`$ parties. Although the $`f`$ corrupt parties know their shares of key and mask, they are missing one seed, which enters the mask at every other party and makes the offset uniform. Their $`f`$ shares together with the offset already fix the entire polynomial of key minus mask, so the remaining shares tell them nothing further. Hence each party can send its share in the clear, with decoding correcting false shares. After the coordinator returns the polynomial, each party checks its share and signs, and $`2f + 1`$ signatures certify the offset.
- *Under pads.* If the parties work on a covering, or within part of the committee, shares sent in the clear reveal the key. With the covering by sets of nine, for example, eight corrupt parties may lack only the seed of the single set of nine that contains them. At the ninth member of that set this seed does not enter the mask. The corrupt parties therefore know the mask there, and a share sent in the clear by that ninth party would give them a ninth share of the key. For this reason every share travels masked by a pad, and only the sum is opened, to be checked in the engine's final round. The theorems treat seeds for all sets only. The method needs a family in which every set of $`f`$ parties lies in some member, and $`2d + 1`$ parties that prepare shares of degree $`d`$. When such a load fails, no party is identified.

Seeds for all sets are always an option for a committee, and with them the load in the clear succeeds despite $`f`$ false shares, though no step names their senders. Work on a smaller covering, where a false value fails the load, is an idea with no theorem.

## Security

The same rule holds at every step. A place builds each name, list, size and key of a peer from the record it keeps. It looks up what a request selects, counts distinct signers using strings that it builds itself, and rejects anything else. Taking a value from a request without the check that belongs to it can leak the key.

**Forgery.** [Theorem 5 of the proof](../../proofs/key-moves-by-rows.md#5-erasure-and-the-theorems) extends the signer's forgery bound to all committees and all loads of one key. It counts attempts jointly and adds terms for ML-KEM, ML-DSA-87 and the hash functions, without introducing any new factor. It assumes the following.

- committees of $`N = 3f + 1 \le 25`$ places, with hashes, and the function that expands seeds, as classical random oracles;
- one authentic genesis;
- erasure that truly erases, also after a power cut, where the key that authenticates the store outlasts the records that it tags;
- approvals that name the genesis, the committee and the place, and are filed by place;
- at most $`2^{65}`$ attempts and $`2^{69}`$ joins of batches over the lifetime of the key, though no step counts them;
- a cap on the number of ciphertexts under each ML-KEM key.

In practice, the last premise can be reached. ML-KEM-1024 is stronger than ML-DSA-65, and many ciphertexts are absorbed by this surplus, [the reserve](../../security/margins.md#reserves). Among 100 parties, a size beyond the theorem, with nine-minute terms, the ciphertexts can exhaust the reserve within a century. Daily terms among 25 parties at the depth $`2^{64}`$ can also use it up.<sup>[computed](../../code/calc/variants/rows_move_costs.py), [count](../../proofs/key-moves-by-rows.md#6-the-count-for-ml-kem)</sup>

The bound continues to hold against an adversary that moves between machines, under the conditions that it commits to each place whose machine it will read or control before the keys for that place are generated, that a dealer of the first key is neither read nor controlled before it has erased, and that the keys for a new place and the approvals for it are carried on channels independent of any earlier secret of the machine. The argument covers seeds on all sets of $`f`$ places, from real keys and messages. Lean formalizes parts of it, for symbolic keys and static corruption: [moves hide the key](../../lean/KeyMoves/Main.lean#L26 "KeyMoves.Main.movesHide") as long as no point or piece of it is read, and [show no more than the signer reads](../../lean/KeyMoves/Main.lean#L27 "KeyMoves.Main.realizes"), [true points of it stay](../../lean/KeyMoves/Gone/Main.lean "KeyMoves.Gone.Main.keyStays") and [an erased place keeps only public values](../../lean/KeyMoves/Gone/Main.lean "KeyMoves.Gone.Main.goesWhole"), although that result assumes the erasure of its four keys. The claim about mobile adversaries is proved on paper. The theorem does not extend to [replies as points](../chain/frazil-on-a-chain.md) or to large groups.

**Loss of the key** ([Theorem 6](../../proofs/key-moves-by-rows.md#5-erasure-and-the-theorems)). The key survives on any network provided honest views agree on a single final chain and no more than $`f`$ places of a committee have been read or are down. With timely links and an honest coordinator, the other parties obtain seeds within $`f + 1`$ runs, if all of them admit these runs and none restarts or drops the set-up in the meantime.

## Comparison with other designs

Key transfer between committees is also found in four other designs.

- Majority Moulin holds no seeds and has none to send along with its key, but each of its signatures costs more. The present design puts the expense on the transfer, and signing is no more costly.
- [Pingo's key](pingo-key-moves.md) is good for only a few committees, and it raises the cost of each signature.
- [Glaze's key on small groups](glaze-renewal.md) targets ML-DSA-87's verifier and goes through a few committees under a budget of reads.
- [Unaided Moulin on a lasting engine key](moulin-lasting.md) tolerates all signers but one being corrupt. Its transfer is costly, as each committee must first build a store for itself.

## Limitations

- Any $`f + 1`$ places of one committee can reconstruct the key until those places erase. Erasure waits on messages, which the network can delay, and honest places that follow a false chain can pass the key to corrupt parties.
- Corruption is static. Whether a place is corrupt is decided when it is created, before its keys are drawn. Under adaptive corruption there are proofs for [the resharing on rows](../../proofs/adaptive-moulin-majority-ahead.md#6-resharing-by-rows) and for the signer ([Frazil](../../proofs/frazil-adaptive.md#1-results), [robust Frazil](../../proofs/robust-seeds-adaptive.md#5-robust-frazil)), but the signer's proofs exclude identifiable abort on coverings, where decoding does not serve, replies sent as shares, and identifiable abort in the packed batches of large groups. Combining the two proofs is open. The analysis does not consider quantum queries.
- Termination of set-ups and resharings needs timers and an honest coordinator. Progress of a resharing is [a sketch](../../proofs/key-moves-by-rows.md#5-erasure-and-the-theorems). A fault is treated as a lie, and every corrupt party can make one run fail for each honest coordinator.
- Every load under pads can be made to fail by one corrupt party, leaving the committee on seeds for all sets.
- Prepared attempts are lost along with their committee. The old committee erases after the key has been transferred, even when the new committee cannot sign yet. A party whose disk is lost waits until the next committee.
- The transfers of [Serac](../../proofs/serac-key-move.md#2-the-theorems) (where $`2f + 1`$ or more sign) and [Yedoma](../../proofs/yedoma-key-move.md#2-the-theorems) (the aborting variant) are each proved separately, for committees of $`3f + 1`$ parties up to 25. A transfer on rows that uses no chain is an unproved idea.

## A more general form

The key can also be held directly on the seeds. In this variant the old parties deal it to the new ones behind masks derived from their seeds. Doing so brings several advantages:

- in a dispute, one pair key is opened instead of all of them, and the run carries on without the cheater;
- a party that arrives late fetches its seeds and verifies them against the signed roots;
- committees can differ in size or run on a covering;
- there is no need for a chain.

Each advantage calls for rules on what may be opened, and when. This form is an idea with no claimed bound.

## Credits

The rows, the repair of a late party and the erasure rule are inherited from majority Moulin for changing committees. The idea of opening a failed run that holds no input appears in [Hirt and Maurer](../../references.md#hm01) and in [Ishai, Ostrovsky and Zikas](../../references.md#ioz14). We owe the forest of sets, and the count of one key for each set, to [Attrapadung, Kobara and Imai, 2003](https://www.iacr.org/archive/asiacrypt2003/10_Session09/23_191/28940376.pdf), whose construction uses a dealer. [Alwen et al., 2021](https://eprint.iacr.org/2021/1158) construct these graphs without a dealer. [Yurek et al.](../../references.md#yurek22) describe the offset technique, drawing it from a classic MPC technique.

Related reading: [Frazil on a chain](../chain/frazil-on-a-chain.md).
