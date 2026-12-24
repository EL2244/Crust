# 5. Forgetting old payments

A Zcash coin, or *note*, is spent without showing which note it is. To stop it from being spent again, the spender publishes its *nullifier*, a pseudorandom serial number, and validators refuse any nullifier that they have seen before. So they must remember them all, forever. At 100 payments per second, each spending two notes, the list of 32-byte values would grow by 0.2 TB a year.

[Tachyon](01-tachyon.md) lets validators forget. They keep only recent nullifiers, and the spender proves that the note was not spent before that. That proof is built on curves, and hashes turn out to do its job well. What is harder to match is the tool behind it, a tiny digest of a large set that is cheap both to look into and to merge with another.

## How Tachyon forgets

Time is divided into *epochs*, which we take to be 4,096 blocks, or 3.6 days. As [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose, a note has a different nullifier in each epoch, a hash of the epoch's number under a secret key. Validators keep the values published in the current epoch and the previous one, and *prune* the rest.

Say that Alice receives a note in epoch 5 and spends it in epoch 8. She publishes its nullifier $`\mathrm{nf}_8`$, and also $`\mathrm{nf}_9`$, in case the payment is not mined until the next epoch. Validators check these two themselves. For the past, she proves in zero knowledge that $`\mathrm{nf}_5`$ did not appear in epoch 5, nor $`\mathrm{nf}_6`$ in epoch 6, nor $`\mathrm{nf}_7`$ in epoch 7.

Because the nullifier changes, Alice can ask for help. She gives the three old ones to a *sync service*, which has the history and proves them absent for her. The service never gets her key, so it cannot compute $`\mathrm{nf}_8`$ and spot her payment.

Curves come in when a proof has to talk about a large set. Tachyon writes a set as the polynomial with those roots, so that the set of 2 and 5 becomes

```math
f(X)=(X-2)(X-5).
```

Then 3 is absent because $f(3)\ne 0$. A union of sets is a product, and removing a subset is a quotient. One 32-byte Pedersen commitment to the polynomial serves as a *digest* of thousands of values, and a prover who holds the sets can show any of these facts about their digests.

Tachyon has two uses for this. The first is absence: it splits each finished epoch's values into buckets, and shows that a nullifier is not in the bucket where it would belong. The second is merging. To spare validators work, anyone may [merge the proofs of many payments into one](07-recursion.md). Each proof names the set of values that its payments publish, so those sets must be merged too.

## Absence from a sorted tree

Suppose that an epoch published the values 12, 20, 35, 41 and 58. When it ends, validators sort them into a Merkle tree, the *epoch tree*, and keep its root. To show that 38 is absent, Alice opens 35 and 41 and points out that they are neighbors. Such *lookups* are an old technique, studied by [Buldas, Laud and Lipmaa](https://eprint.iacr.org/2000/027).

But she needs a lookup for every epoch of the note's life, or 103 per year. And since the size of her proof must not give away the note's age, every proof needs room for the oldest notes that anyone might spend. Room for four ten-year-old notes is about 4,000 lookups, or [over 100,000 hashes](code/sets/pruned-epoch-nonspend/value/proofs.out), and our proofs grow with the work that they cover.

Take [the tower design](notes/systems/tower-specification.md), one of our experimental ledgers, whose proofs form a fixed stack of four levels. In it Alice publishes one proof about her notes and another that she approved the payment. With no lookups the first [takes 39 kB](code/sets/pruned-epoch-nonspend/value/proofs.out). With room for about 1,500 it takes 336 kB.

So [we move the lookups into a separate proof](notes/sets/pruned-epoch-nonspend.md), the *history proof*, which never leaves her computer. The proof about her notes just shows that she has a valid history proof. Checking one takes about 2,200 hashes, for all 4,000 lookups, so the 39 kB grows only to 73 kB.

The history proof has the same size for every payment, and most of its room is usually empty. We lay it out so that the prover can skip the empty part. It then [takes](code/sets/pruned-epoch-nonspend/child/times.out) about 40 ms to make for a year-old note, and 0.3 s for a ten-year-old one. So her bytes hide the age, though her timing may not.

She also has to get her Merkle paths from a server that kept the old trees. If she would rather not show it her nullifiers, she can use *private information retrieval* (PIR) from lattices, which fetches an entry of a table without revealing which.

## Handing the work to a service

Can hashes support a sync service too? It must extend its proof in each epoch without starting again, and Alice must be able to tie the finished list of nullifiers to her note.

[Our service](notes/sets/absence-proof-merging.md) digests the list with a hash chain that runs forward in time:

```math
L_6=H(\mathrm{nf}_5,0),\qquad L_7=H(\mathrm{nf}_6,L_6),\qquad L_8=H(\mathrm{nf}_7,L_7).
```

Call such a digest *clean* if every value hashed into it is absent from its own epoch. The idea is to let proofs state implications.

1. By the end of epoch 6, the service has proved "$`L_7`$ is clean".
2. When epoch 7 ends, it proves "if $L_7$ is clean, so is $L_8$". This takes one lookup.
3. Alice recomputes the chain from her key, and proves "if $L_8$ is clean, my note was not spent in epochs 5 to 7". This takes no lookup at all.

A *recursive* proof, one that verifies other proofs, combines the first two statements into "$`L_8`$ is clean". Another combines that with Alice's, and concludes that her note is unspent. Each costs the same however long the list has become.

The gain is modest. Alice must still derive every nullifier inside a proof, so what she mainly saves is the traffic of PIR. For a wallet with 12 notes, [we compute](code/sets/absence-proof-merging/costs.py) that this is 9% of all that it downloads after a year offline. And a wallet that is willing to show its old nullifiers could skip PIR anyway. Compared with that, the service saves only [0.2%](code/sets/absence-proof-merging/sessions.out).

## Why old notes need many lookups

Changing nullifiers has a second benefit. Suppose that Alice broadcast a payment in epoch 6, showing $`\mathrm{nf}_6`$ and $`\mathrm{nf}_7`$, and miners dropped it. If the note had one nullifier for life, anyone who saw that attempt would recognize her retry. Here a retry in epoch 8 shows two fresh values. We say that the note *heals* in two epochs.

Healing is also what makes old notes expensive. Let Alice wait until epoch 11. For all that a validator knows, she might have tried to spend in epoch 5, again in 7 and again in 9, so she has to show that none of these attempts was mined. Healing means that the three would look unrelated, so nobody sorting the chain's values could know to file them together. She must look in three places.

In general, if each lookup tests one value, a note needs at least one lookup for each full period of healing in its age (Theorem 2 of [the page on history proofs](notes/sets/pruned-epoch-nonspend.md), in the model stated there). For a year-old note that is 51. We make one per epoch, about twice as many, which lets validators store just one of a spend's two nullifiers.

[Cleverer indexes face a similar bound](notes/sets/healing-exposed-nullifiers.md), as long as the nullifiers come from a keyed hash and each note is checked alone. So quick healing costs many lookups, with or without curves, and we can pay less by healing slowly.

For example, give a long run of epochs a tree of its own, and give the note one value that lasts for the whole run. A spend publishes that value, so a single lookup later clears the entire run. But two attempts within the run show the same value. Our [routed nullifiers](notes/sets/routed-nullifiers.md) combine runs of several lengths, and route each spend into a tree for each.

At the far end, [a static nullifier](notes/sets/static-nullifier-exclusion.md) never changes. Its single lookup needs no secret, so anyone who keeps the whole history at hand can make it after the payment is broadcast.

| Nullifiers | Lookups for a year-old note | Time to heal |
|-|-|-|
| New in each epoch | 103 | 2 epochs, or a week |
| Routed | at most 7, if the trees are built on time | 129 epochs, or 15 months |
| Static | 1 | never |

In theory, lattices escape the bound. With LWE samples in place of keyed hashes, [a note can heal in two epochs and need only logarithmically many lookups](notes/sets/oblivious-sync-reads.md), as long as someone builds the tables on time. The sizes are astronomical.

## Digests that merge

The root of a sorted tree is as short as Tachyon's digest, and both are *canonical*: they depend on the set alone, however it was assembled. But to merge two sorted trees, a prover has to hash the whole union again, inside the proof. Of our experimental ledgers, [one](notes/systems/recursive-design.md) simply pays for such rehashing, and [another](notes/systems/lattice-node-design.md) keeps Tachyon's polynomials under much longer lattice commitments. Either way, as in Tachyon, whoever merges must hold both sets and work through them.

Could digests merge by plain addition instead? A merge would then need neither set, and would cost the same however large they were. The obvious attempt is to hash each element and XOR the results. But any 257 hashes of 256 bits are linearly dependent, which gives two sets with one digest.

Lattices have a linear map that resists this. For a random matrix $A$, finding two *short* vectors with $As=As'$ is the SIS problem. So we need to write a set as a vector $s$ that adds when sets merge, and that stays short even if an attacker chooses the elements.

Counting does both. Take two tables of four cells, and assign every possible element one cell in each. Say that in the first table $a$ has cell 1 and $b$ has cell 2, and that in the second both have cell 3. Then the set of $a$ and $b$ has the counts

```math
(1,1,0,0)\qquad\text{and}\qquad(0,0,2,0).
```

Counts add when sets merge, and those in a table sum to the size of the set, so they form a short vector whatever the elements are. With only two tables, different sets can have the same counts. But with 128 large tables and randomly assigned cells, it is overwhelmingly likely that no two sets of up to 8,192 elements do.

[Our digest](notes/sets/blind-set-digests.md) is $A$ times those counts. Anyone can merge two by adding them, along with a recursive proof that both came from real sets. The hard part is now to *open* the digest, that is, to show that a value is present or absent. The proof has to go through the whole set, unless it builds on earlier proofs that did. A second version adds an index, so that an opening usually goes through only a small part.

| Digest of 8,192 values | Size | Merging needs the sets | Size of an opening's witness, in hashes |
|-|-|-|-|
| Sorted Merkle tree | 32 bytes | yes | about 13 |
| Counts | 2.3 kB | no | 1,200 |
| Counts with an index | 3.8 kB | no | 61–68, or up to 1,260 if an attacker chose the set |

Here 1,200 means that the witness is as large as in a proof of 1,200 hashes. We estimate that verifying the opening, which runs modulo a prime, inside a proof over a binary field adds at least 500 to each of the last two rows. Their provers are also much slower than these sizes suggest. Even with some work on the set done in advance, the arithmetic alone in [our programs](code/sets/blind-set-digests/) takes 0.6 s without the index and 77 ms with it, time enough to prove roughly 12,000 and 1,500 real hashes. That includes a pass over 0.3 GB of public parameters, which every opening needs.

Every row gives something up, and we suspect that this is forced. [Conjecture 4](13-open-problems.md) says that no canonical post-quantum digest of such a set can fit in 1 kB, open in 50 hashes and merge without the sets, even if whoever merges is told 100 bytes about them. Our evidence is [some partial lower bounds](notes/sets/canonical-set-digests.md) for digests built from an ideal hash alone.

## Where it stops

We are surest that no note can be spent twice. If the computations behind Alice's proofs were really carried out, a false claim of absence breaks the hash. Lean proves this for the rules of both [the history proof](lean/sets/pruned-epoch-nonspend/) and [the service](lean/sets/absence-proof-merging/), and for their circuits it trusts checks that run as compiled code. But both verify one proof inside another. So we have to [assume](07-recursion.md) that an accepted proof does have those computations behind it, as recursive systems generally do.

Privacy is harder. A service that is handed $`\mathrm{nf}_6`$ will recognize Alice's dropped payment from epoch 6, and our account of everything that it learns is only a proof sketch. PIR avoids that leak, but a malicious server can spoil some entries and watch whether she gives up. [A check](notes/sets/pruned-epoch-nonspend.md) that we adapt from [Colombo et al.](https://eprint.iacr.org/2023/297) stops this, if someone gives her a true digest of the server's table.

Our epoch trees are sized for hundreds of payments per second, where Tachyon aims for [tens of thousands](goals.md#r32). And validators must build them, where Tachyon's buckets [can be built by anyone](goals.md#r24). Lattices can keep that freedom: [our ledger with lattice commitments](notes/systems/lattice-node-design.md) carries over Tachyon's buckets and its sync service, though it takes [seconds of proving](notes/systems/lattice-folding-build.md) for each year of a note's age.

Finally, forgetting only moves the history. In all our designs somebody keeps it for the wallets that are asleep, and nobody is paid to. [Conjecture 6](13-open-problems.md) says roughly that if notes can always heal, then either someone stores the history or someone keeps working for every unspent note.

---

[Contents](README.md#contents) · Next: [Short proofs](06-short-proofs.md)
