# 13. Lessons and open problems

Curves do the same few tricks in many systems. An anonymous credential shifts a key so that it looks new each time. A private ledger adds up hidden amounts. A rollup folds many proofs into one. [Tachyon](01-tachyon.md), Zcash's proposed next protocol, uses all three, so trying it with hashes and lattices has taught us things that should carry over to the others.

A trick can be lost while the feature that it served survives, because a zero-knowledge proof can do the work. Lattices even keep some of the tricks, at a few kilobytes. For others we have found no cheap replacement, and we make [eight conjectures](#the-conjectures-in-full) about what those must cost.

## Replace the job, and see who now has to do it

It is natural to move a protocol off curves one part at a time, looking for a post-quantum twin of each. Take the Pedersen commitment, which hides an amount in 32 bytes. Any number of them can be added, and 64 more bytes show that the sum hides zero. It has no exact twin, since the textbook quantum algorithm for abelian hidden subgroups [breaks commitments](02-commitments.md) that add without limit, openings included, and have short, unique encodings. [Our lattice imitation](notes/commitments/lattice-value-commitment.md) takes 594 bytes and allows at most seven terms in a sum. Showing that the sum hides zero takes 38 kB.

But nobody wanted addition for its own sake. Its job was to show that a payment creates no money, and the payer is already sending a proof that can check a sum. So in [our recursive design](notes/systems/recursive-design.md), a ledger built on hash-based proofs, a typical payment publishes one 32-byte hash in place of all its value commitments, keys and signatures. The proofs open that hash, add up the amounts and verify the owner's signature.

Such a move has a price that no table of sizes shows. A check that anyone could make in public now belongs to a prover, who has to be given its inputs. With curves, a wallet can finish proving while the owner is still deciding whether to sign. In our design, about half of the proving must wait for the signature. And that prover sees the account's long-term public key, so a wallet that hires out the work reveals which account is paying. Whenever a check moves into a proof, it is worth asking who makes the proof, what they learn, and what they must wait for.

## A verifier's hashes are public

Why does so much end up inside a proof? Picture an anonymous transit pass made from a hash. The pass holds a secret $x$, and the transit company has signed $H(x)$. If the gate hashes $x$ to check the pass, then it has seen $x$, and will recognize it tomorrow. If the gate does not hash $x$, then it has not tested the one thing that a forger lacks.

A curve escapes this dilemma, because its algebra works just as well on a disguised secret. So does a lattice, whose [shifted key](03-keys.md) takes 2.9 kB with its signature, against the curve's 96 bytes. But a hash of a disguised $x$ has nothing to do with $H(x)$.

The pass could carry a stock of secrets, and use up one on every trip. We prove that [cleverer schemes run out too](notes/keys/unlinkable-signing-rates.md), if they rely only on a *random oracle*, a hash that everyone queries as a black box. To catch forgers, the verifier must keep hashing secrets from the stock that was prepared in advance, and eventually they repeat. Repeats give an observer a small but real advantage in telling which trips share a pass, as long as each pass has an independent key and anyone can run the gate's check.

A rollup meets the same dilemma, with work at stake instead of privacy. A verifier that checks a million merged proofs with a thousand queries has skipped the hashes of nearly all their makers, and a hash that it skips might as well have been invented. This is the idea behind [our asymptotic barrier to merging proofs](notes/recursion/random-oracle-incremental-proofs.md) with a random oracle alone, which also assumes a circuit lower bound.

With hashes, the way out is to open the black box. The pass can *prove* that it knows an $x$ whose hash was signed. The hash is then computed inside the proof's circuit, where it is checked but nobody sees it. Even a microcontroller can do the part that touches $x$. In [one of our schemes](notes/keys/hash-key-blinding.md), a signing device proves that it knows the secret behind a disguised hash. It sends 16 kB, against the lattice's 2.9.

A rollup can likewise prove that it has checked all those hashes, which is *recursion*. But here there is a catch. The proofs that it merges draw their random challenges from a hash, and their security proof needs that hash to stay a black box. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that there are no succinct proofs for general computations that call a random oracle. So at usable sizes we know of two choices. One is to assume that the recursion is sound, as practical systems generally do. The other is to leave a few digests of every proof on chain, and have validators derive the challenges from them, outside any circuit. [Chapter 7](07-recursion.md) weighs the two.

## A seed can be copied

A hardware wallet would like to keep nothing but a seed, and to derive all its randomness from that seed and the request. Then a restored or cloned wallet just repeats itself, which seems harmless.

Here is how it can go wrong. Let a prover hide a secret as the slope of a random line, and let the challenge pick one point of the line to reveal. One point says nothing about the slope. Two copies of the prover draw the same line, and if the challenge is a hash of their own messages, they reveal the same point too. But let anything else enter that hash, such as a cosigner's message. Now the copies reveal two points, and the secret is out.

Schnorr signatures have this pitfall when a nonce is reused. Hash-based proofs have it too, since they hide their secrets in polynomials and open a few values. It arises when many provers save bytes by [drawing their challenges from one shared digest](notes/recursion/shared-challenge-digests.md). There a wallet's proof opens 16 values of polynomials with 512 coefficients, so about 33 copies of one wallet reveal all that the proof was hiding, and two can already reveal a part. A wallet that merely sends a proof and then tries again counts as a copy.

Hash-based signatures add a pitfall of their own. They are trees of keys, each of which may sign only one value. A signer without memory redoes the signatures inside the tree every time, and counts on their coming out the same. [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) show how a fault can spoil that. In [our variant of SPHINCS+C](notes/signing/stateless-hash-signer.md), a firmware update can spoil it too. Unlike the standard SLH-DSA, our signer searches for a counter to hash into each value, an idea due to [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778). A new build might search in another order. Its signatures would still verify, but the same keys would now sign different values. Once both builds have signed the same message, [we compute](notes/signing/stateless-hash-signer.md#two-builds-on-one-seed) that the median classical work to forge under the weakest reused key is below $2^{49}$, while our bound for one build reaches 1 at around $2^{127}$. [Note 000011](../000011-bitcoin-upgrade/13-signing-devices.md#one-seed-pruned-in-two-ways) shows the same pitfall for two wallets that share a seed and prune their trees differently.

There are two remedies. All builds can sign alike, bit for bit. Or a build that signs differently can hash its description into the seed, so that it has a new public key and shares no one-time key with the old one. But coins locked to the old key must still be signed for exactly as the old build signs, and the signer's theorems, as stated, cover a seed under one description only.

So copies of a signer belong in its security game from the start.

## Open problems

These are the three that we would most like to see solved.

**Can a whole ledger be given a quantum security level?** Post-quantum parts do not by themselves make a proof against quantum attackers. For [our logged design](notes/systems/logged-design.md), which leaves its digests on chain, we prove that a classical attacker needs about $2^{111}$ work or more to create money with probability 1/2, under the hypotheses of [Theorem A there](notes/systems/logged-design.md#safety). Chief among them are ideal oracles and correct circuits, and we take collisions to cost the generic birthday work. We would like the same theorem for quantum attackers. The classical proof reruns the attacker many times from a saved state, and a quantum state cannot be copied. We get around this where proofs are combined only once, as in [a simpler ledger](notes/quantum-proofs/flat-ledger-quantum-variants.md) and in [this design's first stage](notes/systems/logged-ledger-theorems-stages.md), in which the block proof checks the wallets' proofs directly. Even there the resulting numbers are heuristic ([Chapter 12](12-quantum-proofs.md)).

**Can a whole ledger be proved private?** We wrote [a privacy game](notes/zero-knowledge/privacy-game.md) in which the attacker gives orders to wallets, and sees what they send as well as what reaches the chain. Neither of the two designs that we tried, the recursive and the logged, passes, even with ideal hashes and proofs. The usual leak is that a wallet refuses to pay, for a reason that depends on a secret. One wallet, for example, can top up a low fee from the payment's change. It refuses when the change is too small for that, and so reveals something about the change. In ideal models, simplified single-signer wallets are provably private in the game if the attacker is forbidden a few kinds of play: four in the recursive design and seven in the logged one, with encrypted messages to payees on chain. That holds under [the conditions of our theorems](notes/zero-knowledge/privacy-game.md#what-is-proved), against an attacker who plays classically until its last move, and the game itself has [no forks, restores or upgrades](notes/zero-knowledge/privacy-game.md#what-the-game-does-not-see). For [the flat design](notes/systems/flat-design.md), with its real proofs, we prove privacy in another game, up to a stated leak ([Chapter 12](12-quantum-proofs.md#what-is-open)). Can any ledger stop theft and the creation of money, serve every valid order, and still pass the first game?

**Can a hash-based proof be as short as a curve's?** Tachyon's proofs take [6.2 kB for one wallet and 17.7 kB for a merged block](conventions.md#tachyons-sizes). [Chapter 6](06-short-proofs.md) takes our proof of a block from 60 kB down to 29 and 15, paying at each step in proving time and assumptions. With twelve rounds of Keccak in place of 24, and [128 bits per round](conventions.md#bits) in place of 132, it reaches about 10 kB. No lower bound that we know rules out going further.

Four narrower questions also reach beyond Zcash.

- **Finding one's messages.** A wallet that remembers only its seed finds its money by trying to decrypt every payment. At ten payments per second, that means reading [about 2 GB per day](notes/systems/daily-reads.md) with ML-KEM-1024. Can it [read a tenth as much](notes/wallets/prime-wallets.md) and give up no privacy?
- **Changing a signature scheme.** A private coin is locked to its owner's account, and nobody can see which account that is. So a new key can take over only through something that the account committed to in advance. Several of our designs reserve a field for this. How should a later upgrade use it, so that owners keep both their money and their privacy?
- **Spam against merging.** An attacker can let a volunteer merge its payment's proof with hundreds of others, and then spend the same coin elsewhere, so that the merged proof needs repair. Can a network relay merged proofs and still make attackers pay fees for the work that they waste? [Three rules of our own fail](notes/wallets/merged-proof-relay.md) on a simulated network, and we have no proof that all must.
- **The length of stateless hash-based signatures.** Asymptotically and against classical forgers, trees of hash chains are [as short as possible](notes/signing/plain-signature-floors-adaptive.md), up to a constant, among efficient schemes for exponentially many signatures from a random oracle alone, if the verifier is deterministic and makes few enough queries. Could a slower verifier do better? It cannot if the forger [may redraw oracle answers](notes/signing/signature-redraw-floors.md) after its last signature, at one query each, and completeness is perfect. And is there a lower bound that says something at real sizes, where ours is vacuous?

## What we think the tricks must cost

Could better algebra spare us all these proofs? We suspect not. Here, roughly, is what we conjecture about eight things that one might hope for, under any post-quantum assumption.

| | The hope | Our conjecture |
|-|-|-|
| 1 | Merge proofs without verifying them in a circuit | It costs space, security or the verifier's time |
| 2 | Disguise a proof without proving again | The proof grows each time |
| 3 | Prove that repeated merging is sound | A digest must be kept for every challenge |
| 4 | A short digest of a set, cheap to merge and to open | It cannot be all three |
| 5 | Let strangers add amounts that stay hidden from all of them | It takes at least 200 bytes per term |
| 6 | Forget which coins were spent | Someone stores the history, or works for every unspent coin |
| 7 | Merge independent proofs with little hashing | The hashing grows with each round of each proof |
| 8 | Hire one prover who learns nothing | The client or the server pays heavily |

All eight are open, and our evidence is much narrower than they are. Most of it concerns a random oracle alone, or particular ways of using lattices. A counterexample to any of them would be a useful new tool.

## The conjectures in full

All eight conjectures concern schemes that rest on post-quantum assumptions. Each comes with a *target*, the scheme that we would like to have, and with our nearest construction. *Strangers* are parties who share no secret or session, and a *hash call* is one compression that has to be proved in a circuit.

### 1. Merging without verifying

The usual way to merge two proofs is to verify both inside a third. Could strangers instead combine their proofs directly, say by adding them?

**Conjecture 1.** Suppose that no circuit runs a verifier or computes the random oracle. Then a scheme that merges strangers' zero-knowledge proofs must keep a commitment for each proof merged, lose security exponentially in the depth of merging, or leave its final verifier the work of verifying each proof.

Keeping a commitment would hurt, because a lattice commitment typically takes kilobytes. Our target is 64 on-chain bytes per proof, with 1 MB passed between mergers and 50 ms per merge.

*Evidence.* Proofs that simply add have a linear check, and a linear check on a short vector works like decryption. So the statement and the few bytes left on chain would act as a post-quantum public key, far shorter than ML-KEM's, unless those bytes alone already convince a quantum verifier. That is the idea of one of [our barriers for linear and black-box merges](notes/recursion/mergeable-hiding-accumulation.md). They are asymptotic, and do not exclude the target.

*Nearest construction.* [A lattice merge](notes/recursion/depth-tolerant-merge.md) with no oracle in any circuit keeps 63 bytes per proof, besides its statement. It runs on a toy relation, and that it hides witnesses is assumed. For one graph of 1,024 merges its security bound gives only about 48 bits against classical attackers, under the conditions of [Theorem 3 there](notes/recursion/depth-tolerant-merge.md#what-the-bound-says) and the costs that we assume. Each merge still proves the checks of the proofs that it absorbs, so it is no counterexample.

### 2. Rerandomizing without proving again

To *rerandomize* a proof is to turn it into another that cannot be linked to it, and we call one such step a *hop*. With pairings, the proofs of [Groth and Sahai](https://eprint.iacr.org/2007/155) take any number of hops by algebra alone, as [Belenkiy et al.](https://eprint.iacr.org/2008/428) showed, and never grow. A lattice hop would hide the old proof under fresh noise, and noise accumulates.

**Conjecture 2.** Suppose that publicly checkable proofs are rerandomized by algebra alone, without proving a verifier and without obfuscation. If they stay unlinkable and mergeable, and their witnesses can still be extracted, then they grow with the number of hops.

Our target is a proof of 1 MB that lasts 1,024 hops, at 100 ms each.

*Evidence.* We prove [barriers for a random oracle](notes/zero-knowledge/rerandomising-proof-barriers.md), and [limits on four other approaches](notes/zero-knowledge/lattice-rerandomisation-growth.md). In the simplest, a hop scales a short vector by an integer and adds enough noise to hide it statistically. We estimate that a 1 MB proof of fixed dimension then lasts at most 44 hops, at the security of ML-DSA-65. And under further hypotheses, a lattice proof that never grows [would give quantum money](notes/zero-knowledge/lattice-certificate-lightning.md). Running its hops in superposition would mint a banknote, and two copies of that banknote would yield a forged proof. Quantum money from standard lattice assumptions is itself an open problem.

*Nearest construction.* [Proving again with hashes](notes/zero-knowledge/unlinkable-reproofs.md), which the conjecture excludes, keeps a proof of a toy relation at 109 kB and takes under a second per hop. Its soundness under recursion is assumed. Unlinkability needs a condition on its circuit, which is proved for a simple recursive circuit and tested on the prototype.

### 3. Proved soundness at any depth

Now let circuits verify proofs, and leave only the challenges to validators. Merging can then be proved sound in the random-oracle model, but validators need a digest from which to derive each challenge.

**Conjecture 3.** A practical scheme that merges non-interactive proofs succinctly, beyond constant depth and with $\lambda$ bits of security, must either rest on a heuristic, such as assuming that its recursion is sound, or keep about $2\lambda$ bits for each challenge of each proof.

Our target is 32 bytes per proof at $\lambda=100$, for at most twice the time of the fastest prover. By the conjecture, that leaves room for just one challenge.

*Evidence.* Suppose that a digest could take only $2^{40}$ values. A cheater would pick one, learn its challenge, and try commitments tailored to that challenge until one had that digest. So a digest needs about $\lambda$ bits. The factor of two comes from the security proof, which reruns the attacker so often that it takes about $2^{2\lambda}$ steps. In that time it could invert any shorter digest by itself, and the attacker would teach it nothing. [We make both arguments precise](notes/recursion/keeled-escrow-nodes.md), each in a restricted model (Theorems 3 and 4 there).

*Nearest construction.* The same page merges at any depth and, as we compute, keeps 148 bytes of each wallet's proof, including two 24-byte digests. It proves about 100 bits against classical attackers, given a random oracle, correct circuits and a collision-resistant hash for which it is hard to find many inputs with one digest. A wallet uploads about 2.6 MB, and validators read 14 to 40 kB for each merge. In theory, [LWE allows merging at any depth](notes/recursion/lwe-proof-carrying-data.md) with no oracle and nothing kept, for claims whose truth is decided by a test that is fixed before a trusted setup. Those proofs have more than $2^{234}$ bits, which is why the conjecture says "practical".

### 4. Short digests of sets

Tachyon commits to a set of thousands of values in 32 bytes. Its digest is *canonical*: it depends only on the set, however the set was put together. The root of a sorted Merkle tree is canonical too, and *opening* it, to show that a value is in the set, takes just 13 hash calls for 8,192 elements. But to merge two such trees into a tree for the union, one must hash both sets again. We would like to manage with a little *advice* from someone who holds the sets.

**Conjecture 4.** No canonical post-quantum digest of sets of 8,192 elements fits in 1 kB, can be merged by strangers on 100 bytes of advice, and opens in 50 hash calls.

These figures are our target. They fix what counts as short, and are not derived from a bound. The 50 calls include checking, in the circuit, any earlier proof that an opening relies on. Otherwise a holder of the set could [prove once](notes/sets/blind-set-digests.md#what-it-costs-and-where-it-stops) that its digest matches a Merkle root, and open that root in 13 to 26 calls.

*Evidence.* A canonical digest must come out the same by every route, and an attacker with unlimited computation can turn that against it. With a random oracle alone, no setup and no advice, a digest that hashes once per element and once per merge [needs over 2.1 kB](notes/sets/mergeable-digest-barriers.md). With advice, our bounds on [merging](notes/sets/canonical-set-digests.md) and on [the length of the advice](notes/signing/opening-signature-floors.md) reach the conjecture's figures only in narrow ranges. For lattices, 1 kB is near the edge: [several natural kinds of security proof](notes/sets/blind-set-digests.md) need a longer digest if SIS is to be as hard as in ML-DSA-65, but most of those bounds fall below 1 kB at the hardness of ML-DSA-44.

*Nearest construction.* [Two lattice digests](notes/sets/blind-set-digests.md) merge by addition and one recursive proof. One takes 2.3 kB, and the witness that opens it is about as large as that of 1,200 calls. The other takes 3.8 kB, and on an honestly chosen set brings that down to 61–68 calls. These counts leave out overheads that depend on the proof system. Unless the verifier computed the digest from the set, the shorter opening also relies on an earlier proof, which takes about 1,500 calls to check. Both openings take much longer to prove than these counts suggest.

### 5. Adding hidden values

Suppose that several strangers build one transaction. They must show that their amounts balance, and they would like to do so without telling each other what the amounts are.

**Conjecture 5.** Let strangers, who may have published keys in advance, add hidden values by sending one message each, and let the values stay hidden even from whoever finishes the sum. Then the sum costs at least 200 bytes per term.

Our target is a Pedersen commitment's 32 bytes, for parties who keep no state. Again the 200 only fixes what counts as short. Without the keys no scheme exists at any size, since the finisher could replay the first message with partners of its own ([Proposition 1](notes/commitments/value-commitment-barriers.md#a-party-that-goes-offline)).

*Evidence.* If commitments are short vectors modulo an integer, or lie in any small group with known coordinates, an attacker can find two lists of them with the same sum. If the amounts behind the lists have different totals, it can create money. If the totals always agree, it has learned something about hidden amounts. [Our barriers](notes/commitments/value-commitment-barriers.md) turn this into sizes, which stop short of 200 bytes for realistic schemes. For example, vectors modulo an integer, such as lattice commitments, need over 165 bytes at 128 bits of security if the verifier sees only a sum of 2,048 of them and if the closing proof, which shows that the sum opens to the public balance, can sign any message.

*Nearest construction.* [A one-message sum from Module-LWE](notes/commitments/stateless-sums-balance.md) has each of two parties send 76 kB, besides keys and a proof published in advance. Its analysis treats that proof as ideal. It is stateless only for parties that spend, and only if every copy of a wallet computes the same bits. [The 594-byte lattice commitment](notes/commitments/lattice-value-commitment.md) is far shorter, but whoever finishes its sum learns each party's net amount.

### 6. Forgetting the history of spends

In Tachyon a coin's *nullifier*, the value that marks it as spent, changes with each *epoch*, a fixed run of blocks. Validators forget old epochs, and a *sync service* checks each coin against each epoch for wallets that are asleep ([Chapter 5](05-sets.md)). The changing nullifier also lets a coin *heal*: if a spend is broadcast and then dropped, a late enough retry cannot be linked to it.

**Conjecture 6.** Suppose that validators forget old epochs, wallets may sleep, and a coin can heal any number of times. Then either third parties do work linear in the number of unspent coins, or somebody stores the history, or at least a long stretch of it.

Our target is to avoid both, with one message per spend and no trusted party.

*Evidence.* A coin that heals has many nullifiers that look unrelated. Any of them might have been mined, so someone must rule out each. With only a random oracle and ideal proofs, and nullifiers that do not depend on the chain, [checking many coins together](notes/sets/pruned-one-time-notes.md) still costs hashing for each, in proportion to its age. At real sizes that bound is tiny or vacuous.

*Nearest construction.* [A hash-based sync service](notes/sets/absence-proof-merging.md) does the linear work, and someone must still keep an archive. [A lattice scheme](notes/sets/oblivious-sync-reads.md), far too large to use, needs only logarithmically many lookups however long a wallet has slept, if public tables are built on time, but it stores an entry for every spend.

### 7. Batching independent provers

This conjecture concerns the merger's time, even when there is only one level of merging. Provers who answer the same challenge can have their answers combined and checked together. Provers who work apart each derive their own, and the merger must show that every commitment was fixed before its challenge was drawn.

**Conjecture 7.** Unless the provers share a challenge, merging their one-message zero-knowledge proofs costs many hash calls for each round of commitments in each proof.

To give "many" a scale, our target is 100 calls for a whole proof.

*Evidence.* We have a bound for a single commitment to a long string. The merger need not rehash the whole string, and can instead [check a few of the prover's hash calls at random](notes/short-proofs/spot-check-binding-calls.md). But take a string of $2^{16}$ bits or more, and a prover that makes fewer than $2^{24}$ calls. In our model, at 128 bits and with no proof of work, the merger must then check at least 17 calls. If every round had to pay that, six rounds would exceed the target. Whether rounds can share their checks is open.

*Nearest construction.* [Our batch of 1,024 hash-based proofs](notes/recursion/cross-prover-batching.md) takes several hundred calls per proof, for a small statement. Proving those calls takes about a millisecond per proof, so many calls need not mean much time.

### 8. Hiring a prover who learns nothing

Proving 500 hashes takes 110 to 220 million cycles with [our wallet proof](notes/zero-knowledge/private-server-proving.md#h-parameters-costs-and-state), roughly a thousand times as long as computing them. A weak client would like a server to do that work without seeing its secrets. Fully homomorphic encryption allows this, at a heavy cost to the server. Here we have no lower bound on cost, so the last conjecture is really a question.

**Conjecture 8.** A client sends one message to one server, which must learn nothing. Can the client do and send less than it takes to write out every step of the computation, without the server paying on the scale of fully homomorphic encryption? We conjecture that it cannot.

For 500 hashes, our target is a client that spends 0.5 million cycles and uploads 50 kB, and a server that spends 10 core-seconds.

*Nearest construction.* [Our two schemes for one server](notes/zero-knowledge/private-server-proving.md) take three and five messages, and by our estimates cost the server thousands of core-seconds or more. With [several servers](notes/short-proofs/deal-leave-batching.md), the client can fetch their keys, send one message and leave, as long as one server is honest and is never cloned or rolled back.

---

[Contents](README.md#contents)
