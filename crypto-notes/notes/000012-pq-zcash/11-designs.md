# 11. Twelve ledgers

A replacement for one job that curves do can spoil another job. A hash-based signature, for example, is long and identifies its signer, so we hide it inside a zero-knowledge proof. But now the proof cannot be finished until the user has signed, whereas with curves either can come first. Effects like this show only when the parts are put together.

So we assembled twelve experimental ledgers, each a take on [Tachyon](01-tachyon.md), Zcash's proposed next protocol, without its curves. What most divides them is how they merge the proofs of many payments into one. That choice decides what we can prove, yet in a busy block it makes little difference to the size of a payment. And most of the faults that we found lie elsewhere, in wallets, signing devices and the network.

## One hash in place of the algebra

Suppose that Alice spends two *notes*, or hidden coins, worth 5 and 4, to pay Bob 6 and keep 3. In Tachyon, a validator checks two things directly on curve points. The commitments to the amounts cancel, and each spend is signed under a disguised copy of Alice's key.

Without curves, Alice can publish a single 32-byte hash that hides the notes and their keys. Two proofs open this hash. One shows that the spent notes exist and that 5 + 4 = 6 + 3. The other shows that their owner signed. A thief who used Alice's notes in the first proof and a different key in the second would have to open one hash in two ways.

All twelve designs move the sum and the signature inside proofs in some such way. An argument that nobody can create money then has two steps. First we *extract* from each accepted proof its witness, the secret notes and amounts behind it. Then we do the bookkeeping: if a note was made with value 5 and spent with value 50, two witnesses show a hash collision. The bookkeeping is long but elementary. Extraction is the hard step, and merging is what makes it hard.

## The recursive design: merge with hashes

In [the recursive design](notes/systems/recursive-design.md), to merge two proofs is to prove that one has verified both. The result is as long as either, 81 kB, and can be merged again. (A second variant takes 128 kB and has a simpler analysis.) A miner wraps the last merge in a final *block proof*, which is the only proof that goes on chain.

This one tool recovers a good deal of Tachyon. Anyone can drop a payment that has expired from a merge, by verifying the proof and vouching for less. Anyone can *rerandomize* a proof, so that it cannot be linked to the original, by verifying it and vouching for the same thing again.

In a wallet, a small *device* holds the seed and signs when the user approves, and an untrusted computer, the *host*, makes the proofs. The host needs about 0.67 s on one core. Since the sum and the signature have separate proofs, half of that can come before the user approves. The real wait is for the device: an emulated microcontroller takes 5.6 s to make our 29 kB hash-based signature, or 8.8 s from slow flash. [With standard ML-DSA-87](notes/systems/recursive-lattice-authority.md) it takes about 1.2 s, or 1.7 s from slow flash, in return for a lattice assumption and more proving.

The bookkeeping is proved in Lean. Given the witnesses, no value is created, no note is spent twice and only approved spends pass, unless the hash or the signature fails or a signer's key is stolen or malicious. This takes upgrades to be trusted, and assumes that [the ids of public inputs](notes/systems/recursive-design.md#transparent-rules), the unshielded coins that a payment spends, never recur.

Lean also proves that the circuits enforce these rules, for any circuit files that pass [a mechanical check](notes/systems/recursive-machine-checks.md). We run that check as compiled code, on our files for a test network. Besides the witnesses, the proof needs [the other conditions of Theorem C](notes/systems/recursive-machine-checks.md#from-one-step-to-a-whole-stamp), such as that a merge loses no false claim about the proofs beneath it. It holds unless the hash fails or a prover finds [the simulation trapdoor](08-zero-knowledge.md#the-simulation-trapdoor), a hash preimage of a fixed public constant, with which the circuits let a prover claim any output.

Extraction, however, we assume. The usual proof of it treats the hash that makes a proof's challenges as a random oracle. But a merge has to compute that hash inside a circuit, and [an oracle has no circuit](07-recursion.md). So recursive systems generally assume extraction. With the sums and signatures inside the proofs, that is not far from assuming that the ledger is safe. What the theorems add is that the ledger's rules leave no other way to cheat.

## The lattice-node design: merge by folding

Tachyon's documentation names folding over lattices as an idea for a post-quantum upgrade, and [the lattice-node design](notes/systems/lattice-node-design.md) folds at every node of its tree of merges. It splits a payment into a few *facts*, such as "this spend is valid" and "these amounts balance and were signed for". A proof carries a polynomial whose roots are the hashes of the facts that it vouches for.

Say that Alice's facts hash to 2 and 3, and Carol's to 7 and 8. Their proofs carry $(X-2)(X-3)$ and $(X-7)(X-8)$. To merge them is to multiply. To drop Carol's payment is to divide, which is always safe, since a subset of true facts is still true.

Each *step*, such as adding a fact or multiplying two polynomials, has to be proved. The prover writes the step's witness as many short vectors, and commits to them. Lattice commitments are linear, so it can answer for them all by revealing one random combination, a *fold*. A step takes only about 50 ms, and a payment needs four. But the proof has to carry the fold, which has $2^{17}$ entries. So [our prototype](notes/systems/lattice-folding-build.md) proves a payment three times as fast as the recursive design, with a proof 3.5 times as long.

Are lattices simply faster, then? The two designs also prove different statements, so we tried the same facts on hash-based recursion. That [hash-node design](notes/systems/hash-node-design.md) proves a simple payment just as quickly, in a quarter of the bytes, though with a signature chosen to suit it. With ML-DSA-87 in both, folding is [1.3 to 1.4 times as fast](code/systems/hash-node-design/compare.out) for one signer, and it also leads on small merges. Hashes win in bulk: we compute that they merge a block of 512 payments about five times as fast.

The lattice-node design assumes extraction too. What we [prove](notes/systems/lattice-node-design.md#3-one-step-of-the-fold) is that a witness can be extracted from a single interactive step of the fold that we built, under Module-SIS and Ring-SIS. The proof rests on two conditions, on the circuit and on the ring, that programs test.

## The logged design: prove extraction

Verifying a hash-based proof has two halves. The verifier asks the oracle for challenges, using a few short digests of the prover's messages. Then it checks the long messages against those digests and challenges. Only the first half needs the oracle.

[The logged design](notes/systems/logged-design.md) therefore leaves the digests on chain, and has every validator do the first half. The block proof does the second half for all the payments at once. No circuit calls the oracle, so extraction becomes a theorem.

The extractor works by rerunning the attacker with fresh challenges, which roughly squares its work. To rule out an attacker with $2^{120}$ work, collisions must then cost $2^{240}$, so each digest has 60 bytes. A payment leaves ten of them, or 0.6 kB. Seven come from the host's proof. The other three come from the device, which approves a payment by making a small proof of its own, that it knows an AES key.

That is the design's *first stage*. An upgrade starts the *second stage*, in which anyone can merge proofs, up to 16 levels deep, and each merge adds its own digests to a public log. A miner who is handed a finished merge of 910 payments receives 1.3 MB, in place of 171 MB of wallets' proofs.

In return for the digests, we get a number. Suppose that the oracles are ideal, the circuits are correct, and collisions are as costly as for a random function. Under these and the other [conditions of Theorem A](notes/systems/logged-design.md#safety), a classical attacker provably needs about $2^{120}$ work or more to create money with probability 1/2 in the first stage, and $2^{111}$ in the second. For theft from victims fixed in advance, the figures are $2^{114}$ and $2^{111}$. What we lose is the freedom of recursion. Nobody can rerandomize a proof, and everyone can see which payments were merged with which.

## What a payment costs

Here is a payment like Alice's in our three main designs. The figures are [measured on prototypes or computed from their parts](notes/systems/design-premises-and-costs.md), and Tachyon's are [counted from its published sizes](code/shared/tachyon-sizes/). The on-chain rows include the payment's share of the block proof. A full block has 910 payments, or 500 in the recursive design, where a relay rule for honest miners caps it.

| | Recursive | Lattice-node | Logged, first stage | Tachyon |
|-|-|-|-|-|
| Proof that the wallet uploads | 81 kB | 286 kB | 157–249 kB, by the chain's age | 7.0 kB, of which the proof is 6.2 |
| Block proof | 60 kB | 84 kB | 25–90 kB, by the block's size | 17.7 kB |
| On chain, in a block of 16 | 4.1 kB | 5.7 kB | 3.6 kB | 1.9 kB |
| On chain, in a full block | 0.47 kB | 0.50 kB | 0.95 kB | 0.77 kB |

In a quiet block, Tachyon's short block proof wins easily. In a full block the proof is shared so widely that two of our designs come out smaller, because their signatures and commitments have left the chain.

The table leaves out the *memo*, the encrypted message that tells Bob of the new note. With each design's own memo, which holds a 1,568-byte ML-KEM-1024 ciphertext, all three come to 2.4–2.7 kB in a full block. So on a busy chain, delivering the note costs more than proving the payment, whichever proof system we choose. Tachyon avoids this by sending a ciphertext only at first contact, and having its wallets remember the key ([Chapter 9](09-delivery.md)).

## What will not fit together

Each of these designs gives something up. Could a cleverer one keep everything? In three cases we can say why that would be hard.

**Keeping the oracle out of circuits, and leaving no trace.** A proof gets its challenge by querying the oracle on a fresh commitment. If validators repeat that query, then anyone who has handled the proof can run a validator, spot the query and find the proof's block. If they do not, the prover could have made the challenge up. We [prove a form of this](notes/zero-knowledge/untraceable-steps-barriers.md) for rerandomizing, and sketch it for merging. The theorem covers non-interactive proofs whose zero knowledge comes, as usual, from programming the oracle. It takes all parties to be classical, and mergers and miners to hold no keys.

**Bounding the depth of recursion, and rerandomizing.** Extraction would be easier to argue if proofs nested only so deep. But take a proof and rerandomize it until it reaches the limit. Anyone can now tell it from a fresh one, by trying once more and watching the attempt fail. If every operation verifies its inputs inside a new proof, and proofs of one statement must look alike, then [a bound on depth rules out rerandomizing](notes/recursion/bounded-depth-merging.md).

**Signing last, with only hashes and a device that never proves.** In Tachyon the host can finish its proof before the device signs. To imitate that, a device might hand over a hash $y$ in advance. The host proves that $y$ belongs to the account, and the device approves by revealing its preimage. But a second payment under the same $y$ would be linked to the first. Unless the device keeps restocking the host, [such a scheme runs out](notes/keys/unlinkable-signing-rates.md). We prove that the work done in advance bounds the number of unlinkable payments, under [the conditions of the main theorem](notes/keys/unlinkable-signing-rates.md#the-rate). Chiefly, the only tool is a random oracle, anyone can check an approval with no further proof, and forgers have unlimited computation. So the recursive design signs first, and the logged design has its device prove. Another way out is algebra, in the form of [a lattice key that can be disguised](03-keys.md).

## All twelve

The other nine designs each try a further idea. Four are relatives of the main three, and the last five form a family around the first of them, the cell design. They offer different features, so the sizes are not a ranking.

| Design | Idea | Upload, kB | Block proof, kB |
|-|-|-|-|
| **Recursive** | Merge with hashes | 81 | 60 |
| [Prime](notes/systems/prime-design.md) | Use the 128 kB recursive proofs, but keep more of Tachyon's own structure | 128 | 107 |
| [Tower](notes/systems/tower-specification.md) | Stack just four levels of proof, and let only the miner merge | 145 | 101 |
| **Lattice-node** | Merge by folding | 286 | 84 |
| [Hash-node](notes/systems/hash-node-design.md) | Prove the same facts with hashes | 71 | 60 |
| **Logged** | Leave digests on chain, and log the merges | 156–249 | 22–90, by stage and load |
| [Flat](notes/systems/flat-design.md) | Leave digests on chain, with no merging and a standard signature | 710 | 311 |
| [Cell](notes/systems/cell-design.md) | Build every transaction from copies of one two-input unit, for a wallet that remembers almost nothing | 59 | 60 |
| [Registry](notes/systems/registry-specification.md) | Have the wallet remember a key for each payee, so that repeat payments need no ciphertext | 89 | 67 |
| [Sealed-cell](notes/systems/sealed-cell-design.md) | Give the cells' signatures a proof of their own, which hides whether an account needs one signer or fifteen | 114 | 60 |
| [Standard-parts](notes/systems/standard-parts-design.md) | Rebuild sealed-cell on ML-DSA-87 and ML-KEM-1024 | 143 | 71, with recursion |
| [One-proof](notes/systems/one-proof-design.md) | Shape the cell's proof to be cheap to merge | 61 | 61 |

The flat design's sizes fall to 287 and 103 kB with [sharper coding bounds](notes/short-proofs/shorter-proofs-priced.md), though its privacy theorem covers only the larger format.

Only the logged and flat designs prove extraction. The other ten assume it for their recursion, outright or through heuristics that come to nearly the same thing. (Standard-parts can also do without recursion, on two or three uses of the random-oracle heuristic, with [a proof of 206 kB](notes/systems/seal-oracle-steps.md) for 512 payments.) Six of the ten (recursive, hash-node, cell, registry, sealed-cell and one-proof) also obtain zero knowledge from [a simulation trapdoor](08-zero-knowledge.md), following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates such a secret, but whoever found one could forge proofs.

All twelve need correct circuits, which we mostly test rather than prove. Where [a Lean theorem](lean-index.md) covers them, it mostly rests on a compiled check like the recursive design's. The designs' privacy arguments range from sketches to theorems about model wallets.

Against [quantum attackers](12-quantum-proofs.md) we bound the creation of value in the logged design's first stage and in a variant of the flat design. We also have figures for [the hash-node design](notes/systems/hash-node-design.md), on a chain that does not admit ML-DSA-87, and for [the cell family](notes/systems/cell-transfer-bounds.md). They assume the heuristics for recursion, treat the hashes as ideal, and count the hash calls of [one class of attackers](notes/quantum-proofs/tower-quantum-theorem.md). At $2^{40}$ payments they lie between 58 and 65 bits, counted to where the bound reaches 1. Scanning by $2^{30}$ wallets, which they leave out, lowers 58 to 57. At $2^{48}$ payments the hash-node figures fall to 44 and 51.5, counting queries or input length, while the cell design's stay near 62. A proved quantum security level for a whole design is open.

## Where they go wrong

The theorems say that a ledger obeys its rules and that spends were approved. A user can lose money while all of that is true. Four kinds of fault recur in our designs.

**Paying twice.** A wallet restored from its seed knows nothing of a payment that is still waiting to be mined. If the user tries again and the wallet picks other notes, both payments go through. No note was spent twice, so no validator objects. On the recursive design's ledger, take a lone signer who remembers nothing and can ask nobody who recalls the first attempt. To pay exactly once, it [must link or wait](notes/wallets/paying-once.md): have a transaction mined that links to that attempt, or wait until the attempt can no longer be mined. Most of our designs have a way to pay twice, and [Chapter 10](10-wallets.md) takes up the problem.

**Founding a shared account.** Suppose that an account lists three keys, any two of which can spend, and that Alice is meant to hold two. So Alice loads the list into a device twice, and each time it confirms that its key is there. But if the device does not say where, it may have found the same entry both times, while a dishonest founder holds the other two. So [the prime design's device](notes/systems/prime-device-spec.md#attacks-that-shaped-the-rules) shows its place in the list, and the members must compare what they see.

**Fragile signers.** A glitch can make our hash-based signers use a one-time key twice, as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). Our devices that prove give away their key if they answer two challenges on the same randomness, as in that of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). Two builds of the firmware that differ slightly can do the same harm with no glitch.

**Relaying merges.** We would like miners to take a merged proof without downloading the proofs behind it. But such a miner cannot tell real payments from invented ones, and so cannot tell which merges are worth fetching. [We tried three relay rules](notes/wallets/merged-proof-relay.md) of our own on a toy network, and under each an attacker can waste more work than it pays for.

A signature, a proof and a ciphertext each have a security game to design against. For a wallet that is copied, restored and lied to, we had to write the games as well, and that is where most of these faults lie.

## Appendix. Limits of each design

These are the main limits besides paying twice, for anyone who would build on a design. Each link leads to the rest, and often to a repair.

- **[Recursive](notes/systems/recursive-design-specification.md).** Founding a shared account rests on duties of its members that nothing enforces, and can lose funds if one is skipped. An injected fault can get a refused payment signed or expose the signer's key, and a payer can plant notes that mark a payee's later spends.
- **[Prime](notes/systems/prime-design.md).** Funds rest on duties that no validator can test: members must compare their devices' screens when they found a shared account, and all builds of the firmware must sign alike. A wallet can leave its own small notes uncredited.
- **[Tower](notes/systems/tower-specification.md).** If the members of a shared account lose their copy of its description, one member can hold the funds to ransom. A glitch can make the signer reuse a one-time key, and [two builds that disagree on one seed allow a forgery](notes/short-proofs/short-tower-block.md).
- **[Lattice-node](notes/systems/lattice-node-design.md).** One member of a shared account can kill its pending payment, and anyone can stall a wallet by paying it many tiny notes. [The prototype](notes/systems/lattice-folding-build.md) is not constant-time, and lacks the waits that hide timing, the relay rule and the design's rule for retries.
- **[Hash-node](notes/systems/hash-node-design.md).** A wallet with more than 64 notes shows their number and age by how long it takes to pay, and anyone can push it past that limit with small gifts. The moment when a wallet first releases its proof to strangers can show that an account is shared. A miner that does not prove depends on others for its proofs, and no rule pays them.
- **[Logged](notes/systems/logged-design.md).** A fault that makes the device answer two challenges on the same randomness reveals its key. Founding a shared account needs storage that the host cannot write. An attacker with 128 network addresses can shut wallets out of the network.
- **[Flat](notes/systems/flat-design.md).** Paying an address that was made for another network burns the money. If the chain splits in two under one identifier, the host chooses the half on which to pay.
- **[Cell](notes/systems/cell-design.md).** Precisely placed faults in 256 approvals reveal the signer's key, and mergers can censor payments unless miners merge. An attacker who intercepts the founding of a shared account can gain a view of it with $2^{64}$ hashes.
- **[Registry](notes/systems/registry-specification.md).** Wallets must keep state. Once a payer has opened a channel to a payee, the 16-byte output header of each payment holds a tag, derived from their shared key, that the payee looks up to find the note. A host that is rolled back unnoticed repeats tags, which links its payments. A channel can also be opened off chain, through a mailbox. In that case the payee must record it in a log of its own, and such a channel is not safe against a malicious host on the payee's side. The theorem on theft assumes firmware that reads each datum once and counts a button press only for the page shown.
- **[Sealed-cell](notes/systems/sealed-cell-design.md).** A wallet's timing and its choice of notes leak information. The signer derives its randomness partly from a digest of its firmware, and the prototype's digest does not cover the libraries that the program loads. So with a stuck random source, a library update that changes the signer's output can reveal its key.
- **[Standard-parts](notes/systems/standard-parts-design.md).** Two addresses of one account can be linked one time in four.
- **[One-proof](notes/systems/one-proof-design.md).** Mergers can censor payments. In our models, a builder that takes strangers' merges can be stalled for at most about 1% of the fees, so our rules have every builder prove everything for itself. A cheaper rule that is safe is an open problem.

In most of the designs, the members of a shared account must back up its description as well as their seeds.
