# 7. Merging proofs

One of our hash-based proofs of a payment takes 81 kB, so a block of 500 payments would carry 40 MB of proofs. Tachyon has the remedy: anyone can take Alice's proof and Bob's, knowing neither's secrets, and *merge* them into one proof of the same kind. That proof can be merged again, until one covers the whole block.

Curves suit this job because their commitments add. If $C_1$ and $C_2$ commit to the long vectors $s_1$ and $s_2$ behind two proofs, then $C_1+cC_2$ commits to $s_1+cs_2$. For a random challenge $c$, checking this one combination is almost as good as checking both vectors. And the check can wait, since the combination can be combined again. This is *folding*, as in Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), and Nova, by [Kothapalli, Setty and Tzialla](https://eprint.iacr.org/2021/370).

Hashes and lattices can each do the job, in under a second per merge. The hard part is the security proof, which for practical systems usually gives way to an assumption. We can get it back, if each payment leaves about 0.6 kB of its proof on chain.

## With hashes, verify both proofs

A hash-based proof commits with Merkle trees, whose roots do not add. So the merger takes the direct route, and proves "I ran the verifier on two proofs, and it accepted both." This is *recursion*. The two proofs are the merge's *children*, and the computation being proved is written out as a *circuit*.

The catch is that the verifier has to fit inside the circuit that it verifies, twice over. A verifier that reads the whole circuit never will.

But our verifier needs the circuit for only two numbers. Each is a weighted sum over a large public table that describes the circuit. So the merge takes these numbers on trust, and writes an IOU for each: "this sum over the table has this value." Two children make four IOUs, and each child brings one more from its own past.

These IOUs add even though Merkle roots do not, because they are all about the same public table. The merge takes a random combination of the six, and a short protocol called a sumcheck reduces it to a single IOU, no larger than the one that a child brought. If any of the six was false, then almost surely so is the new one. At the end a validator, who is in no circuit and can afford to read the table, settles the last proof's IOUs, and with them all those below.

The idea comes from Halo, and it needs no curve. It gives us [an 81 kB proof that can verify two of its own kind](notes/recursion/self-verifying-proof-format.md), built on BLAKE3 alone. In [the recursive design](notes/systems/recursive-design.md), our ledger on such proofs, a merge takes about 0.7 s. The miner verifies the last merge inside a smaller proof, of 60 kB, and only this *final proof* goes on chain.

## With lattices, fold and split

A lattice commitment to a vector $s$ is $As$, for a public matrix $A$. This is linear, so it folds just as a curve commitment does. But it binds only while the entries of $s$ are small, and every fold makes them larger.

The cure, which Boneh and Chen use in [LatticeFold](https://eprint.iacr.org/2024/257), is to split numbers into digits. Say that we fold vectors of bytes, and one entry of the result is 9,000. The next merge writes it as $40+256\cdot 35$. Doing this to every entry gives two vectors of bytes, which are small enough to fold again. A cheater could open any commitment with a large vector, so the merge must also prove that the vector it split was small. We show how to [fit all these checks on two children into one circuit](notes/recursion/module-sis-closed-merge.md).

In [our lattice ledger](notes/systems/lattice-folding-build.md), which uses a variant of that merge, merging takes about 0.2 s. The price is in bytes: each proof has to carry its folded vector, and takes 286 kB. The final proof is again hash-based, and takes 84 kB.

## Why the security proof does not come along

To show that nobody can create money, we want an *extractor*: an algorithm that takes any attacker whose block is accepted, and recovers the *witness* of every payment, meaning its coins, amounts and keys.

For one hash-based proof this is well understood. We model the hash as a random oracle, so that the attacker has to ask us for every hash value. Its queries show us what went into its Merkle trees, and we read the witness off them.

Now try this on a merge. Its witness is Alice's proof and Bob's, and we would like to extract from those in turn. But they were checked inside a circuit, by the code of BLAKE3. We cannot replace that code by a random oracle, because an oracle has no code. So there are no queries to read, and the argument stops one level down. To carry on as if that code were an oracle is what we call the *random-oracle heuristic*. In a fixed stack of proofs it can be applied [one hash at a time](notes/recursion/short-proof-tower.md), and the losses add.

The obstacle is real. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no short proofs for general computations that call the oracle. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) make a standard proof system accept false statements, using a circuit that computes its own challenge, in intermediate values to which the prover never commits. Our 81 kB proof [does commit to those values](notes/recursion/recursive-build-census.md), but we have no proof that this is enough. Note 000001 makes [the same check](../000001-threshold-ml-dsa/security/recursion-fiat-shamir.md) on its own proofs.

Folding meets the same obstacle, since its circuit must hash to recompute each child's challenge $c$. It has a second one too. Its extractor *rewinds* the attacker, running it again with another challenge so as to solve for $s_1$ and $s_2$. If opening a child takes two runs of its parent, then a grandchild takes four, and a proof 64 merges down takes $2^{64}$.

So both of our designs *assume extraction*, as practical recursive systems generally do. What we prove are single steps: one hash-based proof with an ideal hash, and one interactive step of [the lattice fold that our ledger uses](notes/systems/lattice-node-design.md#3-one-step-of-the-fold), under Module-SIS and Ring-SIS, if its circuit states the verifier's checks. Unless [the depth is capped](notes/recursion/bounded-depth-merging.md), we even have to assume that the descent ends. A proof that was its own descendant could vouch for anything, with no payment at the bottom.

Merging only once does not escape the problem. [One proof that verifies all of a block's proofs directly](notes/recursion/masked-wallet-aggregation.md) takes 85 kB for 16 payments and 152 kB for 910, against recursion's 60 kB. We can prove that its maker held the wallets' proofs, but there the extractor stops, just as before.

A lattice trapdoor can take over at that point. If each inner statement carries its witness [under a key that the reduction plants](notes/systems/one-proof-ledger.md), the inner proofs need only be sound. That soundness is still an assumption, and we still extract from the outer proof with an ideal hash. The price is again in bytes: a wallet's upload for a payment grows from 158 kB to at least 401. [Note 000001](../000001-threshold-ml-dsa/ideas/aggregate/merging.md#security-of-a-single-merge) merges aggregates of signatures once in this way, and shows [when such a trapdoor is forced](../000001-threshold-ml-dsa/ideas/walls/aggregation-bounds.md#short-inner-proofs-require-a-hidden-trapdoor).

## A public log brings the proof back

Look again at what a verifier uses its hash for. It checks Merkle paths, and it derives challenges. Only the challenges need a random oracle, since collision resistance is enough to make a Merkle tree binding. And deriving them takes very little data: one digest for each round of the proof.

So we use two hashes, and split each proof in two. Its *stub* is the short list of digests, and its *body* is all the rest. Alice's stub and Bob's go on chain, and validators derive the challenges from them directly. The merger proves only "I know bodies that pass under these challenges," and throws the bodies away. The merge's own stub joins the others in a public *log*, and its body can be merged in turn. No circuit ever calls the oracle. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) likewise derive a proof's first challenge outside the circuit, and [Chen](https://eprint.iacr.org/2025/1905) keeps the oracle out of the circuits of lattice folding.

That removes the first obstacle, and runs us into the second. The Merkle trees now use an ordinary hash, so the extractor has no queries to read and must rewind. Alice's body lies inside the witness of a merge, whose body lies inside another, and the reruns multiply at every level.

Our way out is to make each merge show a tiny piece of its witness, which holds only bodies that were handed to strangers anyway. Suppose that the witness were just two numbers, $u$ and $v$. After committing to them, the merger gets a challenge $x$. It must write $u+vx$ in the log, and prove that value correct. Say that the log shows 13 for $x=2$. The extractor rewinds the attacker and gives it $x=5$, and now the log shows 22. So $v=3$ and $u=7$. The extractor has only read the log, so it makes no difference how deeply this merge was buried.

A real witness takes many more reruns. The attacker may also lie in some of them, since the proof of each value is buried too. [Our theorem on merging](notes/recursion/merging-cutting-proofs.md) copes with both. Its extractor's time grows only linearly with the number of proofs allowed below a merge, however deeply they are stacked.

We build a whole ledger this way, [the logged design](notes/systems/logged-design.md), with merges up to 16 levels deep. Suppose that its oracles are ideal, its circuits are correct, and collisions take the generic birthday work. Then, under the other [conditions of Theorem A](notes/systems/logged-design.md#safety), a classical attacker provably needs about $2^{111}$ work or more to create money with probability 1/2.

## What the log costs

Rewinding turns an attacker who does work $T$ into a collision finder who does about $T^2$. So digests have to be about twice the usual length, and a payment leaves ten of them, of 60 bytes each. Here is what a fully merged block keeps, for payments with two inputs, a payee and change. We leave out the [encrypted memo](09-delivery.md) for the payee, which adds about 2 kB per payment in every row. The last row is for the logged design's second stage, the one that merges. [Chapter 11](11-designs.md#what-a-payment-costs) prices the first stage, where the final proof checks the wallets' proofs directly.

| | Final proof, shared by the block | Each payment's own bytes |
|-|-|-|
| [Hash-based recursion](notes/systems/recursive-design.md) | 60 kB | 0.35 kB, with a third output for unused fee |
| [Lattice folding](notes/systems/lattice-folding-build.md) | 84 kB | 0.41 kB |
| [Hashes with a log](notes/systems/logged-design.md), second stage | 22–38 kB, growing with the block | about 0.9 kB, with the digests |

The merges' entries in the log add 12–128 kB to a block of 910 payments, depending on how many parties merged, and the totals here are for one merger. In a quiet block of 16 payments, the log's shorter final proof wins: a payment comes to 2.4 kB in all, against 4.1 kB with recursion. In a busy block of 500, recursion falls to 0.47 kB, while the log stays near 0.9 kB. [Our estimate for Tachyon](conventions.md#tachyons-sizes), about 0.8 kB without a third output, lies between them.

The log also makes work for validators, who spend [about 0.7 ms](code/systems/logged-design/chain/run_times.out) on every payment of a busy block, where recursion has them check one proof per block in about 10 ms. And everyone can see which payments were merged with which.

Some of this price is forced. If no circuit computes a proof's challenge, then a validator must, or a cheater could make the challenge up. Take proofs that need their witnesses and are zero-knowledge in the usual way, by a simulator that programs the oracle. [We show](notes/recursion/merge-barriers.md) that validators must then ask the oracle at least once for every proof merged. The argument is close to one of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542). For trees of proofs about signatures, [note 000001](../000001-threshold-ml-dsa/ideas/walls/aggregation-bounds.md#merging-at-any-depth) proves a similar bound.

## In theory, one faulty step is enough

Could we do without both the log and the oracle? It helps to ask the extractor for less. If a history of merges ends in a false claim, walk back along false claims until we reach a step whose inputs were all true. That *fault*, perhaps a forged signature, is all that a security proof needs. A short proof has no room for a whole history, but it has room for one step.

This works when some secret makes it easy to tell true claims from false. For a toy case, let each claim say that a number is a square modulo $N$, which the factors of $N$ decide. Every proof carries room for one step, under homomorphic encryption, and every merger updates it by running an encrypted test from the public parameters. In the real system that test is blank. The security proof swaps in the true test, factors and all, and nobody can tell. Now each merger unknowingly passes on any fault from below, and at the top the extractor decrypts it. Mergers are held to this procedure by *batch arguments*, short proofs of many small statements that need no oracle.

This gives [proofs of fixed length at any depth](notes/recursion/fault-extracting-pcd.md), building on [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678). Our proofs need a trusted setup, with the test fixed before it, and rest on LWE and a circular form of it. [A second version](notes/recursion/lwe-proof-carrying-data.md) assumes only LWE. Both show what is possible and no more: in the second, a proof has over $2^{234}$ bits even at LWE dimension 128, which is too small to be secure.

## Two out of three

We would like repeated merging that is practical, leaves only one short proof on chain, and has a security proof. Recursion and folding have the first two properties, the log has the first and the third, and fault extraction has the last two. We know of no construction with all three. Against [quantum attackers](12-quantum-proofs.md), even the log has no security proof at practical sizes.

---

[Contents](README.md#contents) · Next: [Zero knowledge](08-zero-knowledge.md)
