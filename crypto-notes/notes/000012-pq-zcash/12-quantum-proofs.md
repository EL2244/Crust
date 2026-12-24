# 12. Proofs against quantum attackers

A security proof that rests on a curve has only classical attackers to consider, since [Shor](https://arxiv.org/abs/quant-ph/9508027)'s algorithm breaks its assumption. And a classical attacker is a convenient thing. The proof's *reduction*, which uses the attacker to break the assumption, can write down everything that the attacker hashes. It can also *rewind*: save the attacker's state, and run it again to get a second answer.

A quantum attacker allows neither so easily. Writing down what it hashes is a measurement, which disturbs it, and its state cannot be copied. So when we build from hashes and lattices, which of our proofs carry over?

That depends on what the reduction does to the attacker. If it only listens, the proof carries over unchanged. If it reads the attacker's hashes, the proof has to be redone, and for hash-based proof systems the price is about that of Grover's search. Rewinding is the hard case, and we follow it as far as a whole ledger.

## Listening is free

Suppose that an attacker creates a hidden coin, or *note*, worth 1, and later spends it as a note worth 100. The chain holds only a commitment to the note, which is a hash of its contents. If the attacker hands us the contents both times, we have two strings with one hash. It makes no difference what kind of computer found them.

The same goes for a reduction that runs the attacker once, reads only its classical messages, and counts no queries to a random oracle. The bound keeps its form, with each assumption now taken against quantum attackers. We call this the *one-run lift*, and [state it exactly](#the-one-run-lift) at the end of the chapter. [Unruh](https://arxiv.org/abs/0910.2912) lifts statistical security in this way, and [Song](https://eprint.iacr.org/2014/709) gives a general framework for such arguments. [Note 000001](../000001-threshold-ml-dsa/ideas/methods/quantum.md) takes the same step for threshold signatures.

If attackers handed over their secrets, listening would be enough to show that [a ledger creates no money](notes/systems/thin-ledger.md). But a real attacker sends a zero-knowledge proof. The reduction must *extract* the secrets behind it, the *witness*, and with our hash-based proofs that takes more than listening.

## Reading queries costs a square

In a hash-based proof, the prover commits to long strings with Merkle trees, and Fiat–Shamir turns each root into a challenge. A cheating prover keeps trying until a challenge happens to let it through. If a fraction $\varepsilon$ of the challenges are lucky, then $T$ classical hash queries succeed with probability about $T\varepsilon$. Grover's search raises that to about $T^2\varepsilon$.

With long enough digests, nothing does much better. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove this when the hash is a random oracle that can be queried in superposition. They use [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, which keeps the table of queries in superposition too, where the attacker cannot notice it. The reduction measures the table once, at the end, and reads the witness from it.

The square is expensive, because a stronger proof needs both more Merkle paths and longer digests. But Grover's search gets its full speedup only from queries made one after another, and a century has fewer than $2^{62}$ nanoseconds. An attacker with $2^{128}$ queries must make most of them side by side. [We show](notes/quantum-proofs/depth-bounded-quantum-soundness.md) that if it has time for only $D$ batches of queries, then $T^2\varepsilon$ falls to about $DT\varepsilon$, whatever it does with the Merkle trees. Our proof needs each hash input to name its place in the trees. [Lean](lean/quantum-proofs/depth-bounded-quantum-soundness/) proves the bound, and [note 000001](../000001-threshold-ml-dsa/proofs/aggregate-quantum-extraction.md) proves a similar one for aggregates of signatures.

Here is what that means for the size of a *block proof*, which verifies the proofs of all the payments in a block and takes their place on chain.

| Quantum queries at which our bound reaches 1 | $\varepsilon$ | [Computed size](code/quantum-proofs/depth-bounded-quantum-soundness/sizes.out) |
|-|-|-:|
| $2^{62.7}$ | $2^{-128}$ | 53 kB |
| $2^{128}$ | $2^{-259}$ | 236 kB |
| $2^{128}$, in at most $2^{62}$ batches | $2^{-193}$ | 140 kB |

The first row is simply a proof sized for about $2^{128}$ classical queries. The last two rows agree only where the bound reaches 1. Below that point it falls as $T^2$ in the second row and as $T$ in the third, staying under $2^{-20}$ up to $2^{118}$ and $2^{108}$ queries. The bound covers only the block proof itself. The proofs inside it need another argument.

## A sponge passes for a random oracle

These bounds treat the hash as one random function, but a real hash has parts. SHA-3 and SHAKE are *sponges*. They add each block of the message into a state, and then apply a public permutation. The state has $c$ hidden bits, the *capacity*, which input and output never touch. An attacker can run the permutation for itself, forward or backward, in superposition. Does that help?

To show that it does not, one builds a *simulator* that is given a random function, and fakes a permutation whose sponge appears to be that function. If nobody can detect the fake, the sponge is called *indifferentiable*, and the permutation gives an attacker nothing that it could not have made up.

[Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) proved that the sponge on a random permutation is indifferentiable against quantum attackers. For blocks of at least $c$ bits, their bound lasts up to about $2^{c/9}$ queries. [We extend this](notes/quantum-proofs/sponge-quantum-indifferentiability.md) to about $2^{c/3}$, which is where a generic quantum search starts to find collisions in the hidden bits. For SHAKE256, that is $2^{171}$ queries against $2^{57}$, both before constants.

We compare two worlds, the real one and the simulated one, by their tables of queries. Take a message of two blocks, $a$ and $b$, and suppose that the attacker asks only for the hash of $ab$. The real sponge calls the permutation on $a$, adds $b$ to the answer, and calls it again, so its table has two entries. In the simulated world the random function has one entry, for $ab$, and the simulator has seen nothing. A classical proof could ignore the spare entry. But a quantum table is entangled with the attacker, and to match the two worlds we have to erase that entry reversibly.

What holds the first entry in place is that its answer appears in the input of the second. So we relabel the second entry by its message, $ab$, in place of that input. Nothing then depends on the first answer, which is left in a nearly uniform superposition, and that is just how a compressed oracle represents "never asked". Nor do we lose anything by forgetting that $a$ was in the table, since any table with $ab$ must have had $a$.

The proof builds on [Carolan's](https://eprint.iacr.org/2025/1734) compressed oracle for permutations, and on [Kim's](https://eprint.iacr.org/2026/2135) sharp bound for its error. It needs a random permutation in place of SHA-3's own. [Lean](lean/quantum-proofs/sponge-quantum-indifferentiability/) proves Kim's bound, in [the form that we state](notes/quantum-proofs/sponge-quantum-indifferentiability.md#2-the-compressed-permutation-oracle), and ours for inputs of capped length. A short argument on paper removes the cap. The same method covers prefix-free Merkle–Damgård chains over a random function, but it does not reach the cipher inside [the BLAKE calls of many of our prototypes](notes/systems/hash-modes.md).

## Rewinding with one copy

If validators check every payment's proof themselves, then [reading queries extracts every witness](notes/quantum-proofs/three-hash-ladder.md). But when a block proof checks them, its circuit must run the hash in their Merkle trees. A hash with code is no longer an oracle, so there is no table of queries to read. Lattices offer [a way around this](notes/systems/one-proof-ledger.md), in which each witness is encrypted to a public key that the reduction plants, though the proofs must still be assumed sound. With hashes alone, we rewind.

A classical reduction recovers a tree's contents by rerunning the prover on fresh challenges, each of which opens a few more positions.

A quantum prover may not survive being read. [Ambainis, Rosmanis and Unruh](https://eprint.iacr.org/2014/296) show that the danger is real: relative to a suitable oracle, a cheater can hold a state that answers any one challenge, but never two. So [Unruh](https://eprint.iacr.org/2015/361) asks more of the hash than collision resistance. A hash is *collapsing* if someone who holds a superposition of preimages of one digest cannot tell whether it has been measured. Even then, just learning whether a run was accepted disturbs the prover. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) found a way to repair its state after each run, and [Chiesa et al.](https://eprint.iacr.org/2025/947) extended this to proofs with many rounds, using polynomially many runs.

[Our reduction](notes/quantum-proofs/quantum-kilian-rewinding.md) repairs nothing. We care only that the prover stays convincing. Its probability of being rejected is the average value of a quantum observable, which we call its *energy*. Measuring an observable leaves its average unchanged, whatever else it does to the state. So we arrange for a measurement of the energy to do the reading.

Take a tree with one position, which the prover always opens to a value $m$. We set an empty register beside the prover, and add to the observable a term that swaps "empty" with whatever is opened. The term is weak, so the energy still nearly measures rejection. But the states of definite energy are now $|\text{empty}\rangle+|m\rangle$ and $|\text{empty}\rangle-|m\rangle$, so measuring the energy leaves the register half full. We look in it, and find $m$ half of the time. Looking costs almost no energy, since only the weak term involves the register.

A real tree gets a register for each position, and we fill them together. Collapsing deals with a prover that holds several openings of one position at once. For interactive proofs with any number of rounds, the number of runs is then linear in the length of the strings, as it is classically. The overhead is still large: for a million symbols and an error of $2^{-20}$, we need [about $2^{61}$ runs](code/quantum-proofs/quantum-kilian-rewinding/constants.out) where a classical reduction needs $2^{40}$. Nobody has to run the reduction, but the hash must withstand an attacker that patient, so its time is [paid for in longer digests](notes/quantum-proofs/table-filling-extraction.md).

## A whole ledger from one witness

[The flat design](notes/systems/flat-design.md) is a ledger with just two layers: a proof from each wallet, and one block proof over them. A few digests of each wallet's proof stay on chain, and validators compute the Fiat–Shamir challenges from them, outside any circuit, so the challenges can still come from an oracle. The reduction gets the wallets' proofs out of the block proof by reading queries, and then rewinds for their witnesses.

Now return to the note that was created as 1 and spent as 100. Each of the two payments may have a perfectly good witness, and the collision appears only when we put them side by side. A classical reduction extracts one, restores the attacker and extracts the other. Fiat–Shamir proofs need a different quantum rewinding from the one above, and ours uses up the attacker's state on the first witness.

So [we change the ledger](notes/quantum-proofs/flat-ledger-quantum-variants.md). Each wallet's proof also carries the contents of its notes, encrypted under a 256-bit key that only its prover knows, and proves that the ciphertext is right. The reduction can find such a key by Grover's search, in about $2^{128}$ hash calls. It guesses which spend is at fault, searches for that payment's key and for the key of the payment that made the note, and reads off the collision.

Such a reduction sounds useless. It makes about $2^{130}$ calls in all, and on [a full chain](notes/quantum-proofs/quantum-ledger-reductions.md#6-the-ledger-with-a-searched-key) of $2^{38}$ payments its guess is right about once in $2^{40}$ tries. But it only has to beat the generic attack on the hash. Our note commitments have 480 bits, and with as many calls a generic quantum search finds a collision only about once in $2^{90}$.

The reduction saves its one rewinding for a payment whose ciphertext is no good, such as one that spends a note which was never created. There one witness is enough. It has a Merkle path from that note to the root of the chain's tree of notes, and this path must collide somewhere with the true tree.

The result is a bound on creating money, spending a note twice and altering an approved payment. Among [its hypotheses](notes/quantum-proofs/flat-ledger-quantum-variants.md#hypotheses) are two quantum random oracles and correct circuits. It says that an attacker either is lucky, at Grover's rate, or yields explicit programs that find collisions in the circuits' hash or show that it is not collapsing. Those programs are slow, and use quantum random-access memory. [Lean](lean/quantum-proofs/quantum-ledger-reductions-set/) proves the bound at these widths and proof sizes, with notes in a simpler format. It takes the block proof's soundness as given, among [other hypotheses](notes/quantum-proofs/flat-ledger-quantum-variants.md#appendix-b-other-figures-the-prototype-and-lean), and does not count the programs' time.

Suppose that the programs do no better than they could against an ideal hash. Then the bound keeps an attacker below even odds up to about $2^{63}$ queries, close to the $2^{64}$ of Grover's search for a 128-bit key. This is a heuristic rather than a security level, since no circuit computes an ideal hash. It charges the attacker only one step of work for each query. It also leaves out some honest work that the programs must rerun, namely mining and wallets' searches for their payments. Enough of that would make the bound vacuous, though mining drops out if the proof of work is ideal too, under [conditions on miners and on difficulty](notes/quantum-proofs/quantum-ledger-reductions.md#what-the-bound-is-worth).

[The logged design](notes/systems/logged-design.md) also keeps a few digests of every proof on chain, for validators to derive the challenges themselves. In [its first stage](notes/systems/logged-ledger-theorems-stages.md) the block proof checks the wallets' proofs directly. Hence, as before, proofs are combined only once, and the same route bounds the creation of money. A one-way upgrade opens the second stage, where anyone can also merge proofs; the bound ends with that stage's first block, even for older notes. Both ledgers' bounds assume that devices, which hold the seeds and approve payments, are called classically, and that upgrades and their dates are fixed in advance.

When parameters are sized for the bound on the changed flat design, a wallet's upload is large and grows slowly with the history its proof must cover. After twenty years it is 366 kB. But in a full block a payment leaves only 870 bytes on chain, against [our estimate](code/shared/tachyon-sizes/) of 775 for Tachyon, both before the message that delivers the note.

## What is open

The largest gap is merging, in which proofs verify proofs that verify others. Our quantum bounds for it each give up something. One [leaves an estimated 12 kB on chain for every merge](notes/quantum-proofs/keeled-merges-quantum-game.md), and is loose even so. One needs [an ideal oracle that nobody knows how to build in software](notes/quantum-proofs/quantum-query-pcd.md). Another [rests on LWE](notes/recursion/lwe-proof-carrying-data.md), with a trusted setup and proofs far too large to write down. Lattices can also merge proofs by *folding*, which takes a random combination of their commitments. By rewinding we reach [one fold](notes/quantum-proofs/quantum-lattice-fold-extraction.md), and Lean proves that theorem from bounds on the advantages of its reductions. [Our way to reach any depth](notes/recursion/hidden-queries-lattice-folds.md) has the verifier read tens of megabytes per merge.

Privacy must also hold against an attacker who records the chain today and gets a quantum computer later. With ideal proofs and other ideal parts, [we can show that it does](08-zero-knowledge.md) in some restricted games. For the flat design, with its real proofs, [we prove it](notes/quantum-proofs/quantum-ledger-privacy.md) using two quantum random oracles. We assume that the encryption of memos is pseudorandom against such an attacker, and so is the Keccak sponge that the circuits compute, when it runs under secret keys. The ledger may show only what the flat design's classical privacy theorem lets it show: public numbers like fees, the plans and secrets that its game marks as open at their first use, and whether two things, two planned payments for instance, are the same. [That theorem's hypotheses](notes/quantum-proofs/quantum-ledger-privacy.md#what-we-keep-and-what-we-add) are also retained, including that nobody records the wallets' private links to devices and provers, or those that carry addresses. With the prototype's 16-byte tags, our heuristic numbers leave the quantum bound above 1 on a full chain.

The privacy proof rewinds only to show that no payment was forged, and this attacker was still classical while the payments were being made. So the theorem needs that nobody's action ever depends on quantum work. For an attacker who is quantum throughout we have a sketch, on the ledger changed as above.

Finally, how nearly collapsing is a real hash? For a sponge on a random permutation, [our bound](notes/quantum-proofs/sponge-collapsing-bound.md), which is proved in Lean, has the same order as the bound on finding a collision. For a fixed hash we can only borrow that figure.

## The one-run lift

Consider a security game that is classical, and that limits the number and length of the attacker's messages. The attacker's final output counts as a message. A *strategy* is any deterministic rule, efficient or not, for choosing the next message from the conversation so far.

**Lemma (one-run lift).** Suppose that a proof passes from game to game by steps of two kinds.

1. *Statistical steps.* For every strategy, the two games' answers and outcomes have distributions that are equal, or within a stated distance, or equal until a flag is raised. The game raises the flag from the messages and its own randomness. The probability of the flag, like that of winning the last game, is bounded for every strategy or by further steps.
2. *Reductions.* A reduction runs the attacker once from its start, and shows it exactly the distribution of a game. It reads only the attacker's messages, and not its randomness or its hash queries. Its success is tied to the games' probabilities by linear equations or inequalities that hold for every strategy. For example, it wins whenever a flag is raised.

Then the proof's bound holds for every quantum attacker that exchanges only classical messages with the game, and starts in a state that is independent of the game's randomness. Each assumed advantage is taken against quantum algorithms of the reduction's cost, with quantum advice if the attacker has any.

*Proof.* Given the conversation so far, the attacker's next message has a distribution that does not depend on who is answering. Draw in advance, independently, one such message for every possible conversation. The result is a random strategy, which produces the same distribution of conversations as the attacker does, with any classical partner. So each probability, in a game or in a reduction, is one and the same weighted average of the corresponding probabilities for strategies. Averaging preserves the equalities, distances and bounds of the first kind of step, and the linear relations of the second. Finally, a reduction with the attacker and one copy of its starting state inside is a quantum algorithm against the assumption, so the assumed advantage bounds its success. ∎

**Extractors.** An assumed extractor fits the lemma if it returns classical witnesses beside the messages of one run, and leaves unchanged the joint distribution of those messages and the game's randomness. The attacker and the extractor then count as one attacker, whose messages include the witnesses. The extractor's error, the probability that a proof is accepted and its witness is invalid, has no bound for every strategy. It enters as one more assumed advantage, taken for this combined attacker. That probability is a weighted average over strategies like the others, so the proof goes through. A zero-knowledge simulator belongs to the game instead: the step from real proofs to simulated ones is a reduction to zero knowledge.

**Oracles.** The attacker may query an oracle in superposition if the conditions on the steps hold for each fixed table of the oracle, and each reduction passes the queries on, unread, to the oracle of the assumption's own game. That game must then admit such queries, and the attacker's starting state must be independent of the table. We average over strategies for one table at a time, and apply each assumption to the mean over tables.

A reduction may instead supply the oracle itself, still without reading the queries, if the table has the game's distribution jointly with all else that the reduction shows. For example, it may plant uniform values from its own challenge at points that were fixed before the attacker started, in a table that is uniform elsewhere. That uniform part need not be stored. If the attacker and the reduction's own steps query it $q$ times in all, [Zhandry](https://eprint.iacr.org/2012/076) shows that an independently drawn $2q$-wise independent function in its place leaves the distribution of outcomes unchanged.

The lift puts no value on an assumed advantage, which may be much larger for quantum attackers than for classical ones. It does not cover terms that count queries to a random oracle.

[Lean](lean/quantum-proofs/one-run-lift/) proves the lemma, its forms for extractors and oracles, and Zhandry's theorem, for attackers with finite registers and games with finitely many messages and coins. It counts oracle queries and no other cost, so a reduction's running time is read off its definition. The terms that count queries need [quantum lemmas of their own](notes/quantum-proofs/quantum-oracle-kit.md), and that page lists [the forms that other notes prove](notes/quantum-proofs/quantum-oracle-kit.md#k9-extensions-and-a-conjecture).

---

[Contents](README.md#contents) · Next: [Lessons and open problems](13-open-problems.md)
