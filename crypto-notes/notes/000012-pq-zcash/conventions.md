# Terms and conventions

This page is for looking up what our pages share: their [terms](#terms), the meaning of their [security bounds](#security-bounds), their treatment of [hashes](#hashes) and [lattices](#lattices), and the basis of their [costs](#costs). [Chapter 1](01-tachyon.md) is the better introduction. Where another page defines a word or sets a value for itself, its own choice holds there.

## Terms

### The ledger

Most of these words come from Zcash and from Tachyon, its proposed next protocol. By **Tachyon's documentation** we mean its public design documents, including those of Ragu, its proof system.

On a ledger, a **note** is a private coin. Creating a note publishes a commitment to it. Spending it publishes its **nullifier**, a value that marks it as spent without showing which note it was. Zcash also has public coins, which make up the **transparent pool**.

The private part of a transaction is a **bundle** of **actions**. An action spends one note or creates one, though in some of our designs it does both. The values that it publishes, such as nullifiers and note commitments, are its **tachygrams**. A transaction may also carry a **memo**, an encrypted message that tells the payee of the new note.

A bundle's proof sees the chain through an **anchor**, a digest of the chain's state after some block. A proof together with the published values that it covers is a **stamp**.

The chain is divided into **epochs**, fixed runs of blocks. In Tachyon a note has a new nullifier in each epoch, and validators forget the old ones ([Chapter 5](05-sets.md)). So a wallet must prove that its note stayed unspent through the forgotten epochs, and a **sync service** can do that work for it without holding its keys. Many of our designs sort a closed epoch's published values into a Merkle tree, the **epoch tree**, in which two neighbors show that nothing lies between them.

A transaction that is broadcast but never mined has still exposed its nullifiers. A scheme **heals** if a late enough retry shows nullifiers that cannot be linked to the exposed ones.

We ask two things of every ledger. **Supply integrity** means that no value is created. **Spend authority** means that only approved spends pass, and its failure is **theft**. [The goals](goals.md) list everything else that we would like, both from our reading of Tachyon and from our own additions.

### Wallets

A wallet has two halves. The **device** holds the seed and signs, and its program is its **firmware**. The **host** is the untrusted computer that drives the device and makes the proofs. To pay, the host lays out a **plan** of the payment, which the device shows to the user. The user's consent is an **approval**, and what the device then sends back is its **reply**. A design allows signing and proving in **either order** if the host's proof need not wait for that reply.

An approval need not fix the anchor or the exact fee, so one approved payment can be proved in several **versions**. The payer sets aside an amount in a **fee note**. Each version takes its fee from that amount, and the note returns the rest, the **fee change**, to the payer.

Only one version can be mined, since they all spend the same notes. But a wallet that loses track of a payment may make another from different notes. To **pay twice** is to settle one debt with two valid payments in this way. It is not a double spend.

A shared account lists its members' keys, and each position in the list is a **seat**. Many designs also hash an **upgrade word** into each account or seat. This is a field reserved for a change of signature scheme. The rule for such a change is [an open problem](13-open-problems.md#open-problems). (A **word** is a value of fixed width, usually 32 bytes in a ledger.)

A **stateless signer** is a device that stores only its seed. We ask that it stay safe when cloned, restored or rolled back, and that each of its keys keep its full security for $2^{64}$ signatures. Likewise, a **stateless wallet** treats its files as a cache, which may be lost or copied, while a **stateful wallet** relies on them ([Chapter 10](10-wallets.md)).

What a wallet remembers decides how it can find its payments, which is the problem of **delivery** ([Chapter 9](09-delivery.md)). Five wallets recur.

- The **scanning wallet** is stateless. Every payment carries a KEM ciphertext, and the wallet tries to decrypt them all. With ML-KEM-1024 and ten payments per second, it [reads about 2 GB per day](notes/systems/daily-reads.md).
- The **channel wallet** is a stateful wallet from [the recursive design's specification](notes/systems/recursive-design-specification.md). A payer's first payment sets up a shared key, the **channel**. Later payments carry tags derived from that key, which the wallet looks up privately on a server.
- The **recursive wallet** is [another stateful wallet for the recursive design](notes/wallets/stateful-light-wallet.md), with channels and tags, and with shorter memos. It is the stateful wallet of Chapter 10. The [flat wallet](notes/systems/flat-ledger-memos.md) is its counterpart for the [flat design](notes/systems/flat-design.md), our ledger without recursive proofs.
- The **light wallet** is [stateless and has channels](notes/wallets/seed-chain-payment-recovery.md), with tags that need no counter. With an indefinite article, a light wallet is any wallet that does not download the chain.
- The **baseline wallet** stands for Tachyon in our comparisons. It is our cost model of Tachyon's delivery flow, which also uses channels and tags. We price it on the same ledger as the wallet beside it, so its figures vary with the ledger.

### Proofs

A wallet makes a **wallet proof** and **releases** it to **strangers**, who share no secret or session with the wallet. They may **merge** it with others, so that one proof stands for them all. A proof that verifies others is a **recursive step**, or a **merge proof** when its job is to combine them. A **mergeable proof** can be merged again, and a **final proof** cannot. The final proof that goes into a block is the **block proof**, and the **block prover** makes it. Several specifications and programs call a block proof a **seal**, mostly one that verifies the proofs below it in a single step. In place of recursion to any depth, some constructions use a **tower**, a fixed stack of proofs in which each level verifies lower ones. The tower design, below, is one ledger built on such a stack.

To **lift** a proof is to move it to a newer anchor. To **rerandomize** it is to make it unlinkable to the proof that it came from. To **cut**, or unmerge, is to drop part of a merge. Where this takes no new proof, a digest stays in its place.

A **challenge** is a random message from the verifier, which Fiat–Shamir derives from digests of the prover's messages. Some designs keep those digests on chain, as the proof's **stub**, while the rest of the proof, its **body**, stays off chain. Validators can then derive the challenges themselves, **outside the circuit**. A **port** is like a public input that stays off chain: a proof shares it with the proof that verifies it.

The prover needs randomness of its own, to hide the witness. This is **true randomness** if it is uniform, and **seeded randomness** if it is expanded from a short secret ([Chapter 8](08-zero-knowledge.md)).

Some proofs carry an **encrypted witness**, so that the reduction in a security argument can read the witness by decrypting it. The key is usually the wallet's own, or a public key whose secret nobody holds.

A **simulation trapdoor**, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), likewise serves the argument for zero knowledge. The circuit accepts any claim from a prover who knows a hash preimage of a fixed target. Nobody generates such a secret, since the target is a public constant. Whoever found a preimage could forge proofs.

Some small proofs use **VOLE-in-the-head**, the technique of FAEST, which [note 000006](../000006-faest/README.md#how-faest-signs) explains. The prover commits to groups of seeds and opens all but one of each group. FAEST calls a group a **repetition**, and our pages also call it a lane or a tree. (In the pages on faults, a lane is one of two runs that a device compares.)

A hash-based proof spot-checks a committed table of Reed–Solomon codewords ([Chapter 6](06-short-proofs.md)). A cheater's table may be close to a whole list of valid ones, and a **pin** is an early answer that singles out one candidate from the list. (Some pages define the word for other values that fix a choice early.) The proof's size depends on how much each spot check can be shown to be worth, and we cite three results on this by name.

- The **cube-root bound** is for the usual test, which combines the codewords with random numbers. It is Lemma 4(i) of [the coding step of a self-verifying proof](notes/short-proofs/self-verifying-proof-coding.md).
- The **polynomial-multiplier test** combines them with random polynomials instead. It is Theorem 1 of [testing with polynomial multipliers](notes/short-proofs/reed-solomon-polynomial-multipliers.md).
- The **projected-quotient test** takes one long pin in a huge field, and checks it through a short projection. It is Theorem 1 of [testing with projected quotients](notes/short-proofs/projected-quotient-testing.md). The name also covers the form with many short pins (Theorems 1G and 4 there) and [the staggered form](notes/short-proofs/projected-quotient-staggered.md) (Theorem 5), which underlies the shortest block proofs.

### The designs

A **design** is a whole ledger, which starts from an empty chain. [Chapter 11](11-designs.md) compares the twelve, and the first three here are the ones to know.

| The design | What it does |
|-|-|
| [Recursive](notes/systems/recursive-design.md) | Checks sums and signatures inside hash-based proofs that anyone can merge. Its **128 kB variant** and **81 kB variant** are named for the size of that proof, and it also has a **bounded-depth variant** |
| [Logged](notes/systems/logged-design.md) | Keeps each proof's stub on chain, so that no circuit has to derive a challenge. In its **first stage**, the block proof checks the wallets' proofs directly. In its **second stage** anyone can merge them first, and the merges' stubs form a public log |
| [Lattice-node](notes/systems/lattice-node-design.md) | Has, like Tachyon, a tree of proofs that anyone can merge or take apart, with Module-SIS folding at each node |
| [Hash-node](notes/systems/hash-node-design.md) | Has such a tree, with hash-based recursion at each node |
| [Prime](notes/systems/prime-design.md) | Uses the recursive design's proofs, but keeps Tachyon's layout where that design has its own. The name is the prime mark, as in $x'$ |
| [Tower](notes/systems/tower-specification.md) | Stacks four fixed levels of proof |
| [Flat](notes/systems/flat-design.md) | Has no recursion. It is much like the logged design's first stage, but its device signs, where that design's device makes a small proof |
| [Registry](notes/systems/registry-specification.md) | Has a fixed table of circuits, stateful wallets, and [routed nullifiers](notes/sets/routed-nullifiers.md), which prove a note unspent in a few lookups |
| [Cell](notes/systems/cell-design.md) | Builds each transaction from identical **cells**, which spend two notes and create two. A note has one fixed nullifier |
| [Sealed-cell](notes/systems/sealed-cell-design.md) | Splits the cell's proof into one for value and one for spend authority |
| [Standard-parts](notes/systems/standard-parts-design.md) | Rebuilds sealed-cell on ML-DSA-87 and ML-KEM-1024 |
| [One-proof](notes/systems/one-proof-design.md) | Has one non-recursive proof per payment, under a block proof that hides how it was assembled |

In place of cells, the recursive and tower designs divide a bundle into **groups** of four actions, and the logged design into groups of two actions, each of which spends a note and creates one.

### Signatures and KEMs

Several of our constructions are cited by name, and in tables sometimes by a code.

| Name | Code | What it is |
|-|-|-|
| Our SPHINCS+C variants | | Stateless hash-based signatures of [17 kB](notes/signing/stateless-hash-signer.md) and [29 kB](notes/signing/recursive-hash-signer.md), tuned to be checked inside a proof |
| [Ladder hypertree](notes/signing/ladder-hypertree-signatures.md) | C640 | Another such signature, which is verified in 640 hash compressions |
| [Preimage-proof signature](notes/signing/one-call-device-signatures.md) | AP | A proof that the signer knows a hash preimage |
| [AES proof signature](notes/signing/aes-proof-signature.md) | | A proof of 7.1–7.8 kB that the signer knows an AES key |
| [Wrapped ML-KEM](notes/delivery/cell-labeled-kem.md) | MK | The standard KEM, in a wrapper for anonymous delivery |
| [Diversified KEM](notes/delivery/diversified-kem.md) | D87, L34 | A lattice KEM in which one key has many unlinkable addresses, with ciphertexts of 1,584 bytes on a published parameter set. The codes name two [other sets](notes/delivery/lwe-diversified-addresses.md): the **eight-sample set** D87 (2,384 bytes) rests on ML-DSA-87's instance of Module-LWE, and the **Gaussian set** L34 (1,488 bytes) on instances of our own |

## Security bounds

### Bits

Suppose we prove that an attacker who does work $T$ succeeds with probability at most $T^2/2^{241}$. This bound reaches 1/2 at $T=2^{120}$, and we say that it gives 120 **bits**. Some pages count to where the bound reaches 1, and say so. That would add half a bit here, or one bit if the bound were linear in $T$, and more where it grows slowly. The pages on short proofs also give **bits per round**, $-\log_2$ of the round error defined below, which is not a security level by itself.

Such a figure is what a proof guarantees, and a low one is not an attack. In [the logged design](notes/systems/logged-design.md), for example, a collision of digests costs $2^{240}$. But our reduction reruns the attacker so often that it squares the work, and the bound on supply integrity gives 120 bits, or 111 in the second stage.

A figure also belongs to its model. Most of ours, like these two, treat hashes as ideal and cover classical attackers. A classical figure does not by itself give a quantum one, and [Chapter 12](12-quantum-proofs.md) explains which proofs carry over.

### Profiles P1 and P2

A cheating prover can redraw a challenge until it gets a lucky one. The **round error** $\varepsilon$ bounds the probability that one try, in any round of a proof, lets a false claim through. It includes the effect of **grinding**, a proof of work that the prover must supply with a challenge.

A search for a lucky challenge takes about $1/\varepsilon$ classical queries to the hash, or $1/\sqrt{\varepsilon}$ quantum ones. The cheater could instead look for a collision of $n$-bit digests, which takes about $2^{n/2}$ or $2^{n/3}$. So a target for security sets both $\varepsilon$ and $n$. We use two such targets, or **profiles**.

| Profile | Round error | Digests | Quantum queries aimed at |
|-|-|-|-|
| P1 | $2^{-128}$ | 256 bits | about $2^{64}$ |
| P2 | $2^{-256}$ | 384 bits | about $2^{128}$ |

P1 is our usual choice. It also asks for 256-bit keys, and aims at about $2^{128}$ classical queries. Many of our proofs take $2^{-132}$, to leave a margin. With the same digests, [note 000001](../000001-threshold-ml-dsa/ideas/aggregate/outer-proof.md) asks $2^{-142}$ a round of its aggregate proofs, to match key search on AES-128, so its sizes are not on our scale. [The toolkit for quantum oracles](notes/quantum-proofs/quantum-oracle-kit.md) adds a third profile, PD, for $2^{128}$ quantum queries at depth $2^{62}$, with round error $2^{-193}$ and 352-bit digests. At those values [our bound for one proof](notes/quantum-proofs/depth-bounded-quantum-soundness.md#round-errors-and-digests) is just below 1.

These aims ignore the constants in a full bound, which cost a few bits. To meet P2's aim, for example, we estimate that [the cell design's quantum bounds](notes/systems/cell-transfer-bounds.md) need a slightly smaller round error, and digests of about 400 bits (50 bytes). Prices for P2 at 384 bits are therefore slightly low. A design that adjusts a profile to its own constants states its values. The sets of [the registry design](notes/systems/registry-specification.md#12-security-levels-and-wider-profiles) are **P1, P2 and PD as specified**, and **wide PD**, which has a smaller round error and longer digests than PD.

### From proofs to witnesses

To prove a ledger safe, one **extracts** a witness from each accepted proof, and then does the accounting. A theorem holds **given witnesses** if it does only the accounting, and takes each witness as handed over.

Extraction is normally proved with the challenge hash as a random oracle. But a recursive circuit must compute that hash, and so leaves the model. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the model has no general succinct argument for computations that call the oracle. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that a circuit which computes its own challenge hash can make a standard protocol unsound.

So most of our designs either assume extraction, as is usual for recursion, or rely on the **random-oracle heuristic**: they argue with an oracle, and then replace it by a hash that a circuit computes. The exceptions are the flat and logged designs. Their validators derive the challenges from the stubs, so even a merge proof never computes that hash, and we prove extraction against classical attackers ([Chapter 7](07-recursion.md)). [Note 000001](../000001-threshold-ml-dsa/ideas/aggregate/aggregate.md) meets the same questions for aggregates of signatures. It calls a hash call outside the circuit *exposed* and one inside it *internal*, and extraction assumed at every level [the *recursion premise*](../000001-threshold-ml-dsa/ideas/aggregate/merging.md). Its *deferred claims* are Chapter 7's IOUs. An IOU is a merge's claim that a weighted sum over the circuit's public table has a given value, which the merge takes on trust and a validator settles at the end.

A witness also has to mean what we think it means. **Correct circuits** is the hypothesis that the constraints express the stated relation. Some [Lean theorems](lean-index.md) assume instead that a **mechanical check** passes. This is a program that tests whether the **circuit files**, the verifier's fixed data, hold the constraints that the theorem expects. The hash that fixes the circuits and the verifier is the **circuit digest**.

### Standing clauses

Every statement assumes the following, unless its page says otherwise.

- Uniform values are independent of each other, of the oracles and of the attacker.
- Amounts are range-checked, and unsigned apart from a transaction's public balance.
- Hash inputs are injectively encoded.
- Sizes, counts and thresholds are positive integers, and errors lie in $[0,1]$.
- A reduction that reruns the attacker is charged for testing and decoding the result of every run.

A statement about a ledger concerns the versions mined on an accepted chain, and counts each unspent note once. Epoch trees are padded with the largest value, and validators that forget old data keep what they need to undo blocks.

## Hashes

Proving a hash costs far more than computing it, so we often measure a circuit in **hash calls**. One call is one compression, which for BLAKE3 takes in a 64-byte block. A **query** is one use of an oracle, and is what a security bound counts. (The pages on short proofs also call a verifier's spot check a query.)

In most of our designs the circuits compute BLAKE3, and in the recursive and tower designs also TurboSHAKE128, for the epoch trees. In the flat and logged designs they compute TurboSHAKE256, by [Bertoni et al.](https://eprint.iacr.org/2023/342), whose permutation is Keccak with twelve rounds. In the lattice-node design they compute Poseidon.

A BLAKE3 call has a 32-byte key as well as its block. Put data in the key, and one call hashes three 32-byte words in place of two. Many of our circuits, such as those of [this prover](code/shared/blake3-proof/), do this, or use the counter as a label, or read 64 bytes of output in place of 32. We call these **keyed modes**, and we assume that they act as a random oracle. The assumption is ours, since the designers' claim for keyed hashing is about secret keys.

Even a Merkle tree asks more of the hash when a child sits in the key. It needs **free-start** collision resistance, in which the attacker chooses the compression's key as well as its block. Trees with a fixed key ask less of the hash, and in [one of our proof systems](notes/zero-knowledge/hiding-binary-iop.md) they cost the verifier 24% more calls.

We apply the published analyses, by [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) for BLAKE2 and by [Gunsing](https://eprint.iacr.org/2022/283) for BLAKE3, only to unkeyed hashing. To stay closer to them, some designs have a variant on **plain calls**, which are whole, unkeyed hashes. [The page on hash modes](notes/systems/hash-modes.md) states the assumption, lists its uses and prices those variants.

## Lattices

### Block sizes

We compare lattice problems by the **block size** $b$ that the BKZ reduction algorithm needs in order to solve them. The **core-SVP estimate** of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) charges the attacker for just one shortest-vector computation in dimension $b$, at a heuristic cost of $2^{0.292b}$ classical operations or $2^{0.265b}$ quantum ones. Our yardsticks are the three sets of the standard signature ML-DSA, with the block sizes that the Dilithium specification gives them.

| Set | $b$ for LWE | Classical; quantum cost | $b$ for SIS | Classical; quantum cost |
|-|-:|-:|-:|-:|
| ML-DSA-44 | 423 | $2^{124}$; $2^{112}$ | 423 | $2^{124}$; $2^{112}$ |
| ML-DSA-65 | 624 | $2^{182}$; $2^{165}$ | 638 | $2^{186}$; $2^{169}$ |
| ML-DSA-87 | 863 | $2^{252}$; $2^{229}$ | 909 | $2^{265}$; $2^{241}$ |

[A shared script](code/shared/lattice_size.py) reproduces this table. (For strong unforgeability, the specification lowers 638 and 909 to 602 and 868.) We size most of our own instances against ML-DSA-65 or ML-DSA-87. Note 000001 [prices the standards](../000001-threshold-ml-dsa/security/margins.md#five-cost-models) in five cost models.

A block size estimates the cost of solving an instance. It comes before the losses of any reduction, and a security bound usually keeps the advantage against the lattice problem as a named term. Core-SVP counts a single sieve call, so it gives lower figures than the lattice estimator's default model, MATZOV's: rows that the guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463) give for 128 bits in that model come to [about 100](notes/zero-knowledge/private-server-proving.md) in core-SVP.

The lattice-node design folds at a 255-bit modulus, so large that the estimate is an extrapolation. The pages on this folding also reduce their instances to a smaller modulus, by **modulus switching**, and give a second, lower block size. That one is what the lossy reduction guarantees.

A large modulus also matters asymptotically. [Note 000005](../000005-pq-voprf/writeup/sec/assumptions.tex), under "Size of the modulus", discusses the quantum algorithm of [Anthropic, 2026](https://github.com/anthropics/formal-math/blob/main/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf), which solves Module-LWE in quasi-polynomial time at fixed rank and growing degree when the modulus is large against the noise, and whose constants put it far out of reach. So where an asymptotic result of ours rests on Ring-LWE at a quasi-polynomial or larger ratio of modulus to noise, we take that premise against quantum attackers only below quasi-polynomial time.

### The two formulas

In a lattice of dimension $d$ and volume $V$, BKZ finds a vector of length about $\delta^dV^{1/d}$. The **root Hermite factor** $\delta$ falls toward 1 as the block size grows:

```math
\delta=\left(\frac{b\,(\pi b)^{1/b}}{2\pi e}\right)^{1/(2b-2)}.
```

For SIS with $n$ equations modulo $q$, the volume is $q^n$, and the best choice of $d$ gives a solution of length $`2^{2\sqrt{n\log_2q\,\log_2\delta}}`$. A commitment takes $n\log_2q$ bits. So one that is to bind at Euclidean norm $`\rho<q`$ needs

```math
\frac{(\log_2\rho)^2}{4\log_2\delta}\ \text{ bits}.
```

At block size 638, $\delta=1.00286$ and this is $60.8(\log_2\rho)^2$ bits, or 3.0 kB for $\rho=2^{20}$. The constant 60.8 becomes 45.3 at block size 423, 59.8 at 624 and 79.0 at 909.

For LWE we cost the **primal attack**. Take a secret of dimension $n$, and let the secret and the noise have standard deviation $\sigma$. With $m$ samples and $d=n+m+1$, the attack succeeds when $\sigma\sqrt{b}\le\delta^{2b-d-1}q^{m/d}$. The block size is the least $b$ for which some $m$ works.

Both formulas ignore module structure. Our core-SVP figures for LWE count the primal attack alone, where note 000001 adds the dual attack and the lattice estimator adds hybrid ones, so equal block sizes need not mean equal costs. ML-KEM-768 has 625 and ML-DSA-65 has 624, yet the estimator puts ML-KEM-768 7 bits lower. [A script](code/shared/lattice_prices.py) prices our main instances from stored runs of the estimator and from note 000001's core-SVP formulas, whose block sizes differ from ours by at most three. At core-SVP rates the further attacks take 1 to 3 bits off an instance with a wide secret, as in ML-DSA-65, and 4 to 13 off one with a binomial or ternary secret. The table's last column uses the estimator's count of classical gates.

| Instance | $b$ | Bits over ML-DSA-65, at core-SVP rates | In gates |
|-|-:|-:|-:|
| ML-KEM-768 | 625 | −6.7 | −7.4 |
| [List rejection](notes/keys/list-rejection-signature.md), our rerandomizable lattice signature, set 3 | 693 | +12.0 | +11.8 |
| [Shift after signing](notes/keys/shift-after-sign-signature.md), a lattice signature that the host shifts after the device signs, set II | 624 | −4.7 | −4.1 |
| [Diversified KEM](notes/delivery/diversified-kem.md), 1,584 bytes | 813 | +54.6 | +51.2 |
| [L34](notes/delivery/lwe-diversified-addresses.md), sender side | 624 | −5.3 | −5.2 |
| D87, as ML-DSA-87 | 863 | +64.1 | +63.2 |
| [Additive multisignature](notes/signing/additive-multisig-split.md), $2^{10}$ atoms (signers' short secret vectors) | 690 | +12.6 | +13.6 |
| [Authority with balance](notes/signing/authority-balance-answer.md) (one lattice answer that both signs a spend and proves balance), ternary keys | 671 | +8.7 | +10.3 |

An instance that is sized to 624 with a narrow secret can therefore be nearer to ML-KEM-768 than to ML-DSA-65.

When a scheme shows very many LWE samples, as a diversified KEM does, the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms apply as well, and [a script](code/delivery/lwe-diversified-addresses/many_samples.py) prices both for our sets. [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) survey them.

### Standard sets

NIST sorts parameter sets into five security categories. Our designs' lattice standards are mostly ML-KEM-1024 and ML-DSA-87, the category 5 sets that CNSA 2.0 names, or ML-KEM-768, the category 3 set that FIPS 203 recommends as the default. But profile P1 has the query counts of a key search on AES-128, which is category 1, and only P2 has the quantum count of category 5. Lattice sets are customarily chosen with a margin, as FIPS 203's default shows, and so the hash and lattice parts of a design are mostly at different categories. The hybrid KEM X-Wing, by [Barbosa et al.](https://eprint.iacr.org/2024/039), likewise takes ML-KEM-768 for a target of 128 bits.

Each page names the sets that it uses, and the table gives the bytes for repricing it, from FIPS 203, 204 and 205. Going from ML-KEM-1024 to ML-KEM-512, for example, saves 800 bytes per ciphertext.

| Set | NIST category | Public key | Ciphertext or signature |
|-|-:|-:|-:|
| ML-KEM-512 | 1 | 800 | 768 |
| ML-KEM-768 | 3 | 1,184 | 1,088 |
| ML-KEM-1024 | 5 | 1,568 | 1,568 |
| ML-DSA-44 | 2 | 1,312 | 2,420 |
| ML-DSA-65 | 3 | 1,952 | 3,309 |
| ML-DSA-87 | 5 | 2,592 | 4,627 |
| SLH-DSA-128s; 128f | 1 | 32 | 7,856; 17,088 |
| SLH-DSA-192s; 192f | 3 | 48 | 16,224; 35,664 |
| SLH-DSA-256s; 256f | 5 | 64 | 29,792; 49,856 |

SLH-DSA, the hash-based standard, has a small (s) and a fast (f) signature in each category.

### Decryption failures

A lattice KEM very occasionally fails to decrypt. FIPS 203 puts the rate at $2^{-138.8}$ for ML-KEM-512, $2^{-164.8}$ for ML-KEM-768 and $2^{-174.8}$ for ML-KEM-1024. These are averages over honest keys and randomness, and they are heuristic estimates, as [Barbosa et al.](https://eprint.iacr.org/2025/1562) explain. For our own KEMs we compute bounds on these averages. [The bound for D87](notes/delivery/lwe-diversified-addresses.md) leaves out bad keys, at most a fraction $2^{-128.2}$ of all keys.

Our results either assume correct decryption, or carry the rate as a term, multiplied by a count of keys and queries. At large counts this can be the largest term of a bound. We evaluate it at the rates above where the proof allows an average. A proof in which the attacker chooses the messages may need the rate at the worst message, which Appendix D of [the standard-parts design](notes/systems/standard-parts-design.md) discusses.

## Costs

### Working values

Unless a page says otherwise, we price the **reference payment**, which has two inputs, a payee and change, and no memo. Its **on-chain bytes** are what stays in the block: the **body of the payment** (everything but its proof), any stub of that proof, and its share of the block proof. What the wallet uploads is usually far larger, because it includes the wallet proof. A kB is 1,000 bytes.

The following values are on Tachyon's scale.

| Quantity | Working value |
|-|-|
| Time between blocks | 75 s, Zcash's spacing before [ZIP 218](https://zips.z.cash/zip-0218), which sets 25 s. So 75 payments per block is one per second |
| An epoch | 4,096 blocks, or 3.6 days |
| Published values under one proof | at most $2^{13}-1$, or 8,191, which is half of Tachyon's limit |
| The largest bundle | 4,095 actions |
| A full block | 910 payments, or about twelve per second |
| Loads, when we ask how a design scales | 100 and 50,000 transactions per second |
| A block header | 1.5 kB, or 1.7 MB per day |
| The largest amount, $\mathsf{MAX}$ | $2.1\cdot10^{15}$ base units, which is below $2^{51}$ |

The largest bundle and the full block both come from the 8,191. An action publishes two values, and a bundle publishes one more for its fee note. So one proof has room for a single bundle of 4,095 actions, or for 910 payments of four actions and nine values each.

### Tachyon's sizes

Tachyon's keys and commitments take 32 bytes, and its signatures 64. Tachyon and Ragu are under development, and the other sizes are those of 1 December 2026. [A script](code/shared/tachyon-sizes/) quotes the proof sizes from Ragu's repository and counts the payments field by field.

A wallet sends a compressed proof of 6.2 kB, and a payment takes about 7 kB with it, whether or not it is to be merged. An aggregator verifies such proofs inside its own, which compresses to a final proof of 17.7 kB for up to about 1,800 payments. Merged work that passes from one aggregator to another travels uncompressed, at 145 MB.

A merged payment keeps its body on chain, plus 32 bytes and its share of the final proof, which is 20 bytes in a block of 910. We count all of these, with nothing pruned. The first two rows below are both the reference payment. In the first its change has a note of its own, and in the second the change travels in the fee note.

| Tachyon payment, without a memo | Body | On chain, at 910 per block | At 75 per block |
|-|-:|-:|-:|
| Two inputs, three new notes | 0.9 kB | 0.97 kB | 1.18 kB |
| Two inputs, two new notes | 0.7 kB | 0.77 kB | 0.99 kB |
| One input, two new notes | 0.5 kB | 0.58 kB | 0.80 kB |

In the first row, about 0.6 kB is curve data, of which keys and signatures are 0.4 kB. Another 0.3 kB is nullifiers and note commitments, since each action publishes 64 bytes to prevent double spends. A short memo, at a length that we assume, brings that body to about 1.0 kB. A first contact adds a KEM ciphertext of 0.8–1.6 kB, depending on the set.

### Our sizes

Here is the reference payment in the three leading designs, beside Tachyon. [The comparison of five designs](notes/systems/design-premises-and-costs.md) has more.

| Design | Wallet's upload | Block proof | On chain, in a busy block |
|-|-:|-:|-:|
| Tachyon | 7 kB | 17.7 kB | 0.77 or 0.97 kB |
| Recursive, 128 kB variant | 128 kB | 107 kB | 0.57 kB |
| Recursive, 81 kB variant | 81 kB | 60 kB | 0.47 kB |
| Lattice-node | 286 kB | 84 kB | 0.50 kB |
| Logged | 156–249 kB, by the chain's age | 22–90 kB, by stage and load | about 1 kB |

A busy block has 910 payments, or 500 in the recursive design, whose relay rules stop there. The recursive design's payment makes three new notes, as Tachyon's 0.97 kB does, and the others make two, as its 0.77 kB does. In a block of 75, fewer payments share our longer block proofs, and each of these designs costs more than Tachyon's 0.99 kB. Only the 81 kB variant, at 1.15 kB, is level with its 1.18 kB for three new notes. A scanning wallet's memo, with its ML-KEM-1024 ciphertext, brings our figures in the last column to 2.4–2.7 kB.

The two recursive variants differ in the coding result that sizes their proofs: the cube-root bound for 128 kB, and our own polynomial-multiplier test for 81 kB.

### Timings

Times are for tuned code on one core of an x86 server with the AVX-512 and GFNI instructions, unless a page names another build. The server is mostly an Intel Xeon 8375C or 8488C. The saved output behind a time names its processor. Repeated runs differ by a tenth or more, and such processors by tens of percent, so a small difference between two pages means little. With AVX2 alone, [the recursive design's prover](notes/systems/build-timings.md) takes about two to three times as long.

For example, proving the reference payment takes about 1.5 s and 0.67 s in [the two recursive variants](notes/systems/build-timings.md), on the 8488C. In [the lattice-node design](notes/systems/lattice-folding-build.md) it takes about 0.2 s on the 8375C, and [0.13 s](code/systems/lattice-node-design/times/epyc/tables.out) on an AMD EPYC 9R14. These payments spend newly received notes, which have no past epochs to account for.

**Core-seconds** sum the time of all cores. Jobs that run at once compete for memory, and take more core time each.

Devices are emulated, mostly as a Cortex-M4 microcontroller. We count their cycles, and turn these into seconds at an assumed clock, usually 64 MHz, with a margin of 12% and flash without wait states.

### Kinds of figure

The verb tells what kind of figure it is. What something *takes* is a measurement or a count of bytes. What *we compute* follows from stated formulas and inputs. What *we estimate* is rougher, being scaled from other figures or built on assumed inputs.

A page links the program behind its figures, and [the code](code/README.md) keeps each program's output beside it. Where a prototype differs from the stated design in its rules or constants, the page says so.
