# The goals

Suppose that we replace the curve signature on a shielded payment with ML-DSA. Only the owner can spend, as before, but now all their payments show the same public key. So we hide the key and the signature inside the payment's proof. That restores privacy, but the proof can no longer be finished before the owner signs. Each change did the obvious job and lost a less obvious one. To notice such losses, we need a list of what the original does.

This page is that list. Goals R1 to R38 are our reading of [Tachyon](01-tachyon.md), Zcash's proposed next protocol, rather than a specification from its authors. Most are stated in its documentation or in that of Ragu, its proof system, some only in [its overview](https://tachyon.z.cash/overview/); we mark those we inferred. Goals R39 to R47 and Z1 to Z33 are [our own additions](#what-we-add), for wallets that may lose their files. The numbers are only labels, so the goals come in order of subject.

In [the four designs compared at the end](#what-four-designs-keep), validators can still forget old payments and proofs can still be merged, but the signatures, and the proof that finally goes on chain, grow much longer. Several of the other losses come from the goals that we added.

## What Tachyon promises

### Funds

A *note* is a hidden coin, and all the notes together make up the *shielded pool*. A transaction consists of *actions*. Each is a *spend*, which uses up a note, or an *output*, which creates one.

<a id="r1"></a>**No value is created** (R1). What a transaction takes out of the pool equals its declared balance plus its fee, and every amount is in range. We call this *supply integrity*. Amounts are hidden, so nobody would see it fail. With curves, [commitments to the amounts add up](02-commitments.md), even across actions that were proved separately, and one signature shows that the sum is right.

<a id="r3"></a>**A spend needs ownership and approval** (R3). Knowing a note must not be enough to spend it. A spend needs both a proof that the note is owned and an authorization of the transaction. We call this *spend authority*. With curves, the authorization is a short signature, checked outside the proof, under [a key that is shifted to look new each time](03-keys.md).

<a id="r11"></a>**No faerie gold** (R11). A payee is not fooled into accepting two notes of which only one can be spent. The name comes from the Zcash protocol specification. In Tachyon the payee's wallet makes this check.

<a id="r21"></a>**Notes stay bound to their owners** (R21). A note may sit unspent for years, so it must stay bound to its owner even against a quantum attacker. Tachyon binds it with hashes. The owner should also remain able to spend it, which Zcash calls *quantum recoverability*.

<a id="r10"></a>**No trusted setup, and 128 bits** (R10, partly inferred). Tachyon needs no trusted setup, since its curve generators come from a hash. We infer a target of 128 bits of security. [Our parameter profiles P1 and P2](conventions.md#security-bounds) are two readings of that target for quantum attackers.

### Forgetting old payments

A spend publishes a *nullifier*, a value that marks its note as spent. Ordinarily, validators must keep every nullifier forever. Following [Bowe and Miers](https://eprint.iacr.org/2025/2031), Tachyon divides the chain into *epochs*, fixed runs of blocks, and gives a note a different nullifier in each. Curves help by committing to a large set in one short value, with one opening to show that a nullifier is in the set or out of it ([Chapter 5](05-sets.md)).

<a id="r2"></a>**No double spend** (R2). A note has exactly one nullifier in each epoch. Validators check the recent epochs, and a proof shows that the note's nullifiers are absent from the closed ones.

<a id="r30"></a>**Validators stay cheap, and prune** (R30). Wallets do the heavy work. Validators run cheap checks and may *prune*, or drop, old nullifiers, since state that grows forever limits who can validate.

<a id="r31"></a>**A window of two epochs** (R31). Validators keep two epochs. A proof refers to an *anchor*, a digest of the chain's history up to some point. That point must be the end of a block on the canonical chain, within the window.

<a id="r24"></a>**Anyone can build the evidence, while the epoch runs** (R24, partly inferred). The *evidence* for an epoch is the public data from which proofs of absence are made. It depends on no particular note, anyone can rebuild it, and it is sound whoever builds it. It is built while the epoch runs, and we infer that spends should not have to wait long when the epoch ends.

<a id="r23"></a>**Sync can be outsourced** (R23). To stay spendable, an old note needs its proof of absence extended over each epoch that closes. This work is called *sync*. A wallet can do it at home, hand it to a *sync service*, or split it among several, and can do it a step at a time. Otherwise every wallet would have to read and prove all of history.

<a id="r15"></a>**Sync is blind and keyless** (R15). A sync service works on a list of nullifiers. It holds no key, sees no note and cannot tell decoys from real requests. It may recognize a spend inside the range of epochs that it was given.

<a id="r25"></a>**Quick spends, and crossing a boundary** (R25). A note that is spent in the epoch of its creation needs no service. A pending transaction survives the end of one epoch.

### Signing and proving

We split a wallet into two parts. A small *device*, such as a hardware wallet, holds the seed and signs what the user approves. The *host*, the untrusted computer that drives it, makes the proof ([Chapter 4](04-signing.md)).

<a id="r5"></a>**A small device that never proves** (R5). A device has little memory and a slow link, so it makes no proof. It must not trust its host, so it recomputes what it signs. With curves, it sends back a 64-byte signature for each spend.

<a id="r4"></a>**Proving can be hired out** (R4). Another machine, possibly an untrusted one, can make the proof without gaining any power to spend. With curves, the prover gets a public key and the key for deriving nullifiers, and neither can sign.

<a id="r6"></a>**Signing and proving in either order** (R6). A payment can be proved ahead of time and leave as soon as the user approves, or be signed first and proved later. Outputs need no signature from the device. With curves this comes naturally, because the signature sits beside the proof and neither reads the other.

<a id="r7"></a>**Proving again without signing again** (R7). The signed data fixes each note, but not its nullifiers. So a delayed payment can be proved again in another epoch, with no second trip to the device. We call each proved instance of an approved payment a *version*.

<a id="r8"></a>**Raising the fee after signing** (R8). The fee can change after signing, up to a signed maximum, and the rest returns to a signed owner. So a stuck payment can be rescued without the device.

<a id="r12"></a>**Threshold custody** (R12, inferred). Several holders can share control of an account, so that any $t$ of them can spend. With curves, signatures are linear, and the holders' shares combine into one ordinary signature. Notes [000001](../000001-threshold-ml-dsa/README.md), [000006](../000006-faest/README.md) and [000008](../000008-threshold-mpc-in-the-head/README.md) build and price post-quantum counterparts.

<a id="r29"></a>**Phones can prove** (R29, inferred). A wallet can make its proofs on a phone, leaving the work on old notes to a sync service.

### Merging proofs

One proof for many payments is Tachyon's main saving. Replacing several proofs by one is called *merging*, or *aggregation*. Curves let proofs [merge to any depth without growing](07-recursion.md), and then shrink to [a short final proof](06-short-proofs.md) for the chain.

<a id="r26"></a>**Anyone can aggregate** (R26). Anyone can merge proofs, take a merge apart, attach a proof to another transaction, or *lift* a proof, which moves it to a newer anchor. None of this needs help from the wallets, so the saving has no gatekeeper. As of December 2026, a merged proof can be merged again, lifted or taken apart only in its uncompressed form. To take a part out, one also needs the proof of that part.

<a id="r27"></a>**Stripping is free** (R27). Once a merged proof covers a transaction, the transaction's own proof can simply be removed. That takes no secret or other input, and writes nothing in the proof's place. With curves, the signatures and the balance are checked without the proof, so they survive its removal.

<a id="r9"></a>**A stable transaction id** (R9). Wallets and payees track a payment by its id, so the id survives stripping, merging, proving again and changes of fee. A second id names each version. The *memo*, the encrypted message to the payee, cannot be altered.

<a id="r34"></a>**Capacity, and the shape of a step** (R34). One proof covers thousands of actions. One step of recursion joins two proofs, and can open committed polynomials.

<a id="r36"></a>**Block rules** (R36). Exactly one proof covers each shielded transaction of a block. There are also rules, some still in draft, for identifiers, fees, the shielded pool's public balance and the *transparent pool*, Zcash's public coins. So a block has only one reading, and value adds up where it passes between the pools.

<a id="r33"></a>**No block-wide accumulator** (R33). Validators do not rebuild an accumulator, such as a Merkle tree, over the whole block. Each merged proof brings a digest of the values that it covers, and the anchor absorbs that digest. Validators recompute that digest from the transactions, proof by proof.

<a id="r35"></a>**Little data on chain** (R35). Proofs and actions are small: [6.2 kB for a wallet's proof, 17.7 kB for the final proof of a merged block](conventions.md#tachyons-sizes), and about 0.2 kB for an action. A payer sends a KEM ciphertext only on first contact with a payee.

<a id="r32"></a>**Scale** (R32). The design is sized for up to tens of thousands of transactions per second, and the amortized cost of proving absence is less than linear in the size of an epoch. Where we compute costs at a high and a low load, we take 50,000 and 100 transactions per second.

### Privacy

Privacy is the purpose of a shielded pool. Curves contribute commitments that hide the amounts, keys that cannot be linked, and [masks for proofs](08-zero-knowledge.md).

<a id="r13"></a>**The four privacy notions** (R13). First, ledgers are indistinguishable: a reader of the chain cannot tell which of two histories of payments produced it. Second and third, notes stay private whether they are delivered on chain or off it. In the third, even the payer, who knows the note, must not recognize its spend. Fourth, spends cannot be linked, even by someone who knows the key to which the note was paid. We formalize the four in [one game](notes/zero-knowledge/privacy-game.md), a variant of the one that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) give for Zerocash.

<a id="r14"></a>**Spends and outputs look alike** (R14). The split into inputs and outputs would fingerprint a payment, so an observer cannot tell a spend from an output. Each publishes two values that look alike, its *tachygrams*. These leaks are accepted: the number of actions, which two tachygrams belong to one action, the fee, the anchor, the memo's length, and what can be learned from two versions of one transaction.

<a id="r16"></a>**Unrevealed nullifiers look random** (R16). Nullifiers are keyed hashes, so one that is shown in one epoch does not predict another. A payer still needs no contact with the payee for each note.

<a id="r17"></a>**A note's age stays hidden** (R17). A spend does not show how old its notes are or where they entered the chain, since that would narrow down the payer. With curves, the proof of any length of history has one size.

<a id="r18"></a>**Released proofs are unlinkable** (R18, partly inferred). A proof is *released* when it is handed to strangers. It then links neither to the proofs that it was made from nor to later releases, so a sync service or an aggregator cannot recognize its own work on chain. With curves, whoever holds an uncompressed proof can *rerandomize* it by adding random masks. Tachyon's documentation has provers do so before release, and takes it as an assumption that this hides a wallet proof's inputs. We infer the rest.

<a id="r19"></a>**Privacy holds retroactively** (R19). The chain is recorded for good, so privacy must hold against later readers, who may have a quantum computer. Curves help even here: their commitments to amounts hide perfectly, and a key with a fresh secret shift looks uniform.

### Delivery

A payee has to learn of each new note. The payment protocol that Tachyon's documentation sketches uses no curves for this. A payer sends one ML-KEM ciphertext, and both wallets remember the shared key. Later payments carry a *tag*, a hash under that key, which the payee looks up ([Chapter 9](09-delivery.md)).

<a id="r20"></a>**Fresh addresses and tags** (R20). The payee makes a fresh address for each payer, so that payers who compare addresses cannot find a common payee. Each note gets a fresh tag. Zcash's Sapling and Orchard protocols reach unlinkable addresses by another route, using Diffie–Hellman to put many addresses under one key.

<a id="r28"></a>**Finding payments without a scan** (R28). To *scan* is to try to decrypt every payment on the chain, at a cost that grows with everyone's traffic. In routine use a wallet does not scan. It can also recover from its seed, more slowly. An address has a short name, which we call its *handle*.

<a id="r38"></a>**No raw secret out of band** (R38, for this payment protocol). Neither a raw shared secret nor the only copy of a memo travels off chain. A lost or overheard message must not cost funds or privacy.

<a id="r22"></a>**The core is blind to payments** (R22, partly inferred). The shielded core is separate from the *payment protocol*, by which wallets deliver notes to each other. The chain carries that protocol's data unread, so it can change without touching consensus or a device's firmware.

<a id="r37"></a>**Viewing and disclosure** (R37, partly inferred). Users can show one payment, or a whole account, to someone else. Both belong to the payment protocol. We call a key that can read or detect an account's payments, but cannot spend, a *viewing key*.

## What we add

We add three aims of our own. The first is to rest on well-studied problems, such as Module-LWE, so that a construction inherits years of published analysis.

The second is that a signing device holds only its seed. Hash-based signatures are shorter if the signer keeps count of the one-time keys that it has used. But a device that is restored from its seed, or duplicated as a backup, does not know the count, and a one-time key that signs twice allows forgery. So we ask for signers with no counter, and size our hash-based ones for $2^{64}$ signatures per key.

The third has the most consequences: a wallet's files should be only a cache. A seed is backed up once. Files change with every payment, and they get lost, restored from old backups and copied to second machines ([Chapter 10](10-wallets.md)).

### Wallets that can lose their files

Nine goals spell out this third aim. Under each are finer properties, numbered with a Z, which start from features that Zcash wallets offer their users. Each property must survive a restore from the seed, a cloned wallet, a rolled-back disk, a dropped transaction, a reorganization of the chain, the reuse of an address, and the disclosure of a lesser key, such as a viewing key.

<a id="r39"></a>**Files are only a cache** (R39, ours). Wallet, host and device keep no memory that matters. What they do depends only on their keys, the chain, the user's request, fresh randomness and a short-lived record of pending payments. They therefore behave the same after their files are lost, rolled back or copied. We call such a wallet *stateless*.

- <a id="z1"></a>All keys come from the seed, and never evolve (Z1).
- <a id="z18"></a>Receiving depends only on keys and the ledger (Z18).
- <a id="z26"></a>Building a transaction needs no memory, and clones need no coordination (Z26).

<a id="r40"></a>**Static keys, with viewing below spending** (R40, ours). A key derived from the spending key can see incoming payments and issue addresses. Since it never changes, it can be handed to a shop once and kept on an exposed machine, while the spending key stays offline.

- <a id="z2"></a>Keys form a one-way chain of static keys, from spending down to viewing (Z2).
- <a id="z5"></a>A host that can only watch can still issue addresses, and the device can verify any of them (Z5).
- <a id="z6"></a>The *incoming* viewing key sees only payments received (Z6).
- <a id="z7"></a>The *full* viewing key also sees every spend (Z7).
- <a id="z15"></a>A note that decrypts is spendable (Z15).

<a id="r41"></a>**Reusable, unlimited, unlinkable addresses** (R41, ours). People publish addresses and reuse them. The payer is often a stranger or has lost its records, and the payee may be offline, so sending needs no state.

- <a id="z4"></a>An account has unlimited unlinkable addresses, and one scan finds the payments to all of them (Z4).
- <a id="z19"></a>A payer with no state can send to a short, static address (Z19).
- <a id="z20"></a>Reusing an address is harmless (Z20).
- <a id="z21"></a>The payer is anonymous to the payee (Z21).

<a id="r42"></a>**Consensus makes notes unique, and nobody else can burn or block them** (R42, ours). A wallet without files cannot be asked to watch for repeated notes. Validators see every mined note, in one order, so a rule of theirs protects all wallets alike.

- <a id="z11"></a>A note has one nullifier at a time, and that is the only source of conflict between transactions (Z11).
- <a id="z12"></a>Consensus prevents [faerie gold](#r11) (Z12).
- <a id="z13"></a>Values that must be unique come from consensus data (Z13).
- <a id="z14"></a>Nobody but the owner can destroy a note or block its spending (Z14).

<a id="r43"></a>**Accepting a payment, or reacting to it, tells an attacker nothing** (R43, ours). Anyone can send a crafted payment and watch what happens. A reply, a fetch or a delay that depends on decryption would tie an address to a network identity. [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) found leaks of this kind in Zcash and Monero, which have since been patched.

- <a id="z16"></a>The payee recomputes the note, and crediting it reveals nothing (Z16).
- <a id="z25"></a>A wallet shows no visible reaction to what it decrypts (Z25).

<a id="r44"></a>**Reads stay safe after a restore or a clone** (R44, ours). A restored or cloned wallet does not know what it has asked servers before, so it cannot avoid asking again. The repeated requests must not identify it.

- <a id="z24"></a>What a wallet reads is independent of its secrets (Z24).

<a id="r45"></a>**Transactions have one shape** (R45, ours). Each visible option sorts users into smaller groups, and a rare option singles them out.

- <a id="z10"></a>The form of custody, such as one signer or several, is invisible (Z10).
- <a id="z17"></a>A note's membership witness, such as its Merkle path, is only a cache, and old anchors stay usable (Z17).
- <a id="z27"></a>Actions are uniform, with one anonymity set (Z27).
- <a id="z31"></a>A wallet's default choices depend only on public data (Z31).

<a id="r46"></a>**Outgoing payments can be recovered, and one output can be disclosed** (R46, ours). A restored payer must know what it has paid. A dispute or an audit concerns single payments, and should not need a key that opens the whole account.

- <a id="z22"></a>Recovery of outgoing payments is optional, and the choice is invisible (Z22).
- <a id="z23"></a>A payment can be disclosed from the seed and the chain alone (Z23).

<a id="r47"></a>**Joint payments and signing again need memory for one session only** (R47, ours). Co-signers lose state too, and with several parties a crash or a replayed message is more likely. It should cost only a restart.

- <a id="z9"></a>Spend authority survives many versions of a transaction, and replays (Z9).
- <a id="z28"></a>One approval has one effect, and the transaction id is stable (Z28).
- <a id="z29"></a>A transaction can be balanced with no remembered randomness (Z29).
- <a id="z30"></a>Expiry gives certainty that a transaction can no longer be mined (Z30).

Four more of our properties fall under none of the nine.

- <a id="z3"></a>An address fixes one spending key, and one key for deriving nullifiers (Z3).
- <a id="z8"></a>Proving and signing are separate, and run [in either order](#r6) (Z8).
- <a id="z32"></a>Value leaves the shielded pool only by public routes, and issuance is public (Z32).
- <a id="z33"></a>There is one test of validity, and it ignores what ciphertexts contain (Z33).

### What statelessness costs

These goals pull against two of Tachyon's savings, [one ciphertext per payer](#r35) and [finding payments without a scan](#r28). Both come from remembering a shared key. Without one, a payer might make the tag from the address alone. But anyone else who holds the address can make such tags too, so if the payee can look its payments up, that stranger can also find them. [Our lower bounds for stateless wallets](notes/wallets/memoryless-wallet-barriers.md) make this precise. The simplest answer is to put a ciphertext in every payment, and to scan. A wallet can instead [recover its shared keys from the chain](10-wallets.md). In a prototype, this keeps most of both savings, at some cost in privacy. It needs a change to the ledger, and a helper that proves that a server's list of the payments' tags is complete. With no such helper, the wallet reads 290 MB more per day.

Retries suffer as well. A wallet that has lost track of a pending payment may try again with other notes, and so *pay twice*, settling one debt with two valid payments. Take a lone signer who remembers nothing, and can ask nobody who recalls the lost payment. On one of our ledgers, we prove that it has [only two ways to avoid paying twice](notes/wallets/paying-once.md). It can make a transaction that links to the lost payment, or wait until that payment can no longer be mined.

So when we judge a design against these goals, we make some allowances. The number of actions, the fee, the anchor and the timing may show. A retry may repeat a nullifier, clones or retries on other notes may pay twice, and a wallet may scan. Part V of [the barriers to stateless sync](notes/sets/memoryless-sync-barriers.md) has the full list. We also study [*stateful* wallets](notes/wallets/file-keeping-wallet.md), which rely on their files. Of these we ask less: lost files may cost a resync or a stated leak, but never funds.

## What four designs keep

Here are four of [our twelve designs](11-designs.md), read against Tachyon's goals. All four check sums and approvals inside their proofs.

- The [recursive design](notes/systems/recursive-design.md) merges with hash-based proofs that verify other proofs. We take the variant whose mergeable proofs have 81 kB.
- The [logged design](notes/systems/logged-design.md) leaves digests of its hash-based proofs on chain, and validators derive the challenges from them. It begins without merging, and adds that in a second stage.
- The [lattice-node design](notes/systems/lattice-node-design.md) follows Tachyon's architecture, and merges by Module-SIS folding.
- The [prime design](notes/systems/prime-design.md) keeps Tachyon's layout, on the proofs of the recursive design's 128 kB variant.

We report what each design's rules offer, with a stateless wallet on its default settings and under [the design's assumptions](notes/systems/design-premises-and-costs.md). The largest is *extraction*, that a witness can be recovered from every accepted proof. The logged design proves it, for classical attackers and ideal oracles, and the other three assume it. None of the four has a complete proof of privacy, or a proved security level against quantum attackers.

On eleven goals the designs agree.

- **Kept.** Their rules [create no value](#r1), and refuse [double spends](#r2) and [faerie gold](#r11). Hashes [bind notes to their owners](#r21) and [make nullifiers look random](#r16). Note and chain ages have limits, though: the recursive design's wallet stops when the ages of a payment's notes add up to 160 years, and the logged design's circuits stop at the chain's fortieth year. [Transaction ids are stable](#r9), and a payment sends [no raw secret out of band](#r38).
- **Kept in part.** A [hired prover](#r4) cannot spend, but it can recognize the account. Validators [leave memos unread](#r22), but the device checks them.
- **Given up.** Validators [update an accumulator](#r33) at every block. And wallets [scan](#r28), with a ciphertext in every payment. At ten payments per second they read [about 2 GB per day](notes/systems/daily-reads.md), against an estimated 10–18 MB for [a stateful wallet](notes/wallets/file-keeping-wallet.md).

The table has the rest, and Chapter 11 describes [the designs' main faults](11-designs.md#where-they-go-wrong). A design's *relay rule* says which payments and merges the network passes on. The figures come from the designs' pages and from [the comparison of their costs](notes/systems/design-premises-and-costs.md). Times are for one server core.

| Goal | Recursive | Logged | Lattice-node | Prime |
|-|-|-|-|-|
| **Funds** | | | | |
| [Spend authority](#r3) | Yes, if all builds of the firmware sign alike | Yes, if each firmware id names one program | Yes | As recursive |
| [No setup, and 128 bits](#r10) | No setup, and no figure in bits | No setup. Supply integrity has 120 bits, or 111 in the second stage. Spend authority has 114 or 111 for victims fixed in advance, and 94 for an unshared account chosen adaptively among $2^{30}$ | As recursive, except in a variant that caps the depth of recursion (below the table) | As recursive |
| **Forgetting old payments** | | | | |
| [Cheap validators that prune](#r30) | They prune, but also sort each epoch's values | They prune, sort, and derive each payment's challenges | They prune, but also sort and commit to each block's values | As recursive |
| [A window of two epochs](#r31) | Yes | Epochs last 28 days, against 3.6 in the others | Two epochs and 128 blocks | Yes |
| [Evidence that anyone builds](#r24) | Validators build it, after the epoch closes | As recursive | Anyone can, but nobody is paid to | As recursive |
| [Outsourced](#r23), [blind](#r15) sync | The wallet uses no service | There is no service | An optional service holds no key, but learns the notes' number and ages, and can link sessions | As recursive |
| [Quick spends](#r25) | Yes | Yes | Yes, unless evidence is late | A new note waits about two hours |
| **Signing and proving** | | | | |
| [A device that never proves](#r5) (Tachyon: a 64-byte signature) | Yes, with a 29 kB signature | No, it makes a 30 kB proof | Yes, with a 4.6 kB signature | As recursive |
| [Either order](#r6) | About 0.33 s of proving must follow the signature | Yes | About 0.16 s must follow | About 0.8 s must follow |
| [Proving again](#r7) | For under an hour | For one or two days | For a few hours | The ledger allows it, but the wallet does not |
| [Raising the fee](#r8) | Yes | Yes | Yes | The ledger allows it, but the wallet does not |
| [Threshold custody](#r12) | One signature per signer. Founding a shared account rests on duties of its members that nothing enforces | One proof per signer. A threshold above two shows, and founding a shared account needs storage that the host cannot write | One signature per signer. A co-signer can kill a pending payment | One signature per signer. Founding a shared account rests on the members' comparing their screens |
| [Phones can prove](#r29) | Not tried. [An Arm server core](notes/systems/arm-wallet-runs.md) takes 1.6 s, or 3.3 s for ten-year-old notes, in 0.2 GB | Not tried | Not tried | Not tried. At ten payments per second, old notes need about 1 GB of memory |
| **Merging proofs** | | | | |
| [Anyone can aggregate](#r26) | Yes | In the second stage, up to 16 levels deep, with no lifting | Yes, but a lift reaches only 128 blocks, and relays pass on only single payments | Yes, by whole transactions, but there is no relay rule for merges |
| [Stripping is free](#r27) | Yes | 0.6 kB of digests per payment stay on chain | Yes | Yes |
| [Capacity](#r34), in payments per merge | 500, by its relay rule | About 1,740 | 1,638 | 910 |
| [Block rules](#r36) | Yes, in formats of our own | The fee rate is left open | The transparent pool's rules are assumed | No fee rule is fixed |
| [The final proof](#r35) (Tachyon: 17.7 kB) | 60 kB | For 1 to 910 payments, 25–90 kB in the first stage and 22–38 kB in the second | 84 kB | 107 kB |
| [Scale](#r32), in payments per second (Tachyon is sized for tens of thousands) | About 7, by its relay rule | About 10 in the first stage, though its 4 MB blocks would hold 20 | Its relay rule stops near 300. Blocks of 2 MB would hold about 10 | About 11 with memos, in 2 MB blocks |
| **Privacy** | | | | |
| [The four notions](#r13) | Does not pass our game | As recursive | Open | As recursive |
| [Spends and outputs look alike](#r14) | The number of payees affects the size | No | The change is recognizable | No |
| [Hidden age](#r17) | In the proof, but not in the time to make it | Yes, by padding every proof | In the proof. We sketch a wait to hide the time | As recursive |
| [Unlinkable proofs](#r18) | By proving the proof again, given [a check of the circuits and assumptions on the provers](notes/zero-knowledge/proof-cycle-node-hiding.md). The block prover must do so too, which consensus does not enforce | No | By masking, with a proof of hiding under [stated hypotheses](notes/systems/lattice-node-design.md#privacy) | As recursive, and hiding rests on conditions that we assume of the circuits |
| [Retroactive privacy](#r19) | A sketch, and [a proof](notes/zero-knowledge/privacy-game-proofs.md) for simplified wallets and ideal parts, in our game with added limits on the attacker and a clock shifted by the 511 blocks left for an epoch to settle | As recursive, if AES is pseudorandom for the later reader | Open | Open |
| **Delivery** | | | | |
| [Fresh addresses](#r20) | No, an account's addresses share eight ML-KEM keys | As recursive | As recursive, or unlinkable with [our diversified KEM](notes/delivery/lwe-diversified-addresses.md) | As recursive |
| [Viewing and disclosure](#r37) | Yes, but a viewing key's holder can fake incoming payments | One key views the account, and others detect payments | Yes | Open |

The lattice-node design has figures in bits only in its *ranked profile*, which caps the depth of recursion. There spend authority has 107 classical bits. Supply integrity has 78 or 68, if the attacker has $2^{30}$ or $2^{40}$ *roots* on the chain, the hashes of facts that accepted proofs vouch for. These figures assume extraction and [the design's other conditions](notes/systems/lattice-node-design.md#funds), and hold only for a variant of ML-DSA-87 that makes its challenge with Poseidon.

Few of the losses in the table are known to be forced. For example, [Chapter 6](06-short-proofs.md) brings a hash-based final proof below Tachyon's 17.7 kB, at a price in time and assumptions. But two patterns in the table match [barriers in ideal models](11-designs.md#what-will-not-fit-together), which we prove in part. With hashes alone, it seems that the device must prove, or restock its host with keys, or else the proof must wait for the signature. [A shifted lattice key](03-keys.md) avoids all three. And when validators derive a proof's challenges, as in the logged design, the proof seems bound to stay recognizable to whoever held it.

None of the four designs is shown to meet all nine of our own goals. In particular, a wallet that has lost its files can pay twice. Two designs are read in detail against the whole list, the recursive one in Appendix E of [its specification](notes/systems/recursive-design-specification.md), and [the cell design](notes/systems/cell-design.md), which builds transactions from identical cells, in its Appendix D.
