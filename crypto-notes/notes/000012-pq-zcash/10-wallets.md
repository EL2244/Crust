# 10. Wallets that lose their files

A wallet's seed is backed up once. Its files change with every payment, and sooner or later they are lost, restored from an old backup or copied to a second computer.

Zcash today handles this gracefully. Every payment brings its own key exchange, in a 32-byte curve point. So a wallet with nothing but its seed can *scan*: it tries to decrypt every payment on the chain, and finds its money again. We call a wallet *stateless* if, like this one, it treats its files as only a cache.

An ML-KEM ciphertext takes 768 to 1,568 bytes in place of those 32. It is tempting to send each payee just one and remember the key, but then the files matter. How much of that saving can a stateless wallet keep?

It can keep most of it, at some cost in privacy, because the chain can do the remembering. But the chain knows nothing of a payment that has been sent and not yet mined. A wallet that forgets one of those can pay the same debt twice.

## What state saves

Suppose that Alice pays Bob every week. The first payment carries a ciphertext, which gives the two of them a shared key $K$. Each later payment carries only a short *tag*, derived from $K$. Bob has no need to scan for it. His wallet works out the next tag and asks a server for that payment, by private information retrieval, so that the server does not learn which one was fetched.

[Tachyon](01-tachyon.md), Zcash's proposed next protocol, delivers payments along these lines, and its wallets keep state. Doing without state is [a goal of our own](goals.md#r39).

Here are three of our wallets on one of our hash-based ledgers, [the recursive design](notes/systems/recursive-design.md), whose proofs anyone can merge. Sizes are with ML-KEM-1024 and leave out the proofs. The last column is a wallet's traffic when the chain carries ten payments per second, which we [compute](code/wallets/file-keeping-wallet/three_wallets.py) from a model of its day.

| Wallet | Relies on its files | First payment | Later payment | Reads per day |
|-|-|-|-|-|
| Scanning | No | 2,272 bytes | 2,272 bytes | about 2 GB |
| [Stateful](notes/wallets/file-keeping-wallet.md) | Yes | 2,076 bytes | 444 bytes | about 10 MB |
| [Light](notes/wallets/seed-chain-payment-recovery.md) | No | 2,144 bytes | 480 bytes | about 15 MB |

Scanning is the simplest, and [carries over to ML-KEM](notes/wallets/scan-stateless-wallet.md) with the KEM unchanged. But state makes a later payment five times shorter, and a day's reading 200 times smaller.

The *light wallet* is stateless and yet comes close to the stateful one. (The two differ in format and in how we model their reads, so the small gaps between them mean little.) It has to solve two problems without a memory: making each tag new, and knowing that Bob has the key.

## A new tag without a counter

The obvious tag for Alice's $i$-th payment is a hash $H(K,i)$. Now restore her wallet from last week's backup. It believes that the next payment is number 7, though number 7 has already been made. The same tag appears twice on the chain, and everyone can see that the two payments are between the same people.

The wallet could recount its payments from the chain each time. But two copies that read the same chain get the same count, and if both pay at once they collide again. Picking a tag at random helps little, since Bob can look up only a short list of candidates.

So we stop asking Bob to predict the tag. Every payment on our ledger already publishes a hash of the coins that it spends and creates, and consensus never accepts the same hash twice. Alice's wallet takes 24 bits of that hash as a nonce, and then attaches what is in effect the tag $H(K,\text{nonce})$. There is nothing to remember, and two copies now collide about once in 16 million tries.

Bob now has to test every payment's tag under the key of each person who pays him. That is a scan again, but a very thin one. A test is one hash, and it needs only the nonce and a few bits of the tag. A server sends Bob a list of these excerpts, about ten bytes for each payment in place of 2,272, and he privately fetches the few that match. [Auerbach et al.](https://eprint.iacr.org/2026/1926) study stateless tags of this shape.

## Knowing that Bob has the key

Suppose that Alice's first payment is never mined, or is lost in a fork, and that her second goes through. Bob never saw the ciphertext, so he does not know $K$. The money is his, and he cannot find it.

Who should prevent this? A wallet has two parts. A small *device* holds the seed, shows each payment on its screen and signs when the user approves. A *host*, the computer that drives the device, reads the chain and makes the proofs. We do not trust the host, so the check falls to the device, which has no memory and no view of the chain.

The device cannot know which chain is the real one, but it can sign conditionally: "pay Bob, provided that the chain begins with these blocks". The host names a prefix of the chain by its Merkle root $X$, and the device signs $X$ along with the payment. We change the ledger so that the payment is valid only on chains that extend that prefix.

Now the device can demand evidence. It asks for a Merkle path that leads to $X$ from an earlier payment to Bob under the key $K$. If the host has made $X$ up, the new payment can never be mined. If a fork removes the earlier payment, it removes the new one too.

But could Bob find that earlier payment? The device checks that it spent Alice's own money, so this device must have approved it. At that time it either made the ciphertext itself or demanded a payment that was earlier still. The trail therefore leads back to a ciphertext that Bob can read. The device has checked every step, though it remembers none of them.

We prove that on the changed ledger **Bob's seed and the chain are enough to find every approved payment to his address that is mined**, whatever Alice's host does and however the chain forks. This is Theorem 1 of [the light wallet](notes/wallets/seed-chain-payment-recovery.md), and it is proved in [a Lean model](lean/wallets/seed-chain-payment-recovery/). It assumes sound hashes and signatures, correct decapsulation and trusted upgrades, that the ids of public coins (those of the ledger's transparent pool) never recur, and that [witnesses can be extracted](07-recursion.md) from the ledger's proofs. Alice's device must also have run the check at every approval in its account's life.

### What the light wallet gives up

The main cost is in privacy. Everyone can tell a first payment from a later one by its length. A first payment also needs a mark by which Bob can spot it before he has $K$, so each address comes with 32 random-looking strings of its own, and the payer shows one. Anyone who holds the address can therefore spot its first payments too. And once in 32 times two payers pick the same string, which shows everyone that they have a payee in common.

Beyond these leaks, the *memos*, the encrypted messages that tell payees of their new notes, add little to what the ledger shows. We prove this on paper, for honest hosts and a classical random oracle, under the conditions of [Theorem 5](notes/wallets/seed-chain-payment-recovery.md#the-games). The bound is useful only on a small scale. Over all addresses, few first payments may go to an address that was sent one before. And over all accounts and the whole run, far fewer than $2^{24}$ pairs of payments may come from one account within about an hour. Privacy of the changed ledger as a whole is open.

Another cost is the server's list, which grows in proportion to the chain's traffic. A server could hide a payment by leaving it off, so the 15 MB includes [a proof that the list is complete](code/wallets/seed-chain-payment-recovery/list-proof/). It takes 60 kB per sync, and a few core-seconds to make for each ten minutes of the chain. And anyone who holds Bob's address can slow his wallet without limit by making junk first payments, each of which adds a key to test.

## A retry must link or wait

The chain cannot stand in for the files when a payment has yet to reach it. Say that Alice holds two *notes*, or shielded coins, and pays Bob with the first. The payment leaves her computer, and before it is mined her disk is wiped. She restores the wallet from its seed, sees that both notes are unspent, and asks it to pay Bob. If it uses the second note, whoever holds the lost payment can still have that mined as well. No note is spent twice and no rule is broken, but Alice has *paid twice*: she has settled one debt with two valid payments.

The wallet has two ways to avoid this.

- **Link.** It can cancel the lost payment by spending the first note, in the retry or before it. It does not know which note that was, but it can spend them all. However, spending a note publishes its *nullifier*, the value that marks it as spent, and the lost payment shows the same value. Anyone who saw that payment learns that the new transaction comes from the same wallet.
- **Wait.** It can hold off until any lost payment has expired. It cannot tell whether there was one, so it must wait after every restore.

We prove that **there is no third way** on the recursive design's ledger, for a lone signer who remembers nothing. This is [the link-or-wait theorem](notes/wallets/paying-once.md), proved on paper. It counts every payment that is mined, applies when nobody whom the wallet can ask recalls the lost one, and takes the ledger's hashes, signatures and proofs to be sound.

The dilemma is not special to post-quantum cryptography. [Kiayias et al.](https://eprint.iacr.org/2026/217) face the same choice in Cavefish, their light-client protocol, where a service provider may withhold a signed transaction.

### Waiting safely

Even waiting takes care. Suppose that the lost payment expires at block 100. At block 120 the wallet sees that it was never mined, and Alice approves a retry with the second note. Then a fork from block 95 overtakes the chain, and its block 99 holds the lost payment. Alice's signature on the retry is as good on the new chain as on the old. Whoever made the retry's proof can make another there, and Bob is paid twice after all.

The conditional signature helps here too. What Alice meant was "pay Bob, provided that the chain begins with the blocks that I have just searched". If she signs that, the fork that revives the first payment cancels the second.

A restored wallet can therefore wait out any lost payment, search the chain, and sign its retry on that condition. A forgotten payment then either turns up in the search or can never be mined beside the retry.

We prove on paper that [a scanning wallet that does this pays each debt once](notes/wallets/paying-once.md#a-wallet-that-loses-its-files), under forks of any depth. Among other rules, it gives every payment a short expiry and the signed condition, validates the chain, and lists its own mined payments. On a chain that does not fork and takes its payments, it still pays, unless a holder of its [viewing key](goals.md#r37) plants records that the wallet lists as its own. The proof is for a sound ledger, one honest host with no copies and no co-signers, a user who counts the listed payments before approving, and a debt that stays at one address. It also assumes a margin that bounds how much shorter the wallet's view of the chain can be than at an earlier payment. [The full rules](notes/wallets/paying-once.md#the-paying-once-rule) also cover payments that are still in flight.

The price is time and reading. After each start the wallet waits at most 65 blocks, or 81 minutes, plus the margin. With no files and no trusted checkpoint, it also validates from genesis at each start, which at ten payments per second means [0.76 TB of reads for each year of chain](notes/wallets/paying-once.md#what-the-rules-cost).

[Approvals that expire after 72 blocks](notes/keys/expiring-approvals.md) give a similar guarantee on another of our ledgers, again taken to be sound. There the hosts are honest, no key leaks, and the restored host sees a chain no lower than any that an earlier one built on.

### When there is an invoice

Linking becomes easy if Bob sends an invoice with an identifier, which Alice checks on the device. From it and her account's key, the device derives [a worthless note that every payment of that invoice must spend](notes/wallets/session-memory-joint-payments.md). Paying twice is now a double spend. We work this out on another of our ledgers, [the cell design](notes/systems/cell-design.md), which builds each transaction from identical *cells* that each spend two notes and create two. There we prove on paper that an honest account pays an invoice at most once, however often its wallet is restored or copied. This counts the payments approved under the invoice's identifier, and holds under the conditions of [Theorem 14](notes/wallets/session-memory-joint-payments.md#paying-once).

An invoice can even spare the wait without forcing a link, if we count net of refunds. [Let every attempt be mined](notes/wallets/invoice-once.md), but let Bob draw on the invoice only once. Alice takes back each repeat by proving, in zero knowledge, that an earlier payment of that invoice is on the chain. She can then retry at once if she has the funds, though a repeat ties them up for two hours or more. We prove on paper, with ideal proofs, that the invoice costs her only its amount plus fees, net of refunds, even if her host lies and the chain forks. Her signing keys must stay safe, and for this debt she must approve only payments that show the invoice's *fingerprint*. This is a hash of Bob's request, which his device shows and of which she keeps a copy away from her host. The other conditions are those of [Theorem 3](notes/wallets/invoice-once.md#3-what-the-rules-give).

Collecting the refunds takes her viewing keys, whole blocks and her approval. It must be done within the ledger's cap on the age of notes, about 40 years for four notes spent together. An attempt that is never mined can still be linked to the next payment that spends one of its notes, and whether attempts are otherwise hidden is open.

## What remains open

**Without an invoice, can a wallet that reads little, or one that is copied, pay each debt exactly once?** After a restore, waiting and signing conditionally are enough, under the conditions above, for a wallet that scans on an honest host. The recursive design as specified has no conditional signatures, and its wallets can pay twice. A wallet that relies on private reads has more trouble telling that a payment is absent from the chain. Copies are harder still: two of them can each pay the same debt before either sees the other's payment, even in the light wallet.

**Can a stateless wallet read little and give up no privacy for it?** Scanning reads too much. Besides the light wallet, we try replacing the counter with [a chain of tiny coins](notes/wallets/fee-note-channel.md) and with [tags that the ledger keeps in order](notes/wallets/forgetful-wallet-payments.md), and each leaks something that a scan hides. We prove lower bounds for [the usual kinds of index](notes/wallets/memoryless-wallet-barriers.md), and for [copies that coordinate through the chain](notes/wallets/memoryless-wallet-copies.md), but none of them rules such a wallet out. [A fair target](notes/wallets/prime-wallets.md) is a wallet whose lost or copied files reveal no new links, and that reads 200 MB per day where a scan reads 2 GB.

---

[Contents](README.md#contents) · Next: [Twelve ledgers](11-designs.md)
