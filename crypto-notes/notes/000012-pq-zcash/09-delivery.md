# 9. Private delivery

When Alice pays Bob, the chain records a commitment to the new coin. Bob cannot spend it without the secrets inside, and may be offline, so Alice encrypts them to Bob's address and posts the ciphertext with the payment. Nothing on it says whom it is for. In Zcash today, Bob's wallet finds it by *scanning*: it downloads every payment on the chain and tries to decrypt each one.

[ML-KEM can take over the encryption](notes/delivery/cell-labeled-kem.md), but two things get worse. One key no longer serves many unlinkable addresses, and the scan becomes a much larger download. Lattices turn out to have just enough algebra to give the addresses back. The download is the harder problem.

## What curves give

Bob would like to give each payer a different address, so that two payers cannot tell that they pay the same person. In Sapling and Orchard, Zcash's current protocols, this is almost free. Bob has one secret number $s$. For each address the wallet picks a new curve point $B$, and hands out $B$ and $sB$. To anyone who lacks $s$, these pairs look unrelated.

Alice picks a random $r$ and posts $rB$, which takes 32 bytes. The two now share a Diffie–Hellman secret, which gives them an encryption key:

```math
r(sB)=s(rB).
```

Alice computes the left side and Bob the right. Bob only multiplies what was posted by $s$, and never needs to know which $B$ it came from. So one *trial* decryption tests a payment against every address that Bob has ever issued.

The wallet need not even remember its addresses. It can be *stateless*: its files are only a cache, and if they are lost, it finds all its money again from the seed that its owner backed up.

## Tachyon remembers each payer

The payment protocol that Tachyon's documentation sketches delivers payments without curves, and without a scan. Bob gives each payer a separate ML-KEM key. Alice's first payment, her *first contact*, posts a ciphertext of 0.8 to 1.6 kB, depending on the parameter set. That leaves the two with a shared key, their *channel*. In place of a KEM ciphertext, her later payments carry a short *tag* derived from that key.

Bob knows which addresses he has issued and which tags come next, so he can look up his payments on a server, first contacts included. He does so by *private information retrieval* (PIR), which lets a client read a row of a table without showing the server which row.

This economical design works by remembering: the wallet keeps state for every channel. But files get lost, restored from old backups and copied to second machines. So we were curious how far a stateless wallet could get without curves.

## With a few keys, addresses link

An ML-KEM address contains a public key, so two addresses with the same key plainly belong together. A wallet with a new key for every address would have to keep count of them, through every restore and on every copy. So a stateless wallet derives a fixed number, say eight, puts a random one in each address, and tries all eight on every payment. Two of its addresses are then linked one time in eight.

Extra keys can be made cheap. Most of a trial's time goes into ML-KEM's defense against malformed ciphertexts: having decrypted a message, it encrypts it again and checks that the result matches. A wallet can decrypt under all its keys, choose the likeliest one in constant time, and [re-encrypt only once](notes/delivery/trial-decapsulation.md). [Our code](code/delivery/trial-decapsulation/), which works in batches and steps outside the standard's interface, tries eight ML-KEM-1024 keys in 6.7 µs. One by one, even with precomputed keys, the library of [note 000003](../000003-fast-mlkem-mldsa/README.md) takes 33 µs.

Still, a wallet that tries $T$ keys has addresses that link one time in $T$, and no speedup will make that negligible. Could a cleverer scheme escape this trade, using only hashes and a KEM as black boxes?

To see why not, strip the problem down to hashes. Let each address be one of eight secret keys $k_i$, and let a payer mark a payment with a nonce $y$ and the hash $H(k_i,y)$. The wallet recognizes the mark by repeating the payer's query to $H$. It does not know which address was used, if any, so it makes eight guesses, querying $(k_i,y)$ for every $i$.

Those guesses link the addresses. Pick any payment on the chain, and read off its $y$. Whoever holds an address of Bob's can predict one of the eight queries that his wallet will make to test it. Two of his addresses predict the same query one time in eight, and addresses of different wallets do not.

In this small case, that is a roundabout way of comparing two keys. But it still works when the addresses are disguised. [We prove](notes/delivery/blind-address-issue.md) that in any scheme built from a random oracle alone, a stateless wallet that makes $T$ queries per payment, and rarely errs, has addresses that can be linked with advantage about $1/T$. The theorem asks that payers, too, keep no state and see no earlier payments. It also asks that many payments to one address look unrelated to those who hold none of the wallet's addresses. Its observers have unlimited computation and polynomially many queries, so it limits what can be proved, rather than giving a practical attack.

The bound still holds if we add an ideal trapdoor permutation. With the hash, that gives an anonymous KEM that resists chosen ciphertexts, so a KEM used as a black box does not help. To do better, we have to open the box.

## One lattice key, any number of addresses

Inside, lattice encryption has the same shape as Diffie–Hellman, with a matrix in place of the point $B$. Bob's secret is a short vector $s$. For each address the wallet picks a new matrix $A$, and hands out $A$ and $b\approx As$, where $\approx$ hides a little fresh noise. Under Module-LWE these pairs look random, and therefore unrelated.

Alice picks a short vector $r$ and posts $u\approx rA$. The two again share a secret, this time up to noise:

```math
rb\approx rAs\approx us.
```

Alice uses the left side to encrypt a random message, and Bob uses the right side to decrypt it. Once again, Bob has not needed to know which address was paid.

The obstacle is the re-encryption, for which Bob does need the address. So we have Alice tell him. The wallet derives each address from its secret key and a random 16-byte *index*, which the address displays. Alice appends the index to her ciphertext, masked by a hash of the message. Bob decrypts the message, unmasks the index, rebuilds that one address and re-encrypts.

This is our [diversified KEM](notes/delivery/diversified-kem.md). It joins two earlier ideas: [Liu and Tromer](https://eprint.iacr.org/2021/1256) draw many lattice keys under one secret, and [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173) recover an address's index on receipt. With $A$ expanded from a short string, addresses and ciphertexts take 1,584 bytes each, against 1,568 for ML-KEM-1024. The extra 16 are the index. A trial needs [about 0.1 ms](code/delivery/diversified-kem/), close to what our batched code spends on 256 ML-KEM keys, but here the addresses never run out.

We prove that ciphertexts hide their contents and their recipient under chosen-ciphertext attack. Addresses are unlinkable unless the attacker sees which wallet accepts a payment, which would give away the owner in any scheme. The proof treats hashes as random oracles and fixes the corrupt wallets in advance. It covers classical attackers, and quantum ones with a much weaker bound. These proofs are on paper, and Lean checks that decryption is correct when the noise is small enough.

### Every address shows more equations

The main price is in the assumption. An ML-KEM-1024 key shows four noisy equations, or *samples*, in its secret. Our wallet shows four more with every address, without limit. The count can matter, since the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms make use of large numbers of samples ([Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) survey both). Our parameters come from the guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463), who size them against the usual lattice attacks. By [our estimate](code/delivery/lwe-diversified-addresses/many_samples.py), Arora–Ge and BKW cost more than those attacks here. Still, that the parameters stay hard with unlimited samples is our own assumption.

We can assume less. Anyone can make new samples from old ones, by taking short random combinations and adding noise. If the wallet gives its real addresses noise of exactly the resulting shape, a reduction can manufacture them all from one ordinary public key. [That variant](notes/delivery/lwe-diversified-addresses.md) needs only the eight-sample instance behind the standard signature scheme ML-DSA-87. Its ciphertexts grow from 1,584 bytes to 2,384, and its reduction loses a factor linear in the number of addresses.

## The download

Suppose that the chain carries ten payments per second. With eight ML-KEM keys, a server core tries a whole day's payments in about six seconds. The download is the larger cost. In [the recursive design](notes/systems/recursive-design.md), one of our experimental ledgers, each payment has 2,272 bytes, 1,568 of them its ciphertext, which means every wallet [downloads about 2 GB per day](notes/systems/daily-reads.md).

Shorter ciphertexts can only do so much: even with a curve point in their place, a third of the download would remain. The real saving is not to fetch other people's payments at all.

So why not give a stateless wallet tags too? Suppose that Bob has a thousand tags, that every payment to him carries one, and that he looks them all up. A new payer must make a valid tag from the address alone, so anyone who holds the address can. An attacker prepares a million payments to it, posts none, and lists their tags. The attacker now recognizes nearly every real payment to that address, [however cleverly the tags were derived](notes/wallets/memoryless-wallet-barriers.md). A channel's tags escape this because they need a key that only payer and payee hold.

We explore three routes for a stateless wallet. In each, the wallet first learns which payments are its own, and then fetches only those by PIR.

- **Let address holders see.** The payer computes [a tag from the address and the payment](notes/delivery/private-batch-lookup.md). The wallet downloads about 11 bytes of every payment and tests the tags.
- **Rebuild the channels.** Payer and payee [recover their shared key from the chain](notes/wallets/seed-chain-payment-recovery.md), instead of keeping it in a file. Again the wallet tests a short excerpt of every payment. [Chapter 10](10-wallets.md) explains how.
- **Have a server scan.** In Liu and Tromer's *oblivious message retrieval*, each payment carries a *clue*, an encryption of zero under its payee's key. A server tries to decrypt every clue, working under homomorphic encryption so that only the wallet learns the results. [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) report a download of about 4 MB for half a million messages, over half a day's worth here, from a server trusted to compute correctly. We sketch [a version in which the server may lie](notes/delivery/exact-linear-test.md).

Here are our estimates at ten payments per second, for a wallet with modest traffic of its own. They come from several cost models, so only their rough sizes should be compared.

| Way of finding payments | MB per day | Main price |
|-|-|-|
| Scan | 1,965 | The download |
| Keep channels in files | [10](notes/wallets/file-keeping-wallet.md)–[18](notes/systems/daily-reads.md) | The wallet is not stateless |
| Let address holders see | [17](notes/delivery/private-batch-lookup.md#8-costs) | Whoever holds an address sees every payment to its key, for life, and can censor them |
| Rebuild the channels | [15](notes/wallets/seed-chain-payment-recovery.md)–[25](notes/systems/daily-reads.md) | First contacts to one address are sometimes visibly linked, and junk can slow a wallet without limit |
| Have a server scan, though it may lie | [36–40](notes/delivery/exact-linear-test.md) | Only a sketch. Each payment needs a 4.6 kB clue and a proof that it is well formed, and checking the fetch needs a second node, which holds the data and is honest |

Even the fetch needs care if the server may lie. The wallet can check what it receives against the chain, but the check is itself a leak: a server that spoils row 7, and sees the wallet give up, has learned that the wallet wanted row 7. Of the three routes, only the first has a defense worked out, and its figure includes it. Separately, we build [another defense](notes/delivery/abort-safe-linear-pir.md) on an idea of [Chung, Kalai, Liu and Raz](https://eprint.iacr.org/2011/273).

## What remains open

Each of the three routes leaks something that a scan hides. The server scan aims to leak least, but its wallet fetches a fixed 16 payments at a time, and someone who pays it 16 times can learn, with the server's help, whether there was a 17th. From lattice assumptions we can even build [one public table that serves every wallet](notes/delivery/keyless-message-detection.md), so that nobody scans at all. But its sizes are far beyond use, and a wallet's lookups still show the server roughly how many payments it has received.

So can a stateless wallet read just a tenth of what a scan does, and give up no privacy for it? That is [an open question](notes/wallets/prime-wallets.md).

---

[Contents](README.md#contents) · Next: [Wallets that lose their files](10-wallets.md)
