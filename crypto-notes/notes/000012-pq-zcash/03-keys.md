# 3. Keys that shift

A payment needs its owner's signature. But if Alice always signed under the same public key, anyone could pick out Alice's payments. So Zcash *shifts* the key, to make it look new every time.

Without curves, the simplest course is to hide key and signature inside the payment's zero-knowledge proof. That works well, but the proof then has to wait for the signature. Could we still have a key that is safe to show? A lattice key can be shifted, and with its signature takes 2.9 kB, against the curve's 96 bytes. A hash-based key can be disguised too, if the signer makes a small proof of its own.

## What a curve does

Alice's wallet has two parts. A small *device* holds the secret key and signs what Alice approves. A larger computer, the *host*, makes the zero-knowledge proof that Alice's coin exists. The host is not trusted with the funds.

Let the secret be $s$ and the public key $t=f(s)$, where $f(s)$ is $s$ times a fixed curve point. For each spend the host picks a random *shift* $r$, and publishes the shifted, or *rerandomized*, key

```math
rk=t+f(r)=f(s+r).
```

This is a random point, so it says nothing about Alice. The device can sign under it, with the secret $s+r$. And the host can prove that it is a shift of the key that owns the coin, which takes only $t$ and $r$. Zcash's Sapling and Orchard protocols work this way. So does [Tachyon](01-tachyon.md), with a 32-byte key and a 64-byte signature for each spend. Outputs carry them too, so as to look the same.

Neither the signature nor the proof reads the other, so a wallet can [sign and prove in either order](goals.md#r6). The host can prove while Alice is still deciding.

## Hiding the signature

Suppose that we shift nothing. The device signs under its long-term key, and shows the signature only to the host. The host adds a clause to its proof: "I have a valid signature on this payment, under the key that owns the coin."

Any signature scheme will do, and the signature can be long, since it is never published. One of our experimental ledgers, [the recursive design](notes/systems/recursive-design.md), checks sums and signatures inside hash-based proofs that anyone can merge. It hides a hash-based signature of 29 kB in this way. It can also [hide an unmodified signature from ML-DSA](notes/signing/stock-mldsa-proof.md), the lattice standard.

What we lose is the free order. With the hash-based signature, [0.3 to 0.8 s of proving](notes/systems/build-timings.md) follows Alice's approval in that design. More to the point, every signature now needs a prover after it, even one that merely corrects a memo. To win the order back, the signature must travel beside the proof again.

## Shifting a lattice key

[Lyubashevsky's lattice signatures](https://eprint.iacr.org/2011/537), the family that includes ML-DSA, also have keys $t=f(s)$ for a linear map $f$. Now $s$ is a *short* vector, one of small integers, and $f$ multiplies it by a public matrix. All users must share that matrix, or it would identify them. Anyone can find a long preimage under $f$ by linear algebra. The hard problem is to find a short one.

To sign, the device draws a random *mask* $y$, hashes $f(y)$ with the message to get a small challenge $c$, and responds with $z=y+cs$. The verifier recovers $f(y)$ as $f(z)-ct$, checks the hash, and checks that $z$ is short.

Now let the host add $f(r)$ to the key and $cr$ to the response. The two additions cancel:

```math
f(z+cr)-c\,(t+f(r))=f(z)-ct.
```

So if $z+cr$ is still short enough, we have a signature under the shifted key. Everything turns on the size of $r$, which is squeezed from two sides.

**The shift must be short, or the host could steal.** It would make up a key of its own, and solve for the long $r$ that shifts Alice's key onto it. So the host's proof has to show that $r$ is short.

**The shift must be wide, to hide the key as a curve does.** A shifted curve key reveals nothing, even to unlimited computation. For $f(r)$ to be nearly uniform, $r$ needs more entropy than $f(r)$ has bits. In [our basic scheme](notes/keys/shift-after-sign-signature.md), that makes $r$ about 160 times as large as $s$.

A narrow shift, about as small as $s$, is enough if we only ask that the key look random under the lattice assumption Module-LWE. [Connell et al.](https://eprint.iacr.org/2026/453) use one for Signal's private groups, and [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) for Bitcoin. [Note 000001](../000001-threshold-ml-dsa/ideas/across/derived-keys.md) derives child keys for a group's ML-DSA key in this way, with a public shift.

### Each signature uses up some of the shift

To hide $cs$, the mask already has to be far larger than it. Hiding $cr$ as well would take a mask 160 times larger again, and a longer signature. Instead we let each signature leak part of $r$.

Picture a secret $r$ between 0 and 2, added to a random $z$ between 0 and 9. A sum of 5 says nothing about $r$, a sum of 1 rules out one value, and a sum of 0 gives it away. A real shift has about 2,000 coordinates, and a signature is a blurred look at each of them.

We can afford this as long as enough of $r$ stays unknown. The basic scheme starts with 1,300 bits of entropy to spare. Our bound leaves it 702 after one signature, 273 after two, and none after three. So a shifted key can sign twice, which allows one correction. After that the host needs a new shift and a new proof. In this basic scheme, key and signature take 3.3 kB, with a short salted hash of the coin's commitment that ties them to the coin.

### One mask, many challenges

Many of those bytes pay for the width of the mask. Could it be narrower?

The response $z=y+cs$ leans slightly toward $cs$, and over many signatures that would reveal $s$. So lattice signers use *rejection sampling* to cancel the lean. Each response gets a weight, which is 1 on average, and is kept with probability proportional to that weight. If weights can reach 5, the probability has to be the weight divided by 5, and a signature takes five tries. A narrower mask has wilder weights, and the tries soon run into the thousands.

[List rejection](notes/keys/list-rejection-signature.md) derives several challenges from one mask, by hashing with a counter. Say that four responses have weights 0.5, 5, 0.2 and 0.3. Lay them end to end on a ruler of length 8, and pick a random point of the ruler. If it falls on a weight, send that response. If it falls on the two units left over, try a new mask.

Each response is still chosen in proportion to its weight, but the heavy one has borrowed the room that the light ones did not use. The ruler, whose length is fixed in advance, need only fit the sum, and the sum of a long list is far more predictable than any one weight. This is [Song, Cuff and Poor](https://arxiv.org/abs/1408.4522)'s *likelihood encoder* from information theory, put to work as a rejection sampler. [Note 000001](../000001-threshold-ml-dsa/ideas/test-split/stretching-local-rejection.md#private-choice-among-several-challenges) tries the same pick in a group of signers.

Lists can be long, because a challenge is [over a thousand times cheaper](notes/keys/list-rejection-signature.md#the-device-the-verifier-and-the-circuit) than a mask, which has to be sampled and multiplied by the matrix. With about 16,000 challenges in a list, our signer needs 7 masks on average, where single challenges would need [an estimated 10,000](notes/keys/list-rejection-signature.md#what-it-gives). Together with some other savings, this brings key and signature down to 2.9 kB.

That is less even than the 5.3 kB of unshifted ML-DSA-65, against which we sized the lattices. The signature is shorter largely because its masks are narrow Gaussians, where ML-DSA has simple uniform ones. The key is half the size, because the host rounds it coarsely and counts the rounding as part of the shift. Our challenges are also short, about as hard to guess as a 128-bit key. With challenges twice as long, on lattices of the same strength, the total is [3.4 kB](notes/keys/list-rejection-signature.md#the-six-sets).

### Three shifted lattice keys

Two larger schemes, sized against ML-DSA-87 rather than ML-DSA-65, spend their bytes on other things. One keeps the standard verifier, whose parameters happen to leave just enough room for a shift that is both short and wide. The other has a more refined signer that hides the shift along with the secret, so that nothing is used up.

| Scheme | Signatures per shifted key | Key and signature | Forgers that our proof covers |
|-|-|-|-|
| [List rejection](notes/keys/list-rejection-signature.md) | two | 2.9 kB | quantum |
| [Standard ML-DSA-87 verifier](notes/keys/stock-verifier-key-shift.md) | one | 7.2 kB | quantum |
| [Hidden shift](notes/keys/rerandomisable-lattice-signatures.md) | any number | 8.0 kB | classical |

In all three, even a host that chooses the shift cannot forge. We prove this in the random-oracle model, from lattice problems like those behind ML-DSA, assuming that the shift can be extracted from the host's proof. With no lattice assumption, we also prove that for all but a small fraction of shared matrices the keys and signatures cannot be linked, even by someone who later learns every secret key. That takes fresh randomness and a secret channel between host and device, and it leaves out timing. The pages in the table give the other conditions.

## Why a hash-based key cannot simply be shifted

A hash has no linear structure, but might some clever scheme get the same effect? Start with a toy. The device picks a secret $x$ and gives the host its hash, $H(x)$. To pay, the host publishes $H(x)$ and proves that it belongs to the coin's owner. The device approves by revealing $x$. (A real one-time key has many such secrets, so that it can sign a message.) The proof can come first, as we wanted. But a second payment would show the same $H(x)$, so the device must prepare a new key for each.

Disguising $H(x)$ would not help. The verifier would still hash $x$ in both payments, and anyone can run the verifier and watch what it hashes.

We prove that [schemes that use the hash as a black box cannot avoid this](notes/keys/unlinkable-signing-rates.md), following an argument of [Barak and Mahmoody](https://eprint.iacr.org/2008/033). A forger with unlimited computation can imitate everything about the device except its secret hash inputs. So the verifier has to hash some of those, as it hashed $x$. But a device that has made $Q$ hash queries has at most $Q$ such inputs, and sooner or later they repeat. If the verifier makes $v$ queries, then after $O(vQ)$ payments an observer can link them, with a small but non-negligible advantage. When all costs are polynomial, an ideal cipher, or ideal public-key encryption with sparse ciphertexts, does not change this.

The theorem is for independent accounts, and a verifier that anyone can run without consulting the ledger. It also supposes that the device gives the host no further keys, and that nobody proves anything once Alice has approved. That suggests three ways out. The device can [keep restocking the host with keys](notes/wallets/wallet-options.md). The host can prove afterward, which is the hidden signature again. Or the device can prove.

## A device that proves

Let the public key be $t=H(s)$, and let the host [disguise it by hashing once more](notes/keys/hash-key-blinding.md), with a random $r$:

```math
rk=H(r,t).
```

Two zero-knowledge proofs open this value.

- The device proves "I know $r$ and $s$ with $rk=H(r,H(s))$." It hashes the payment into the proof's challenges, which makes the proof a signature. This is [Bellebaum's](https://eprint.iacr.org/2025/1193) key blinding.
- The host proves "I know $r$ and $t$ with $rk=H(r,t)$, and $t$ owns the coin."

Unless someone finds a collision, both speak of the same $t$. Yet neither reads the other, and no verifier ever hashes $s$. [Chen et al.](https://eprint.iacr.org/2024/650) join two proofs in this way for anonymous attestation. [Note 000011](../000011-bitcoin-upgrade/16-naest.md) blinds FAEST keys within a single proof, for watch-only addresses in Bitcoin.

A microcontroller seems an unlikely prover, but this statement has only two hashes in it. On an emulated Cortex-M4, [our device](notes/keys/hash-key-blinding.md#measurements) makes a proof of 16 kB in 140 million cycles, computing it twice as a guard against faults. [An ordinary hash-based signature](notes/signing/stateless-hash-signer.md) of that size, guarded in the same way, takes 223 million, though only a quarter of the RAM. Another of our ledgers, [the logged design](notes/systems/logged-design.md), applies the idea with AES in place of the hash.

We prove the hash version unforgeable and unlinkable, against quantum attackers too, with the proof's hash as a random function and standard hypotheses on the others. Two builds of the signer must never share random masks. For unlinkability, $r$ and a second random value in the host's signing request must also stay hidden. [The theorems](notes/keys/hash-key-blinding.md#3-signing-under-a-blinded-key) give the conditions in full.

The quantum bound is the weaker one; it counts the proofs that honest devices have made. When validators check the host's proofs directly, [it gives](notes/keys/hash-key-blinding.md#the-bound-in-figures) roughly 64 bits against theft, counted to where the bound reaches 1, for up to $2^{60}$ such proofs. It gives nothing once there are $2^{65}$ to $2^{67}$, depending on the assumed cost of a hash call.

The scheme's weak point is that every approval publishes a proof about the long-term secret. A lasting fault in our prover's randomness can reveal that secret to the world, and a malicious device can write it into a proof on purpose.

## What the free order is worth

Even at 2.9 kB, a shown key and signature take thirty times the curve's bytes. They need not stay on chain, though. Whoever first [merges a payment's proof with others](07-recursion.md) can also prove that its signature is valid, and then drop it. In [a prototype with another of our lattice keys](notes/keys/either-order-under-recursion.md), merging then takes 2.0 times as long for two payments, and 3.4 times for a block of 64. The merge's circuit has to run the signature's hash, so we must assume that the scheme stays unforgeable with a real hash in place of the random oracle.

In the recursive design the free order saves less than a second, and our wallet there already waits 30 s or more to mask its timing. The real prize is flexibility: once proved, a payment can be signed and sent with no prover at hand. Most of [our ledgers](11-designs.md) do without that, and hide the signature.

The 2.9 kB scheme leaves a good open problem. Its host must count the signatures under each shifted key, and one restored from a backup may publish a third. The funds stay safe, but our proof of unlinkability no longer covers that key. Could a computational argument carry on where the entropy runs out?

Shared accounts are another. With curves, [Gouvêa and Komlo](https://eprint.iacr.org/2024/436) let any quorum make a single signature under a shifted key. We [show one key for each signer](notes/keys/either-order-signing.md), and must choose the signers before proving. [The next chapter](04-signing.md#signing-in-a-group) looks at why quorums are hard, and [note 000001](../000001-threshold-ml-dsa/README.md) at what one ML-DSA signature from a quorum costs.

---

[Contents](README.md#contents) · Next: [Signing on small devices](04-signing.md)
