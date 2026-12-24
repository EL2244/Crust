# 4. Signing on small devices

A hardware wallet, or *device*, is far too small to make a payment's zero-knowledge proof. It holds the keys, shows the payment to its user, and signs if they approve. The proof is left to the *host*, the untrusted computer that drives it.

Curves make the device's job easy. In Tachyon, as in Zcash today, it returns a 64-byte Schnorr signature under a [rerandomized key](03-keys.md), one shifted to look new for every spend. The host proves that this key belongs to the coin's owner. Validators check the signature separately, so neither machine waits for the other. The device is also *stateless*: it keeps only a secret seed, and can be cloned or restored from a backup without harm. And several devices can share one key.

Post-quantum signatures are longer. From lattices, Falcon-512 takes 0.7 kB and ML-DSA 2.4 to 4.6 kB. From hashes, SLH-DSA takes 7.9 kB or more. The standards also give no way to rerandomize a key, so a published key would link all of its owner's payments. One move answers both problems, at the price of making the host wait. The device hands over its signature, and the host proves that it holds a valid signature from the coin's owner. Neither key nor signature reaches the chain.

That changes what makes a signature good. Its length now matters little. What counts is the device's work, and the size of the *circuit*, the fixed list of steps by which the proof runs the signature's verifier. We try a tree of hashes, a standard lattice signature and a tiny proof in this role, and each can serve a lone signer. Sharing a key turns out to be much harder, and hardly necessary.

## A tree of hashes

A hash-based signature signs by revealing secrets. Take four secrets and hash each three times, making four *chains* whose ends are the public key. The message is hashed to four digits from 0 to 3. To sign (2, 0, 1, 1), reveal the values that lie 2, 0, 1 and 1 steps before the ends. The verifier hashes each one forward and expects the end.

Anyone can hash a revealed value onward, and so lower a digit. SPHINCS+C, by [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), therefore takes up an older idea and accepts only digits with a fixed sum, say 4. The signer rehashes its message with a counter until the sum is right. Lowering one digit now means raising another, which means inverting the hash.

The fixed sum has a second use. The verifier always makes four steps, but a circuit is laid out before anyone knows on which chains they will fall, so the plain circuit has room for all twelve. Ours has room for four, and lets the host route each to the chain that needs it.

A key of this kind can safely sign only once, and a stateless device cannot remember which keys it has used. So, as in SLH-DSA, the keys form an enormous tree, in which each one signs a batch of keys in the layer below. For every message the device picks a random-looking path and rebuilds it from the seed, and the verifier checks a signature at every layer. In [our variant of SPHINCS+C](notes/signing/stateless-hash-signer.md), the circuit for the whole path takes 1,348 *hash calls*, or compressions. Without routing it takes 2,800.

### Could the verifier hash much less?

Replacing the chains with [a structure that signs more bits per call](notes/signing/ladder-hypertree-signatures.md) brings a tree down to 640 calls, though the device must then send 38 kB.

To see where such gains end, count what a tree must cost if the signer can afford $2^{16}$ hashes. A one-time key then has at most $2^{16}$ secrets, so the choice of one to reveal carries at most 16 bits, and signing 128 bits takes at least eight. A layer multiplies the number of keys by at most $2^{16}$, so reaching $2^{64}$ keys takes at least four layers. That makes 32 secrets for the verifier to hash.

Now ask for $\lambda$ bits of security at polynomial cost, from a key that signs exponentially many $\lambda$-bit messages. The eight and the four both grow like $\lambda/\log\lambda$. [We prove](notes/signing/plain-signature-floors.md) that no stateless scheme built from a random oracle alone escapes their product, whether or not it is a tree. To withstand forgers with unlimited computation, its verifier must asymptotically make $\Omega(\lambda^2/\log^2\lambda)$ queries.

The count also explains why these signatures are long, since each secret has $\lambda$ bits. If the verifier is deterministic, a signature needs $\Omega(\lambda^3/\log^2\lambda)$ bits, [unless the verifier makes far more queries](notes/signing/plain-signature-floors-adaptive.md). [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) arrived at this length from a conjecture about how few queries such a forger needs, and we prove a form of it.

These bounds say nothing at practical sizes. There we have [a bound of a few kilobytes](notes/signing/hash-signer-reply-floor.md), but only for a narrow class of signers that reveal whole hash values, as SLH-DSA does.

## A standard lattice signature

ML-DSA needs no tree, and [the device can run it unchanged](notes/signing/stock-mldsa-proof.md). The difficulties fall on the host, which must [fit modular arithmetic](notes/signing/product-lane-signature-proof.md) into a proof built for hashing. The public key also contains a short seed, which a verifier expands into a large matrix. Proving that expansion [doubles](code/signing/stock-mldsa-proof/cycle/times.out) the time that the host spends on the signature, though it takes only a third more room.

But the circuit [can skip it](notes/signing/hidden-stock-signatures.md). The device expands its own key and hashes the result, and the owner's coins commit to that hash. The circuit then accepts any matrix with the right hash. A thief can invent a matrix for which signing is trivial, but it has a different hash, and so spends nobody else's coins. For ML-DSA-87, the largest parameter set, the whole check then takes the room of about 1,000 hash calls, most of which hash the key.

## A device that proves

Tachyon's device [never makes a proof](goals.md#r5). If we give that up, a very small proof can be the signature. Let the public key be the encryption of two fixed blocks under a secret AES key. To sign, the device proves that it knows the key, and hashes the message into the proof's challenges. FAEST, by [Baum et al.](https://eprint.iacr.org/2023/996), signs with a proof about AES, in as little as 3.5 kB in [version 3](https://faest.info/faest-spec-v3.0.pdf). [Note 000006](../000006-faest/README.md) explains that version and proves it secure, with ideal hashes and assumptions on AES. But FAEST's verifier recomputes thousands of the signer's seeds. We want a verifier that hashes little more than it is sent.

The proof must commit to only about 500 bytes of AES's inner values. So the device can afford an encoding redundant enough for a few spot checks to catch any lie. It packs the values into polynomials of degree at most 22, each with eight coefficients of data and 15 random ones. It evaluates these at 3,328 points, and puts the values at each point in one leaf of a Merkle tree. The layout is that of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), and our use of it owes most to [Feneuil and Rivain](https://eprint.iacr.org/2022/1407).

Suppose that the verifier wants the sum of two of the polynomials. The device sends the sum, and opens 15 leaves chosen by a hash, in which the verifier can add the two values itself. A false sum agrees with the true one at no more than 22 of the 3,328 points, so each leaf exposes it more than 99 times in 100. Yet the opened leaves say nothing of the key, because 15 random coefficients hide any 15 values. The rest of the protocol tests that the leaves really lie on such polynomials, and reduces all of AES to one masked check of this kind.

[The resulting signature](notes/signing/aes-proof-signature.md) has 7.1 kB. Its circuit takes some field arithmetic and 240 hash calls, against 1,348 or 640 for the trees.

## The signers side by side

We compare the signers in [the recursive design](notes/systems/recursive-design.md), one of our experimental ledgers, which checks sums and signatures inside hash-based proofs that anyone can merge. We pick the variant with proofs of 81 kB. The design uses our tree of chains [with hash values widened to 192 bits](notes/signing/recursive-hash-signer.md). That tree and ML-DSA-87 aim above the 128-bit security of the other two. The device is [an emulated Cortex-M4](code/shared/cortex-emulator/) that runs [a whole wallet firmware](code/systems/recursive-design-specification/firmware.out) and rechecks its work before it answers.

| Signature | Device sends | Device's cycles, in millions | Circuit, in hash calls | Host's proving after approval |
|-|-|-|-|-|
| [SLH-DSA-128f](notes/systems/recursive-design-exchanged-parts.md) | 17 kB | 345 | [over 7,700](code/systems/recursive-design-exchanged-parts/slh-counts/) | [1.05 s](code/systems/recursive-design-exchanged-parts/slh-recursion/times.out) |
| Our tree, with wider values | 29 kB | 317 | 1,663 | [0.3 s](code/signing/stock-mldsa-proof/cycle/times.out) |
| ML-DSA-87, with the expansion proved | 7.3 kB, key included | 66 | the room of 1,315 | [0.6 s](code/signing/stock-mldsa-proof/cycle/times.out) |
| Our AES signature | 7.1 kB | 110 | 240 | 0.3 s, estimated from the tree's |

The device is the slow half. At 64 MHz, with [a margin of 12%](notes/systems/recursive-design.md) on these cycles, the tree takes it [5.6 s, or 8.8 s from slow flash](code/systems/recursive-design-specification/firmware.out). The AES signature needs about a third of that work, and ML-DSA a fifth. The payment's proof stays at 81 kB whichever signs. Its circuit is padded to a fixed size, so the AES signature saves the host no time over the tree, but it [leaves room](notes/signing/aes-proof-signature-blake3.md) for six more signatures.

## Signing in a group

An account may be shared, so that any two of its three members can spend. Schnorr signatures are linear, so the members can split one key and add up their parts of one signature, as in [Komlo and Goldberg](https://eprint.iacr.org/2020/852)'s FROST. [Garillot, Kondi, Mohassel and Nikolaenko](https://eprint.iacr.org/2021/1055) show that they can even do so statelessly. There are lattice counterparts of FROST, such as Ringtail, the two-round scheme of [Boschini et al.](https://eprint.iacr.org/2024/1113), and Mithril, the threshold ML-DSA of [Celi et al.](https://eprint.iacr.org/2026/013). [Note 000001](../000001-threshold-ml-dsa/README.md) surveys and builds schemes that end in an ordinary ML-DSA signature. Most remember a nonce through a session. [Its stateless signer](../000001-threshold-ml-dsa/ideas/test-opened/stateless.md) takes three of four members, at most one of them corrupt. On a dealt key, the busiest member sends about 117 kB in 54 rounds.

A hash cannot be computed in parts like this. A trusted dealer can make the key, as in the scheme of [Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241). With no dealer, and short of running the hash's code under multiparty computation, some member must hash each secret, and so must know it. [Kondi and Kumar](https://eprint.iacr.org/2026/2194) turn this into a barrier for the standard hash-based signatures.

With an honest majority, that computation is affordable for computers, though not for our devices. Notes [000006](../000006-faest/README.md#potluck) and [000008](../000008-threshold-mpc-in-the-head/README.md) put AES under it, for a variant of FAEST and for MQOM and SDitH under their own verifiers. For two of three, each member sends about 10 MB or more before the message is known, and about 2 kB to each recipient in two rounds after it. What is prepared may be used only once, so the members must keep records or trust a log. [Note 000010](../000010-single-framework/README.md#mpc-layers-and-online-variants) gives the condition on quorums under which records suffice, and no quorum meets it if every member can be reset.

Our AES signature looks more promising, since Alice and Bob can hold additive shares of its polynomials. [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) show how to build the Merkle tree without seeing what is in it: each member hides their share of a leaf under a random pad, and reveals the pad only if that leaf is opened. Their signers draw fresh randomness and remember it through a session.

A stateless Alice must instead derive everything from the seed and the request. So Bob signs once with Alice, and sees 15 leaves. Bob then repeats the request with new pads. The polynomials are the same, but the root is new, and so the hash picks other leaves. Alice cannot tell this from a first run, and opens 15 more. Any 23 values determine a polynomial of degree 22, so Bob almost surely has the key.

For a class of such protocols that use the hash as a black box, [we prove](notes/signing/aes-proof-signature-quorums.md) that stateless repairs can only slow Bob down. Helped by the host, Bob still gets the key with inverse-polynomial probability after polynomially many approvals. (Even if a run makes only as many hash queries as one lone signature, the theorem's attack takes [4.4 billion approvals](code/signing/aes-proof-signature-quorums/quorum/counts.out) for a chance of $2^{-18}$, which no user would give.) Note 000001 proves [a barrier of the same kind](../000001-threshold-ml-dsa/proofs/stateless-rules.md) for ML-DSA. One way out is to outnumber Bob, and our page on quorums sketches a protocol of 20 rounds, set up by an honest dealer, in which all three members must sign. Another is to keep state, as in [our two-of-three scheme](notes/signing/threshold-walk-signatures.md), which shares a few-time hash-based key and lasts about a thousand approvals per device.

But why insist on one signature? It saves bytes and hides how the account is shared, and the host's proof already does both. So each member can simply sign with their own key, and the proof can check that enough of the account's keys have signed. The recursive design does this for up to 16 members, at the cost of more proving for each signature. The members keep no session and need never be online together, and the proof is the same size as a lone signer's.

## Where it stops

**Hiding the signature costs assumptions.** With an ideal hash and a secure AES, we prove the tree and the AES signature unforgeable against classical and quantum attackers, under the conditions on firmware below. But a circuit must run the hash's code, and an ideal hash has none. The tree fares best, because it also has a reduction to properties of a real hash. For ML-DSA and the AES signature, we assume that unforgeability survives. ([Note 000007](../000007-verified-ml-dsa/README.md) carries ML-DSA's proof down to machine code, but with ideal hashes.) And to turn a theft into a forgery we must extract the signature from the thief's proof, which in the recursive design [is also an assumption](07-recursion.md).

**The proof waits for the signature.** To [sign and prove in either order](goals.md#r6), the signature must travel beside the proof again. Our AES signer can [sign under a commitment to its key](notes/signing/aes-proof-signature-hiding.md), which plays the part of the rerandomized key. Each payment then carries 9 to 10 kB more.

**Creating a shared account is delicate.** A stateless device cannot remember who the other members are, so the list of them passes through untrusted hosts. In [the recursive design](notes/systems/recursive-design-specification.md), a malicious member who replaces or withholds it can cause funds to be lost. Only the duties that the specification lays on the members stand in the way. Nothing enforces them, and no theorem shows that they are enough.

**The proofs set conditions on the firmware.** For [the tree](notes/signing/stateless-hash-signer.md#two-builds-on-one-seed), no two builds of the device's firmware may sign differently under one seed, since each one-time key must sign just one value. For [the AES signer](notes/signing/aes-proof-signature.md#what-we-prove), each build must be a correct signer that suffers no faults and has a name of its own.

**Our signers do not withstand faults.** A stateless signer that is asked twice repeats its computation, and a glitch can make the two runs differ. A one-time key then signs two values, as [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) showed for SPHINCS, or our AES signer opens too many leaves, just as Alice did. Our firmware therefore recomputes each signature and compares the results. But then its reaction to a fault shows whether the fault changed anything. This is [Clavier](https://doi.org/10.1007/978-3-540-74735-2_13)'s ineffective fault attack (CHES 2007), which [Dobraunig et al.](https://eprint.iacr.org/2018/071) extend to imprecise faults. In emulation, 256 such faults draw the secret out of our firmware, for [the tree](code/signing/recursive-hash-signer/device_faults.out) and for [the AES signer](code/signing/aes-proof-signature-blake3/device/faults.out). We [sketch a signer](notes/signing/aes-proof-signature-faults.md) that recovers silently from one fault per run, and building one is an open problem.

---

[Contents](README.md#contents) · Next: [Forgetting old payments](05-sets.md)
