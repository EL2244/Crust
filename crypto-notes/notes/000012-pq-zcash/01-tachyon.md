# 1. What curves do in Tachyon

Zcash's shielded payments descend from Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) Money is held in hidden coins, called *notes*, and the chain shows only a commitment to each. To spend a note, its owner proves in zero knowledge that it is one of those on the chain. They also publish its *nullifier*, a value that marks the note as spent without saying which note it is.

This is hard to scale. Every payment brings a proof for validators to check, and every nullifier must be remembered forever. [Tachyon](https://github.com/tachyon-zcash/tachyon), Zcash's proposed next protocol, is sized for up to tens of thousands of payments per second. So it lets validators forget old nullifiers, and its proof system, [Ragu](https://github.com/tachyon-zcash/ragu), lets anyone merge many proofs into one. Our account of both comes from their public documentation.

A remarkable amount of this rests on one equation. Write $[x]G$ for a point $G$ of an elliptic curve, added to itself $x$ times. Tachyon assumes that $x$, the discrete logarithm, cannot be recovered from $[x]G$. Yet

```math
[x]G+[y]G=[x+y]G.
```

So anyone can add numbers that they cannot see. The sum is exact, and however many terms go into it, it is one more point of 32 bytes.

We can watch this equation at work in a single payment. Alice has a note worth 5. She pays Bob 3 and keeps 2 as change, and we ignore the fee. Her transaction is a *bundle* of three *actions*: one spends the old note, and two create the new ones. An observer cannot tell which action is which.

## The amounts balance

Each action carries a *Pedersen commitment* to its amount $v$. This is the point $[v]G+[r]H$, where $r$ is a random number that hides $v$, and $H$ is a second fixed point whose discrete logarithm nobody knows. Count the amounts of new notes as negative. Then a validator simply adds the three commitments, and the amounts cancel:

```math
\big([5]G+[r_1]H\big)+\big([-3]G+[r_2]H\big)+\big([-2]G+[r_3]H\big)=[r_1+r_2+r_3]H.
```

To show that they have canceled, Alice treats the sum as a public key, and signs the transaction with its secret, $r_1+r_2+r_3$. This is the *binding signature*. Had she tried to create notes worth 4 and 2, a multiple of $G$ would remain, and she could not sign.

Her zero-knowledge proof has to show that each commitment holds the amount of its own note, and that the amount is in range. But it never has to compute the sum. The actions can therefore be proved separately, even by different people.

## Alice approves

Alice keeps her secret key $sk$ on a small *device*, such as a hardware wallet, which is too weak to make such a proof. That work falls to a bigger computer, the *host*, which she does not trust with her money.

So the device must sign. But a signature under her public key $ak=[sk]G$ would mark every payment that she makes. The spend shows a *shifted* key instead, with a new random-looking $\alpha$ each time:

```math
rk=ak+[\alpha]G=[sk+\alpha]G.
```

The host uses the first form of $rk$. Knowing $ak$ and $\alpha$, it proves that $rk$ is a shift of the key that owns the note. The device uses the second, and signs with $sk+\alpha$. Everyone else sees a key that they have never seen before. Tachyon inherits this idea, like the binding signature, from Zcash's Sapling and Orchard protocols.

The signature sits beside the proof, and neither reads the other. So they can be made [in either order](goals.md#r6), and a payment proved ahead of time can leave as soon as Alice approves it.

The signature itself is a 64-byte Schnorr signature, which is light work for the device. It is also linear in the secret key, so several holders could share a key and sign together, as in [Komlo and Goldberg](https://eprint.iacr.org/2020/852)'s FROST.

## The note has not been spent

How can validators refuse a second spend if they have forgotten the first? Tachyon follows [Bowe and Miers](https://eprint.iacr.org/2025/2031), and moves the burden to the spender. The chain is divided into *epochs*, fixed runs of blocks, and a note has a different nullifier in each. Validators keep only the last two epochs, and refuse a nullifier that repeats there. For each past epoch of the note's life, Alice proves that its nullifier for that epoch never appeared.

She can hand this work to a *sync service*, which gets the old nullifiers but no key and no note. Here it matters that nullifiers change: the ones that the service sees do not tell it which one she will publish in a later epoch.

The proof now has to speak about large sets of *tachygrams*, the values that actions publish, such as nullifiers and note commitments. Tachyon writes a set as the polynomial that has its members as roots. The set $`\{2,3\}`$ becomes $(X-2)(X-3)$, and we see that 7 is absent because the polynomial's value there is 20, not 0. To join two sets is to multiply their polynomials, and to remove members is to divide.

Curves make the polynomial short. Take a fixed point $G_i$ for each coefficient $f_i$, and add up the points $[f_i]G_i$. The result is another Pedersen commitment, which fixes a set of thousands of values in 32 bytes. A proof can *open* it, which means showing the polynomial's value at one input. One opening tells whether a value is in the set.

## Strangers merge the proofs

Alice's bundle leaves her wallet with a *stamp*: her proof, together with a commitment to the values that it covers. A stranger who holds her stamp and Carol's can merge the two, with no help from either wallet. The stranger multiplies the polynomials for the two sets of values. Given a payment's own stamp, they can later divide to take that payment out again. The two proofs are joined by *folding*.

Here is the idea in its simplest case. Suppose that all that remains to check of Alice's proof is one opening: the polynomial $f$ under the commitment $C$ has $f(z)=a$. Carol's proof likewise comes down to $g(z)=b$, for the polynomial under $D$. Such checks are costly, so we put them off. We draw a random number $c$ and compute $C+[c]D$, which by our one equation is a commitment to $f+cg$. In place of the two claims we keep one, that this polynomial has the value $a+cb$ at $z$. If either claim was false, the new one is almost certainly false too.

The new claim has the same size and shape as the old ones, so it can be folded in its turn. Each merge also proves that the folding was done correctly, which means doing curve arithmetic inside a proof. Tachyon's two curves, Pallas and Vesta, are matched so that a proof over either can compute cheaply with the points of the other. Recursion in this style goes back to Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021).

Folding also hides. If $g$ is a random polynomial, then so is $f+cg$, whatever $f$ was. By folding in such masks, anyone who holds a proof and its polynomials can *rerandomize* it. The aim is a proof that [cannot be linked to the proofs that it came from](goals.md#r18), so that Alice's sync service does not recognize its own work in her payment.

Someone must settle the last claim, and for that they need the long polynomials themselves. These [take](code/shared/tachyon-sizes/tachyon_sizes.out) 34 MB in a wallet's proof, and 145 MB in one that merges payments. But an *inner-product argument*, a technique of [Bootle et al.](https://eprint.iacr.org/2016/263), opens a commitment with only logarithmically many points, and with no trusted setup. It turns those megabytes into a few kilobytes.

In the intended design, Alice sends her proof in this compressed form, and the stranger begins by verifying it inside a proof of their own. The merged proof is compressed in turn, into a *final proof* that goes into the block and is not merged again. In December 2026, [Alice's proof takes](conventions.md#tachyons-sizes) 6.2 kB and the final proof 17.7 kB. Among 910 merged payments, her share of the final proof is 20 bytes.

## Bob finds his money

Bob still has to learn of his note. In Sapling and Orchard, it is encrypted to him by Diffie–Hellman on a curve, and he finds it by trying to decrypt every payment on the chain.

Here the payment protocol that Tachyon's documentation sketches already does without curves. Bob gives each sender an address of their own. Alice's first payment to him carries a ciphertext of ML-KEM, the lattice standard for key exchange, which sets up a shared key. Her later payments carry short *tags* derived from that key. Both wallets remember the key, so Bob knows which tag comes next, and he fetches that payment from a server by private information retrieval.

## Seven jobs

Curves did seven jobs for Alice, and each has a chapter.

| What curves provide | What Tachyon gets from it | Chapter |
|-|-|-|
| Commitments that add | Balance is checked outside the proof | [2](02-commitments.md) |
| Keys that shift | Approvals are public, yet unlinkable | [3](03-keys.md) |
| Short, linear signatures | A small device can approve | [4](04-signing.md) |
| Short digests of sets, which proofs can open | Validators can forget | [5](05-sets.md) |
| Inner-product arguments | A block carries a short proof | [6](06-short-proofs.md) |
| Proofs that fold | Anyone can merge | [7](07-recursion.md) |
| Masks that fold in | Anyone can rerandomize | [8](08-zero-knowledge.md) |

On a large quantum computer, [Shor](https://arxiv.org/abs/quant-ph/9508027)'s algorithm would compute discrete logarithms. Tachyon asks that payments [stay private from later readers of the chain](goals.md#r19), and a Pedersen commitment hides its amount whatever the reader can compute. But the commitments would no longer bind, and signatures and proofs could be forged. So a post-quantum Tachyon needs another way to do all seven jobs. Its note commitments and nullifiers are hashes, and can keep their form.

## Doing the jobs without curves

It would be convenient to find another group in which the same equation holds, and change nothing else. But the quantum attack needs little more than that equation, as [Chapter 2](02-commitments.md) explains. So we ask instead what each job was for. The answers are in a list of [Tachyon's goals](goals.md), as we read them, against which we measure each replacement.

Alice, for example, has no need of a shifted key as such. She needs her device to approve each payment, her host to be unable to spend, and nothing on chain to identify her. An ordinary ML-DSA signature will serve, if it is [checked inside the proof](notes/signing/stock-mldsa-proof.md) and never shown. What she loses is the freedom to prove before she signs. A [shifted lattice key](notes/keys/list-rejection-signature.md) keeps that freedom, but with its signature it takes 2.9 kB per action, against 96 bytes on a curve. And the lattice key is good for at most two signatures per shift.

Again and again, a check that curves made in public goes inside the proof, and so the proof system ends up setting most of the prices. Tachyon's documentation itself names two ideas for a post-quantum upgrade: checking signatures inside the proof, and folding over lattices. [One of our designs](notes/systems/lattice-node-design.md) follows both. The Zcash community is working openly on the same questions. [The Post-Quantum Zcash book](https://github.com/zcash/pqzcash) defines Zoodles, a post-quantum variant of Tachyon with a proof system named Kishu. Shielded Labs' [Epoch](https://shieldedlabs.net/epoch-future-proof-cryptography-for-zcash/) aims to replace the parts of Zcash that a quantum computer would break.

## The scope of these notes

We study the jobs one at a time, and then put the parts together in [twelve experimental designs](11-designs.md) for a whole payment system. These start from an empty chain, so they explore what a post-quantum protocol could look like rather than how a running one would move to it. Most of our security proofs are for classical attackers, and [Chapter 12](12-quantum-proofs.md) extends some of them to quantum ones.

We work mostly with hashes and lattices, the two families behind NIST's first post-quantum standards (FIPS 203, 204 and 205), and barely touch code-based and multivariate schemes. We leave out isogeny-based schemes, whose security is less settled. SIDH fell to a classical attack by [Castryck and Decru](https://eprint.iacr.org/2022/975) in 2022, and the parameters that isogeny group actions need against [Kuperberg](https://arxiv.org/abs/quant-ph/0302112)'s quantum algorithm are still debated ([Peikert](https://eprint.iacr.org/2019/725); [Bonnetain and Schrottenloher](https://eprint.iacr.org/2018/537); [Bernstein, Lange, Martindale and Panny](https://eprint.iacr.org/2018/1059)).

We also add some goals of our own, because people restore backups and copy wallets. A device should keep nothing but its seed, which rules out the hash-based signatures that need a counter. And while Tachyon's wallet can already [recover from its seed](goals.md#r28), by a slower route, we ask that losing or copying a wallet's files [make no difference to how it behaves](goals.md#r39). If Bob may forget his shared keys, he cannot count on knowing the next tag, and the simple remedy is to go back to trying every payment. Even if the chain carries only ten payments per second, [that means reading](notes/systems/daily-reads.md) about 2 GB per day, against an estimated 10–18 MB for [wallets that rely on their files](notes/wallets/file-keeping-wallet.md). [Chapter 9](09-delivery.md) looks at both ways of finding payments. [Chapter 10](10-wallets.md) describes a wallet that needs no files and, in a prototype, wins most of the difference back. It costs some privacy, and it needs a change to the ledger.

---

[Contents](README.md#contents) · Next: [Commitments that add](02-commitments.md)
