# 11. How SHRINCS works

Every post-quantum (PQC) leaf of the [proposed output type](01-output.md#terms) rests on [SHRINCS](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md), which the proposal calls its cornerstone. This chapter explains the scheme, and the next three examine its security, its signers and its verifiers.

SHRINCS is specified by conduition, Ethan Heilman, Mikhail Kudinov, Oleksandr Kurbatov, Jonas Nick and remix7531, and grew from [a design by Nick and Kudinov](https://delvingbitcoin.org/t/2158/1). It joins two ways of signing under one public key: a small signature for a signer who keeps state, and a large one for a signer who does not. We follow version 0.2.0 of their specification.

## A key that must sign only once

SHRINCS is made of *one-time keys*. Here is a small one. Take two secrets and hash each four times, making two chains with links numbered 0 to 4. Publish the last link of each. A message is a pair of digits that sum to 4. To sign (1, 3), reveal link 1 of the first chain and link 3 of the second.

Anyone can hash a revealed link forward, and so raise a digit. But the sum is fixed, so the other digit would have to fall, and that means hashing backward. One signature is safe.

Now sign (3, 1) with the same key. Link 1 of both chains is out, and anyone can sign (2, 2).

![Two hash chains, drawn three times. Signing (1, 3) and then (3, 1) reveals link 1 of both, from which anyone can compute link 2 of both.](figures/one-time-key.svg)

At full size, such a key has a hash chain for each digit of the value that it signs, and the digit says which link to reveal. These are Winternitz keys, and a fixed digit sum or a checksum stops a forger from hashing the links forward. The stateless mode uses a checksum. The stateful mode uses a fixed sum, which [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) trace to Bos and Chaum and, for longer chains, to Vaudenay. It reaches that sum as [WOTS+C](https://eprint.iacr.org/2022/778) does, by hashing the value with a counter until the sum is right.

A message is never signed directly. The signer chooses a *randomizer*, which goes in the signature, and hashes it with the message to get a short *digest*.

## The stateful mode

The simple way to sign many digests is to put many one-time keys in a Merkle tree, publish the root, and use the keys in turn. A signature holds one key's revealed links and its path to the root. This takes 548 bytes for a key just below the root, where a tree has room for only two, and 16 or 17 more for each level further down. An unbalanced tree, with one key at each level, makes the first signatures short and holds at most 256 keys. A balanced tree of $2^{20}$ keys signs in 854 bytes.

The signer must remember which keys it has used. That count is its *state*. A wallet restored from an old copy of its data has the wrong count, and would use a key twice. So would two devices that hold one key and count separately, or a signer that releases a signature and fails before it has stored the new count.

## The stateless mode

A signer with no state lets the digest pick a key at random, from a vast supply. Now and then the same key comes up again, so these are *few-time keys* (FORS), which tolerate that. A few-time key has many thousands of secrets, and a signature reveals the ten that the digest names. A forger needs a digest whose ten secrets have all been revealed already. This stays out of reach up to the *signature limit*, $2^{40}$ signatures under one public key.

The supply is too large to compute a Merkle root over. So the signer publishes the root of one small tree, of 512 one-time keys. Each of these signs the root of another such tree, and so on for five *layers*. The bottom layer signs the few-time keys. The signer derives any tree from its secret seed when a signature needs it.

![A public key holds two roots. Under the stateful root is one tree, whose next unused one-time key signs the digest. Under the stateless root are five layers of trees. A one-time key in each signs the root below, down to a few-time key that signs the digest.](figures/two-modes.svg)

A one-time key in the top layer takes part in many signatures. That is safe because the tree below it never changes, so it signs the same root every time.

A stateless signature carries this whole descent, in 5,777 bytes. Its algorithms are those of [SLH-DSA](https://doi.org/10.6028/NIST.FIPS.205), the standardized form of SPHINCS+. Only the parameters differ, so existing code and analysis can be adapted.

The public key holds the roots of both modes, and a *public seed* that goes into every hash that a verifier computes. Each mode signs the message together with the other mode's root. A verifier accepts a signature from either mode.

---

[Contents](README.md#contents) · Next: [The security of SHRINCS](12-security.md)
