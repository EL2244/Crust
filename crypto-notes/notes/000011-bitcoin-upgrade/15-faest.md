# 15. SHRINCS and FAEST compared

In SHRINCS's stateless mode, most of a spend's weight is the 5,777-byte signature. The authors of the [proposed output type](01-output.md#terms) [expect](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) that other schemes may be added later. [nazirk suggests](https://delvingbitcoin.org/t/3139/1) building on [FAEST](https://faest.info/faest-spec-v3.0.pdf), by Baum et al., a third-round candidate in NIST's process for additional signatures. This chapter measures what that would gain and what it would cost.

FAEST's idea is attractively direct. The secret key is an AES key, and the public key is a block and its encryption. A signature is a zero-knowledge proof, bound to the message, that the signer knows a key that takes the one to the other. There are no one-time keys, and nothing to count.

At the 128-bit level, version 3 of FAEST has a *fast* parameter set and a *small* one. Each also has a shorter *EM* (Even–Mansour) form. There the AES key is public, the secret is a block, and the signer publishes that block XORed with its encryption.

## Side by side

We implemented both schemes and timed them on one machine ([`compare.py`](scripts/frontier/compare.py)). SHRINCS's verification time depends on the signature, and we give its upper bound, since that is what a node must be able to bear. FAEST's hardly varies.

| Scheme | Bytes | Sign (ms) | Verify (ms) |
|------|--:|--:|--:|
| SHRINCS, stateless | 5,777 | 81 | 0.16 |
| FAEST, fast | 5,170 | 0.8 | 0.45 |
| FAEST-EM, fast | 4,170 | 0.7 | 0.32 |
| FAEST, small | 4,066 | 4.0 | 2.9 |
| FAEST-EM, small | 3,466 | 2.7 | 1.9 |

The fast sets are 11% and 28% smaller than SHRINCS and sign about 100 times faster. They verify two to three times slower than SHRINCS's worst case, and 3.1 to 4.3 times slower than its typical one ([`sensitivity.py`](scripts/frontier/sensitivity.py)).

Is that too slow for Bitcoin? Fill a block with signatures, and verify it on one core without AES or vector instructions. This widens the gap, because FAEST gains more from those instructions and more of its signatures fit. SHRINCS takes 0.6 seconds, FAEST's fast sets up to 2.6, and its small sets 18 and 25 ([Appendix J](appendices/j-measurements.md#timings)).

We measure 3.6 seconds for the worst such block of today's Taproot signatures ([`taproot.c`](scripts/frontier/taproot.c)). So the fast sets stay within today's worst case, if a script is charged for each check as much as the signature weighs. [BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki) charges only 50 bytes a check, so a large signature could be checked many times over. An opcode for the new signatures needs [a separate charge](06-validation.md#paying-for-checks).

The SHRINCS specification points out that its low cost per byte leaves room for giving signature bytes a lower weight, so that more would fit in a block. FAEST would leave little room for that.

## Who pays for a smaller signature

[Jonas Nick points out](https://delvingbitcoin.org/t/3139/4) that sizes alone can mislead, because size can be traded for time. Both families can make that trade, but they send the bill to different people.

A hash-based signature shrinks when its trees are taller, so that fewer layers are needed. Adding a level to a tree doubles the work of the signer, who builds all of it. The verifier follows one path, and does one more hash.

A FAEST proof is made of repetitions. In each, the signer commits to a batch of random seeds, and a challenge picks one that stays closed while the rest are opened. Larger batches make the challenge harder to guess, so fewer repetitions are needed and the signature shrinks. But the verifier must process every opened seed. Going from the fast set to the small one cuts 17 repetitions to 11, and takes ten times as many seeds.

To see how far each trade goes, we searched both families' parameters. On the hash side we allowed *custom* sets, which swap SLH-DSA's one-time and few-time keys for more compact published ones, following [Kudinov and Nick](https://eprint.iacr.org/2025/2203).

![Two plots of signature size. As signing time grows, hash-based signatures fall steeply, while FAEST stays nearly flat. As verification time grows, hash-based signatures soon level off, while FAEST keeps falling. No FAEST set verifies as fast as SHRINCS.](figures/frontier.svg)

Start both families from limits that both can meet: 81 ms to sign and 0.55 ms to verify, at SHRINCS's signature limit. Give the signer ten times as long, and the hash-based signature shrinks by about 20%, but FAEST's by only 3–4%. Give the verifier ten times as long instead, and FAEST's shrinks by 12–18%, but the hash-based one not at all.

## Hashing can close the gap in size

Part of a stateless signature's bulk pays for its limit of $2^{40}$ signatures per key. A million, or $2^{20}$, would do for a key that signs rarely, as [moonsettler argues](https://delvingbitcoin.org/t/3454/3). [Kölbl and Philipoom](https://eprint.iacr.org/2022/1725) and [Fluhrer and Dang](https://eprint.iacr.org/2024/018) have mapped what a lower limit saves with SLH-DSA's algorithms, and [Kudinov and Nick](https://eprint.iacr.org/2025/2203) and [Faycal](https://delvingbitcoin.org/t/3454/4) have done so for Bitcoin. These are the smallest sets that we found that sign and verify at least as fast as SHRINCS ([`search.py`](scripts/frontier/search.py)):

| Signature limit | SLH-DSA's algorithms (bytes) | Custom (bytes) |
|---|-----:|---:|
| $2^{40}$ | 5,777 | 4,580 |
| $2^{20}$ | 4,144 | 3,100 |

So at a million signatures, SLH-DSA's own algorithms match the size of fast FAEST-EM, and they verify in 0.07 ms against its 0.32.

In these sets at their limits, a fresh digest names only revealed secrets with probability at most $2^{-128}$, where SHRINCS has $2^{-130}$. Held to SHRINCS's margin, and also to its key generation, average verification and 99th-percentile signing, the custom sets grow to about 5,000 and 3,300 bytes, and the 4,144-byte set to 4,241 ([Appendix J](appendices/j-measurements.md#other-searches)).

SHRINCS's authors had reasons to stay at 5,777. Off-chain protocols sign often, hostile requests could exhaust a lower limit, and offering a choice of parameter sets invites misuse and makes wallets easier to tell apart. A custom set also loses SLH-DSA's code and analysis. The proof of [Chapter 12](12-security.md) covers ours, whose one-time keys try counters until a digest fits, if the signer is deterministic and always takes [the least valid counter](appendices/j-measurements.md#using-the-smaller-hash-based-sets). Over $2^{27}$ keys the proof then credits the 4,580-byte set with SHRINCS's 127 classical bits and the 3,100-byte set with 123.

Newer constructions go further than ours. [Nick](https://delvingbitcoin.org/t/3139/4) reports 3,300 bytes at about 1.3 times SHRINCS's costs. [Faycal](https://delvingbitcoin.org/t/3454/1) projects 3,300 to 3,600 at the full limit and SHRINCS's costs, and notes that their security in this setting is unproven. The same post reports entries of 2,803 bytes to the SHRINCS+ challenge, a contest for smaller designs, with machine-checked classical bounds and a larger budget for signing.

## What each relies on

SHRINCS needs only SHA-256, which Bitcoin already uses. FAEST would bring AES, Keccak and a proof system into consensus, and its EM forms make [two further assumptions](appendices/j-measurements.md#assumptions) about AES.

The security theorem in FAEST's specification also weakens with each signature that a key makes. We evaluated it beside [Hülsing and Kudinov's](https://eprint.iacr.org/2022/346) reduction, as [Kudinov's analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972) states it for stateless SHRINCS, supposing that no primitive can be broken faster than by brute force ([`bounds.py`](scripts/bounds/bounds.py)). A bound gives $b$ bits if it reaches 1 at $2^b$ queries. After $2^{40}$ signatures, FAEST's theorem gives 79 classical bits and SHRINCS's gives 123.

That loss has two sources. The proof replaces each hidden seed, which serves as an AES key, and each signature's randomness in a step of its own. Removing the first kind of step alone gives 87 bits, and removing the second alone leaves 79. Our proof for FAEST in [note 000006](../000006-faest/README.md#multi-key-security-of-aes) removes both. It assumes AES secure under many keys at once, much as the proof of SHRINCS does for SHA-256 with many targets, and it treats the hash behind the signer's randomness as a random oracle. The bound it proves credits FAEST with 122 bits.

Against quantum attackers, SHRINCS's theorem gives 61 bits, or 58.5 by Kudinov's more cautious reckoning. The one in FAEST's specification gives 18, falling to nothing once the work of simulating $2^{40}$ signatures is counted. That quantum theorem does not cover deterministic signing as specified. Note 000006's theorem gives these quantum bits after $2^{40}$ signatures ([Appendix J](appendices/j-measurements.md#tightening-faests-bounds)):

| Signing | The specification's assumptions about AES | Stronger assumptions |
|----|---:|---:|
| Randomized | 38 | 49 |
| Deterministic, as specified | 21 | 36 |

The stronger assumptions are that AES is secure under many keys and that one field of a signature is hard to guess. The 49 rises to 55 if no message is signed twice, or if the signer takes its randomness from a stored secret independent of the key, and to 57 if further AES blocks are assumed to pin down the key.

These figures are the bounds stated in that note's paper and depend on every one of its counting conventions. The reductions get memory that can be read in superposition, random oracles of their own and runs of the prover for free, and work done by the signer counts as classical. Assuming a charge only for the prover lowers 49 and 55 to 44 and 46. After $2^{64}$ signatures, the bounds that the note [proves in Lean](../000006-faest/README.md#quantum-bounds) are two or three bits below the paper's. SHRINCS's 61 and 58.5 also count the signer's work as classical, since the reduction builds the whole key, over $2^{62}$ hashes. The 61.7 of [Chapter 12](12-security.md), for ideal hash functions, needs no such convention.

## Which suits which key

Making a hash-based signature much smaller need only slow its signer, while doing the same to a FAEST signature slows every node. So for a key that signs rarely, hashing is the better fit of the two. It can be as small, it verifies faster, and its slow signing matters little.

FAEST's advantages matter most for keys that sign often. It can sign in under a millisecond, and its proof can be extended so that others can derive a wallet's addresses, as [Chapter 16](16-naest.md) shows. Note 000006 adds [threshold signing](../000006-faest/README.md#potluck) for a changed form of it, and a restricted adaptor signature and commitments to scripts [under its unchanged verifier](../000006-faest/README.md#analogues-of-schnorr-constructions). It is also young, and still improving. Version 3, of September 2026, changed the proof system and made signatures smaller.

[Appendix J](appendices/j-measurements.md) has the full measurements, how much they depend on our machine, and the security bounds.

---

[Contents](README.md#contents) · Next: [Watch-only and stealth addresses](16-naest.md)
