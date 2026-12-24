# Appendix E. Charges and timings

This appendix supports [Chapter 6](../06-validation.md). Time is counted in Taproot signature checks, and a P-521 check takes $r$ of them. [`budget.py`](../scripts/validation/budget.py) computes the figures for any $r$.

A ratio to today's worst compares the time of signature checks alone, with 80,000 Taproot checks as 1. Two things come on top, today and under each rule here: the [hashing](#large-items) with which a script can fill its spare bytes, and the checks in older scripts, which [BIP 141](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki) and BIP 54 limit separately.

## Charges

A check is charged the sum of these amounts over its parts:

| Part | Worst time | Charge |
|-----|---:|----:|
| secp256k1 | 1 | 50 |
| P-521 | $r$ | $50r$ |
| SHRINCS, stateful | 2.0 to 4.0, by length | A fifth of its length |
| SHRINCS, stateless | 22 | A fifth of its length |

The SHRINCS rows follow from the [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md). It counts at most 0.483 SHA-256 compressions per signature byte, as does our SHRINCS verifier, and cites a benchmark that puts a BIP 340 check at 127 compressions. That is a charge of $50 \times 0.483 / 127 = 0.19$ per byte. A fifth is enough on any machine where a Taproot check takes at least 122 compressions, whatever the context string. Chapter 6's table uses the smallest stateful signature, which is the slowest of them for its length.

Every charge is at least 50 times the check's time, and the budgets of a block's inputs sum to at most its weight. So no mix of key types takes longer than 80,000 Taproot checks. Since our budget counts weight and not bytes, it also allows a discount for SHRINCS bytes, down to about a fifth. Hybrids then have less left for their other parts: at 1/4 WU per SHRINCS byte, a 3-of-3 of stateful SHRINCS + P-521 keys falls short by 66.

With the shared signatures of [Chapter 10](../10-shared-signatures.md), one input carries a *record* with the signature, and the others carry short *references* to it. Charge a reference 50 for its SHRINCS part. A record may then be verified without any input's budget having paid for it. It weighs at least 635 WU, so a block has at most 6,300 such verifications ([Appendix F](f-sharing.md#effects-on-the-rest-of-bitcoin)), which can add up to a fifth of today's worst, or 0.7 at a weight of 1/4.

Taproot's budget is the witness size plus 50, and ours is the input's weight. Here is the largest $r$ at which an honest input needs no padding, to be compared with Chapter 6's 7.4:

| Input | Taproot's budget | Our budget |
|-------|---:|---:|
| P-521, one key | 5.8 | 8.0 |
| P-521, 2-of-3 | 5.6 | 6.8 |
| P-521, 3-of-3 | 4.6 | 5.4 |
| P-521 + secp256k1, one key | 6.7 | 9.0 |
| Stateful SHRINCS + P-521, one key | 15.5 | 17.8 |

These trees have two leaves. A P-521 key in a tree of one leaf weighs 370 WU, just enough for $r = 7.4$.

Each further P-521 signer adds 202 bytes, so multisigs of every size pay for themselves if $r \le 4$. Above that, some must pad. The padding belongs where it is signed, so that a relay cannot enlarge it: in the script, or in the annex, which [BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki) foresees as the place to add weight.

## The time of a P-521 check

[instagibbs reports](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/98) 3.6 times Taproot's time per byte, as a very early figure. For signatures of 132 and 64 bytes, that is $r = 7.4$. [roconnor estimates](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/93) 4 times per byte or more, from the sizes of the curves, and [reardencode expects](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/135) an $r$ of about 7. [Poinsot's test](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/200) assumes ten times per byte, as a conservative upper bound.

[`verify_time.c`](../scripts/validation/verify_time.c) is a Schnorr verifier in plain C, tested on the [vectors](../scripts/schnorr/vectors.out) of Chapter 7. We timed it in turns with libsecp256k1 0.8.0, on one core of a shared virtual machine (a Xeon at 3.6 GHz), with GCC 13.3. Each time covers decoding, the challenge's hash and the check, and is the fastest of 123 rounds over 1,000 random signatures. The medians are 10 to 15% longer, and the last digit of $r$ moves with the machine's load.

| Method | Microseconds | $r$ |
|-------|---:|---:|
| Taproot check | 29 | 1 |
| 521-bit challenge | 205 | 7.0 |
| The same, with half-size scalars | 165 | 5.7 |
| The same, in batches of 1,000 | 69 | 2.4 |
| 256-bit challenge | 118 | 4.1 |

On that core a Taproot check takes as long as 174 compressions of a portable SHA-256, against the 127 above and [Kudinov and Nick's](https://eprint.iacr.org/2025/2203) 167.

The third row rescales the verification equation so that its multipliers are half as long, a method of Antipa et al. that [Pornin](https://eprint.iacr.org/2020/454) refined. This halves the number of doublings with no change to the signatures, at the cost of decoding and multiplying a second point. A 256-bit challenge halves them without that cost, but has to be in the rules from the start. It lets a forger guess the challenge with probability $2^{-256}$ per hash.

Schnorr suggested the short challenge, and [Blocki and Lee](https://eprint.iacr.org/2019/1105) prove it secure for many users, with a generic group and a random oracle. Their signatures carry the challenge, and ours carry the nonce's point, so that batches remain possible. Anyone can compute either form from the other, so they are equally hard to forge. A cosigner can find two messages that share a challenge in $2^{128}$ hashes, as in BIP 340 and as for the sighash itself. The nonce still needs the full width ([Chapter 7](../07-rules.md)).

Assembly is faster with no change to the signatures. [Note 000002](../../000002-fast-p521-p384/examples/schnorr/README.md#cost-of-verification) times a similar scheme, with a full-width challenge and half-size scalars. On Cascade Lake it [takes](../../000002-fast-p521-p384/bench/ablations/results/cascade-lake/schnorr.csv) 1,014,000 cycles in portable C and 672,000 in scalar assembly. AVX2 lowers the clock there and saves no time. A Taproot check takes 139,000 on another Cascade Lake machine ([Appendix J](j-measurements.md#timings)), so $r$ is 7.3 or 4.8. A charge must cover the slowest inputs, though. That code falls back to a complete path when it meets equal or opposite points, a route that a valid signature whose nonce equals its key always takes, and [the slowest inputs found](../../000002-fast-p521-p384/writeup/08-verification.md#worst-case-inputs) take more than twice as long. That would raise $r$ above 14 or 9. Neither covers a 2-of-3, and at 14 a block charged 370 a check takes about twice today's worst. Our verifier handles such points within each addition, and has no fallback.

Batching, which Poinsot suggests for ordinary blocks, saves the most in our table. A charge can count on it only if every node batches.

## Distinct checks in one input

With Poinsot's cache of valid signatures, an input makes fewer than 1,000 distinct checks, one for each signature that its witness can supply. That bound needs each signature to be valid for only one key and message. Taproot's Schnorr signatures and SHRINCS hash the key with the message, so a second use would take a birthday search, of over $2^{67}$ tries for a stateful SHRINCS signature and more for the others. The bound thus holds for all [five key types](../01-output.md#five-types-of-key-and-what-they-weigh), if P-521 keys use Schnorr signatures of the same form.

Poinsot also considers ECDSA, which does not hash the key, and shows that each check still needs an item from the witness. But checks can share items. A signature $(x, s)$ with nonce 1 is valid for the sighash $z$ and secret key $d$ whenever $s = z + xd$. A script can obtain many sighashes through `OP_CODESEPARATOR`, and take both keys and signatures from the witness. The spender then picks their own keys after seeing the sighashes.

Take eleven sighashes. For every five of them, make a key whose $xd$ is their sum. For every six, make a signature whose $s$ is their sum. Each signature is then valid under six keys, so 924 items give 2,772 distinct checks ([`cache.py`](../scripts/validation/cache.py)). That is nearly three times the bound, and not the most possible.

Shared signatures [escape the bound too](f-sharing.md#effects-on-the-rest-of-bitcoin). A limit of 1,000 checks covers both cases.

The cache and the limit bound one input, while the charge bounds the block. Poinsot's test scales Taproot's charge of 50 by the signature's size, to 103. Scaling it by time, at $r = 7.4$, gives 370. Here is the most time that P-521 checks can then take, with today's worst as 1:

| Rule | In one input | In a block |
|-------|---:|---:|
| A charge of 103 | 3.6 | 3.6 |
| The same, with the cache | 0.09 | 2.7 |
| The same, with the limit instead | 0.09 | 3.6 |
| A charge of 370 | 1 | 1 |
| The same, with the limit | 0.09 | 1 |

## Large items

The largest signature is a stateless three-part hybrid, at 5,974 bytes with its sighash type. Hashing it with RIPEMD-160 takes 94 compressions, against 9 for 520 bytes.

[`stack_time.cpp`](../scripts/validation/stack_time.cpp) times three patterns in a small interpreter. These are the seconds that each takes on the core above, where 80,000 Taproot checks take 2.3, against 3.6 on Appendix J's machine. Each is the fastest of 61 runs, scaled to a 4 MB script. The medians are up to 10% longer for hashing, which is OpenSSL's, and up to 45% longer for the rest.

| Pattern | 520-byte items | 5,974-byte items |
|-------|---:|---:|
| Hashing, as in Poinsot's block | 3.1 | 33 |
| Testing for zero, with `OP_IFDUP` | 0.6 | 7.2 |
| Copying | 0.2 | 2.8 |

[Chapter 6's rule for large items](../06-validation.md#making-room-for-large-signatures) removes the last column, provided that nodes move an item without copying its bytes. Its cap on an item's length bounds the harm if they do copy. That cap must fit the record of a shared signature, [about 14 kB](f-sharing.md#a-spare-leaf) with a full list, even if sharing is to come later, since a soft fork can raise it only for new leaves.

Without sharing, every signature in a PQC leaf is a large item, so under that rule each check there consumes a signature from the witness. Even with no budget, a block of such checks takes at most 0.7 of today's worst time. The slowest are the stateful hybrids, which stay within today's worst as long as a P-521 check takes at most 11 Taproot checks.

Another way is to keep the 520-byte limit, and split a signature across items. A signature would then be anywhere from two to twelve items, and a script could no longer move or measure it with one operation.

---

[Contents](../README.md#contents)
