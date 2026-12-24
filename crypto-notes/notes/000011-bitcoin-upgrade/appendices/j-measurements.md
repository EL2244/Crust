# Appendix J. Measurements and bounds

This appendix supports the comparison of [Chapter 15](../15-faest.md). It gives the timings, then the parameter search, then the security bounds. FAEST is [version 3](https://faest.info/faest-spec-v3.0.pdf), at NIST security category 1 and with randomized signing. Its fast and small sets are named 128f and 128s.

## Timings

Signing and verification times below are for optimized code. The last column is the time to verify a full block, 4 MB of signatures, in *portable* code, which uses no AES or vector instructions.

The custom rows are parameter sets from [our search](#the-search), with more compact one-time and few-time keys. SHRINCS's size includes a byte that identifies the mode. Of the other hash-based sizes in this appendix, only those held to [Faycal's stricter bar](#other-searches) include it.

| Stateless scheme | Bytes | Sign (ms) | Verify (ms) | Full block (s) |
|-------|--:|--:|---:|---:|
| SHRINCS, $2^{40}$ signatures | 5,777 | 81 | 0.16 | 0.6 |
| SLH-DSA's algorithms, $2^{20}$ | 4,144 | 70 | 0.07 | 0.4 |
| Custom hash-based, $2^{40}$ | 4,580 | 79 | 0.12 | 0.5 |
| Custom hash-based, $2^{20}$ | 3,100 | 76 | 0.11 | 0.8 |
| FAEST-128f | 5,170 | 0.8 | 0.45 | 2.6 |
| FAEST-128s | 4,066 | 4.0 | 2.9 | 25 |
| FAEST-EM-128f | 4,170 | 0.7 | 0.32 | 2.2 |
| FAEST-EM-128s | 3,466 | 2.7 | 1.9 | 18 |

The yardstick for the last column is a block of 80,000 Taproot signature checks, which exhausts today's budget of one check for every 50 bytes. With libsecp256k1 0.8.0, parsing a key and verifying a signature take 45 µs, or 3.6 seconds for the block at that rate ([`taproot.c`](../scripts/frontier/taproot.c)). Published figures are close. [SHRINCS's specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) cites a benchmark that puts one such check at 127 SHA-256 compressions, and [Kudinov and Nick's](https://eprint.iacr.org/2025/2203) benchmark puts it at 167. With our portable SHA-256, the block then takes 3.0 or 4.0 seconds. [Antoine Poinsot reports](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/200) about 3 seconds for a similar block.

Key generation is one AES call for FAEST. It takes about 300,000 hashes for stateless SHRINCS, and 600,000 for the 4,144-byte set ([`search.py`](../scripts/frontier/search.py)).

### How we measured

We timed 106 parameter sets, each on one core of an Intel Xeon Platinum 8259CL (Cascade Lake) running at 3.1 GHz, with GCC 13.3, and report minima ([`compare.py`](../scripts/frontier/compare.py)). A hash-based signature outlasts the machine's quiet spells, so each phase of its signing is charged at the fastest measured rate. Whole runs of the hash-based sets in the table took 4–6% longer on average. Both kinds of signer may search for a lucky hash, and a search is charged as the expected number of tries. No trees are stored between signatures.

Verification is worst-case. For SHRINCS that means the most chain steps that the checksum allows, or 2,792 compressions against 1,578 on average ([`search.py`](../scripts/frontier/search.py)). Even $2^{40}$ tries at each layer's digits would reach only 2,417. A typical SHRINCS signature verifies in 0.10 ms, against 0.16 at worst.

Our optimized hashing uses eight AVX2 lanes. With SHRINCS's constants it produces a signature that [our verifier in C](../scripts/vectors/README.md) accepts, and with the standard constants an SLH-DSA signature that OpenSSL 3.5 accepts. Given the randomizer and the message's first hash, it also passes NIST's vectors for SLH-DSA-SHA2-128s, which our Python code passes unaided ([`acvp.py`](../scripts/frontier/acvp.py)).

Our FAEST outputs signatures that agree in every byte with those of version 3.0.3 of the [reference code](https://github.com/faest-sign/faest-ref), on 1,012 cases over the four sets ([`reference.py`](../scripts/faest/reference.py)). It takes 1.1–1.5 times as many cycles to sign as the designers' optimized code does on an Intel Arrow Lake core, in Table 9.1 of the specification, and 1.0–1.2 times as many to verify ([`measure.py`](../scripts/faest/measure.py)). Corrupting each bit of the proof's secret inputs in turn, and signing honestly from there on a small tree, produced no accepted false statement ([`test.c`](../scripts/faest/test.c)).

### Other machines

The gap in verification time may be narrower elsewhere. [Jiao et al.](https://eprint.iacr.org/2026/1099) find version 2 of FAEST-EM-128f only 1.2 times slower to verify than the standard SLH-DSA-SHA2-128s. Our ratio for that pair, on typical signatures, is 2.3 ([`sensitivity.py`](../scripts/frontier/sensitivity.py)). On our machine no FAEST set verifies as fast as SHRINCS. Were FAEST twice as fast, a FAEST-EM set of about 3,800 bytes would.

[Note 000006](../../000006-faest/potluck/rust/docs/results.md#single-signer) benchmarks a Rust implementation of FAEST on an AMD Zen 4 core. There it verifies all four sets somewhat faster than ours does here.

Newer instructions help both sides. Our CPU lacks SHA instructions, which [Hanson et al.](https://eprint.iacr.org/2022/1726) use to speed up AVX2 code by 8–23%. It also lacks vector AES instructions, which would help FAEST. Enabling AVX-512 cuts verification time by 31% for hashing and 17% for FAEST ([`sensitivity.py`](../scripts/frontier/sensitivity.py)).

## The search

The custom hash-based sets make three changes to SLH-DSA:

- The one-time keys are WOTS+C, by [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), as in SHRINCS's stateful mode. In place of a checksum, the signer hashes the signed value with a counter until the digits have a fixed sum and any bits left over are zero, which lets the key have fewer chains.
- The few-time keys are PORS+FP, by [Abri and Katz](https://eprint.iacr.org/2025/2069). The signer searches for a digest whose secrets have heavily overlapping Merkle paths.
- The layers may have unequal heights, as in [Hülsing, Rausch and Buchmann](https://eprint.iacr.org/2017/966) for multi-tree XMSS and [Qin and Sun](https://eprint.iacr.org/2025/2236) for SPHINCS+.

For FAEST we varied the number of repetitions, and the two parameters by which the signer can work for a shorter signature: the bits of proof of work on the challenge, and the most tree nodes that may be sent to open the seeds. [Baum et al.](https://eprint.iacr.org/2024/490) added the proof of work and an improved commitment to the seeds to signatures of this kind, and explored the parameter space for their own schemes.

These are the smallest sizes that we found, in bytes, under approximate limits on the time for one signature ([`compare.py`](../scripts/frontier/compare.py)). The first row has SHRINCS's times, and the powers of two are the custom sets' signature limits.

| Sign (ms) | Verify (ms) | Custom, $2^{20}$ | Custom, $2^{30}$ | Custom, $2^{40}$ | Custom, $2^{64}$ | FAEST | FAEST-EM |
|--:|--:|---:|---:|---:|---:|---:|----:|
| 81 | 0.16 | 3,100 | 3,776 | 4,580 | 6,816 | none | none |
| 81 | 0.55 | 3,100 | 3,748 | 4,492 | 6,328 | 4,594 | 3,610 |
| 81 | 5.5 | 3,100 | 3,748 | 4,492 | 6,328 | 3,770 | 3,194 |
| 8.1 | 0.55 | 4,272 | 5,676 | 7,232 | 11,760 | 4,722 | 3,706 |
| 810 | 0.55 | 2,632 | 3,068 | 3,540 | 4,700 | 4,426 | 3,498 |

FAEST has no entry in the first row. About 0.1 ms of its verification does not depend on the seeds, and its batches of seeds cannot be very small. Each repetition needs its own irreducible polynomial, of degree $d$ for a batch of $2^d$ seeds, and few have low degree, so every set in our search has at least 1,600 seeds. No set in it that signs as fast as SHRINCS verifies in under 0.25 ms.

### Other searches

We follow the formats of [Kudinov and Nick](https://eprint.iacr.org/2025/2203), and their criterion: at the signature limit, a fresh digest names only revealed secrets with probability at most $2^{-128}$. Our hash counts for signing reproduce their seven PORS+FP rows, to the published precision ([`search.py`](../scripts/frontier/search.py)). For verification they are higher by $k - 1$, the number of nodes where the paths of $k$ revealed secrets join. The script's cost model also matches the calls that our code makes, within 0.1% for signing outside the searches and within one hash for verification. The count for eight lanes, which sets the search's limit on verification, is within ten calls. Their 4,480-byte set makes a different trade from our 4,580-byte one. It verifies in two-thirds of the time, and takes four times as long to sign.

[Faycal's search](https://delvingbitcoin.org/t/3454/4) sets a stricter bar. It holds that probability to SHRINCS's $2^{-130}$, and also matches SHRINCS's key generation, average verification and 99th-percentile signing. Keeping SLH-DSA's few-time keys, it reaches 3,607 bytes at $2^{20}$, and [5,131](https://delvingbitcoin.org/t/3454/1) at $2^{40}$ with a message filter. Keeping the one-time keys too, it reaches 4,001 at $2^{20}$. SLH-DSA's algorithms come to 4,241 under that bar. We match the 4,001 by allowing base-32 digits and unequal layers. Held to the same bar, our custom sets grow to about 3,300 and 5,000 bytes ([`reconcile.py`](../scripts/frontier/reconcile.py)).

### Using the smaller hash-based sets

A lower limit must be respected. After $2^{24}$ signatures in place of $2^{20}$, a fresh digest names only revealed secrets with probability $2^{-104}$ for the 4,144-byte set, and at most $2^{-113}$ for the 3,100-byte set ([`compare.py`](../scripts/frontier/compare.py)). These are means over keys, and a quantum search needs about the square root of the classical work. [Kölbl and Philipoom](https://eprint.iacr.org/2022/1725) and [Fluhrer and Dang](https://eprint.iacr.org/2024/018) show how this decline depends on the choice of parameters.

With a custom set, every signer must also take the least valid WOTS+C counter, as the stateful mode already requires. A one-time key in a layer signs the same root at every use, but another counter gives other digits, which amounts to signing twice.

Suppose that two wallets on one seed search for counters in different orders. After 14 signatures each, they share a top-layer key with probability 54%, and the median forgery then costs $2^{39}$ to $2^{42}$ hashes ([`wots_counter.py`](../scripts/frontier/wots_counter.py)).

## Security bounds

Each scheme's theorem bounds forgery by a sum of advantages against its primitives. To compare the theorems, we price an advantage at exhaustive search with $q$ queries: $q/2^{128}$, or $4q^2/2^{128}$ for a quantum attacker. The [almost-injectivity](#assumptions) that FAEST-EM assumes is priced at collision search, as in the specification's Remark 10.14, and the theorems' statistical terms are kept as printed.

Each entry is $\log_2 q$ where the bound reaches 1, classical / quantum ([`bounds.py`](../scripts/bounds/bounds.py)). The entries measure proofs, and are not attack costs. They ignore the reductions' own work, and the last column is a union bound over the keys.

| Scheme | $2^{20}$ signatures | $2^{40}$ signatures | $2^{27}$ keys, 256 signatures each |
|----|---:|---:|-----:|
| Stateless SHRINCS | 123 / 61 | 123 / 61 | 96 / 47 |
| FAEST-128s | 99 / 38 | 79 / 18 | 84 / 23 |
| FAEST-EM-128s | 84 / 38 | 79 / 18 | 75 / 23 |

The SHRINCS row is Theorem 4.3 of [Kudinov's analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972), which is [Hülsing and Kudinov's](https://eprint.iacr.org/2022/346) bound for SPHINCS+. Kudinov prices the same terms more cautiously, at upper bounds for ideal functions, and gets 122.2 / 58.5 for the stateless mode. At those prices the last column is 95 / 32. Our script drops the small constants that the analysis adds to $q$, and reproduces its Table 5.

Hülsing and Kudinov's reduction builds the whole key, over $2^{62}$ hashes, by classical requests to its challengers. Charged as classical calls, these change no entry. Counted among the $q$ quantum queries, they would leave no quantum entry. For ideal functions and deterministic signing, [Appendix G](g-many-keys.md) needs no such convention, avoids the union bound, and gives 127.0 / 61.7 in all three columns.

The FAEST rows come from Theorems 10.42 and 10.53 of its specification, with Theorem 10.30 and Corollary 10.54. The repairs to those proofs in [Appendix L](l-faest-proof.md#consequences-for-the-proof) change no entry. A collision term in Theorem 10.30 caps the classical EM bound at 84. If the count includes the AES calls that simulate the signer, the quantum bound for FAEST-128s exceeds 1 past $2^{33}$ signatures, and the rest of its row is unaffected. Table 7 of [note 000006's proof paper](../../000006-faest/faest-v3-security/paper.pdf) evaluates the same theorems for each of the twelve parameter sets. Because it puts quantum search at $q^2/2^{128}$, its quantum entries for many signatures are one bit higher.

### Tightening FAEST's bounds

The specification's classical proof replaces each hidden seed by a random one in a separate step, and likewise each output of $H_3$, the hash that derives the signer's randomness. This loses a factor of 370–470 per signature. The specification's quantum entries are set by one step, Lemma 10.52, which takes the square root of an advantage. Cloudflare Research's [vole-mole](https://github.com/cloudflareresearch/vole-mole) project notes both losses in the quantum proof. It avoids that lemma in its own proof of zero knowledge, and observes that a multi-key assumption on AES would remove the other loss.

[Note 000006's proof paper](../../000006-faest/faest-v3-security/paper.pdf) sidesteps the square root, and its item I8 does the same for the specification's own proof at this level, with Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361). With the repairs, that lifts the quantum entries for FAEST-128s to 48.7, 38.5 and 40.7. To escape the other loss, the paper assumes that AES is secure under many keys simultaneously, akin to the multi-target assumptions in SHRINCS's theorem. It replaces an entire level of the tree of seeds in a single step, as [Bui et al.](https://eprint.iacr.org/2024/252) do, and models $H_3$ as a random oracle. It also shows that a natural class of classical proofs cannot do without the assumption on AES.

Here are its Corollary 4.11 and Theorem 7.2 for FAEST-128s, with randomized signing. The other three sets differ by at most half a bit.

| Assumption on AES in the tree of seeds | $2^{20}$ signatures | $2^{40}$ signatures | $2^{27}$ keys, 256 signatures each |
|----|---:|---:|-----:|
| Secure under one key | 100 / 48 | 80 / 38 | 85 / 40 |
| Secure under many keys | 122 / 54 | 122 / 49 | 95 / 41 |
| The same, if no message is signed twice | 122 / 55 | 122 / 55 | 95 / 41 |

If further AES blocks are assumed to pin down the key, its Remark 7.9 raises the last row's 55 at $2^{40}$ signatures to 57 ([`quantum.py`](../scripts/naest/quantum.py)). Assuming instead that the hidden part of a whole tree is pseudorandom, its assumption A2\*, gives 123, 123 and 96 classical bits.

Deterministic signing as specified keeps the classical entries. The specification's quantum theorem does not cover it, and Theorem 7.2 gives it 32, 21 and 27 quantum bits in the first row, and 36, 36 and 27 in the others. A signer that takes its randomness from a stored 128-bit secret, uniform and independent of the key, gets the last row even if messages repeat, by its Theorem 7.10. So does a signer that derives both the secret and the key, with the same distributions, from one uniform 128-bit seed, by a random oracle used for nothing else, with one more term, $8q^2/2^{128}$, which changes no entry. In all these modes the randomness repeats, so the signer must take the least working counter and keep the key to one set ([Chapter 17](../17-faest-pitfalls.md#a-deterministic-signer-must-take-the-least-counter)).

The entries follow that paper's prices, which are more cautious than the ones above. Each hash function may be queried $q$ times, the AES calls made by the reductions are counted, and each advantage against AES takes its value for an ideal cipher. In the last two rows, the quantum entries also assume that one field of a signature is hard to guess, at the value that the paper proves for an ideal cipher. The paper's tables for Theorem 7.2 stop where the bound reaches $1/2$, which is up to half a bit lower, and round down.

The quantum entries count the calls that simulate the signer as classical ones, in a budget apart from the $q$ quantum ones. After $2^{40}$ signatures FAEST-128s has $2^{58}$ such calls, and counted as quantum they would leave no quantum entry in that column. In the classical bound of the last two rows they add about $2^{-64}$, however small $q$ is.

The quantum entries also leave uncharged the reductions' table lookups, their own random oracles and their runs of the prover. Free lookups presuppose classical memory readable in superposition, without which the paper's figures from $2^{32}$ signatures up do not hold. Charging each test of a key as $2^{10}$ evaluations of the one-way function, an assumed factor, brings the quantum entries of the middle column to 38, 44 and 46, and those of the other two to 46 and 32.

### Assumptions

Changing only constants keeps either scheme's proof. Every FAEST set in our search meets the side conditions of both proofs, and after $2^{40}$ signatures its bounds lie within half a bit of FAEST-128s's. The custom sets change more, and [Appendix G](g-many-keys.md#the-figures) gives bounds for the 4,580-byte and 3,100-byte ones: 127.0 / 61.7 and 122.9 / 60.2, over $2^{27}$ keys.

The specification assumes the Even–Mansour function in FAEST-EM to be pseudorandom, and the classical bound of note 000006 assumes it to be one-way. The specification and note 000006's quantum bound need a pseudorandom public key for FAEST too, over the three quarters of AES keys that the scheme allows. At this level the known reductions to the security of AES under one key are loose (note 000006's item I10). The assumption's value for an ideal cipher is a heuristic, since the reductions evaluate the AES circuit, and it makes up about half of the quantum bound in the last row above.

For FAEST-EM the specification also assumes *almost-injectivity* of the commitments to the seeds (Definition 10.13), a strengthening of a collision assumption on AES that the designers call "slightly non-standard". It is not efficiently falsifiable. Note 000006 uses a weaker form, with a hashed IV. The specification conjectures strong unforgeability. Note 000006 proves it from one more assumption, about second preimages in the tree of seeds, for a verifier that rejects strings of the wrong length.

---

[Contents](../README.md#contents)
