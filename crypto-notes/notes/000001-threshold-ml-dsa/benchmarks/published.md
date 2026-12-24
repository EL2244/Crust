# Published figures

Listed below are the figures that these notes draw from published work, together with the setting of each and the place in the source where it appears. Papers differ in how they count costs, and the rows follow the conventions below:

- Some papers report the cost of one attempt, others the cost of a finished signature.
- Some do not count preprocessing.
- For most MPC protocols the count is of point-to-point messages; in our rows it is of messages sent to one coordinator.
- Byte figures give what one party sends, in decimal units, unless the row notes a different basis.
- DOTT, Alkadri et al., DualMS, DualMS 2.0, MuSig-L, Squirrel, Chipmunk, Lemur and Lemur+ state sizes in KB, and we interpret a KB as 1,024 bytes. Their rows reproduce the printed numbers unconverted: in decimal units the sizes are 2.4% higher.
- The rows for Quorus give its MB figures as printed. As we interpret Tables 3 and 7 of Quorus, an MB there is 1,024 KB of 1,024 bytes, and converted to decimal units the sizes are 4.9% higher.
- The Mark column says where each value comes from. A *cited* value is quoted from the source. A *computed* value results from our arithmetic on published figures, and the remark sets out that arithmetic. An *estimated* value is an estimate stated in the source, and the remark describes it.

Schemes for the stock verifier output a standard signature, 3,309 B at ML-DSA-65 (FIPS 204, Table 2), and the verifier checks that many bytes. The tables in the sections on local rejection, MPC and homomorphic encryption do not list this figure again.

## Classical threshold and aggregate signatures

<a id="frost"></a>**[FROST](https://eprint.iacr.org/2020/852)** ([reference](../references.md#frost))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 32 B | 2 of 3; 3 of 5; 7 of 10; 17 of 25; 67 of 100, Ed25519 | computed | one 32-byte scalar; identifiers and framing aside; RFC 9591, 5.2 and 6.1 |
| bytes offline | 64 B | 2 of 3; 3 of 5; 7 of 10; 17 of 25; 67 of 100, Ed25519 | computed | two 32-byte commitments; RFC 9591, 5.1 and 6.1 |
| bytes, online and offline | 96 B | 2 of 3; 3 of 5; 7 of 10; 17 of 25; 67 of 100, Ed25519 | computed | 64 + 32; RFC 9591, 5.1, 5.2 and 6.1 |
| rounds online | 1 | Ed25519 | cited | with round one as preprocessing; RFC 9591 specifies two rounds; ePrint 2020/852, abstract |
| rounds offline | 1 | Ed25519 | cited | ePrint 2020/852, abstract |
| chance of success | 1 | Ed25519 | cited | valid shares give a valid signature; RFC 9591, 5.3 |
| time of a party | 0.2 ms | 2 of 3, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | computed | round one 0.08 ms plus round two 0.12 ms; the aggregate times in the text identify the table's suite; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of a party | 0.47 ms | 7 of 10, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | computed | round one 0.08 ms plus round two 0.39 ms; the aggregate times in the text identify the table's suite; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of a party | 3.72 ms | 67 of 100, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | computed | round one 0.08 ms plus round two 3.64 ms; the aggregate times in the text identify the table's suite; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of a party | 37 ms | 667 of 1000, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | computed | round one 0.08 ms plus round two 36.92 ms; the aggregate times in the text identify the table's suite; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of the coordinator or prover | 0.22 ms | 2 of 3, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | cited | aggregation with one check of the result; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of the coordinator or prover | 0.45 ms | 7 of 10, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | cited | aggregation with one check of the result; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of the coordinator or prover | 3.28 ms | 67 of 100, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | cited | aggregation with one check of the result; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| time of the coordinator or prover | 31.9 ms | 667 of 1000, Ed25519, AMD Ryzen 9 5900X, Rust 1.66 | cited | aggregation with one check of the result; Zcash Foundation, FROST Performance (C. Gouvêa), first table |
| storage | 32 B | Ed25519 | computed | the secret share; public group data add 32(N + 1) bytes; RFC 9591, 5 and 6.1 |
| signature | 64 B | Ed25519 | computed | 32 + 32; RFC 9591, 6.1 and Appendix A |
| public key | 32 B | Ed25519 | cited | RFC 9591, 6.1 |
| bytes received | 1,632 B | 17 of 25, Ed25519 | computed | the list of 17 identifiers and commitment pairs, 96 bytes each in the encoding that the RFC hashes; with two-byte identifiers and a 32-byte message, as our benchmark sends them, 17 × 66 + 32 = 1,154; RFC 9591, 4.3 |

<a id="bls-threshold"></a>**[threshold BLS](https://eprint.iacr.org/2002/118)** ([reference](../references.md#bls-threshold))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 48 B | 2 of 3; 3 of 5; 7 of 10; 17 of 25; 67 of 100, BLS12-381, short signatures | cited | one partial signature; 96 bytes with short keys; draft-irtf-cfrg-bls-signature-05, 1.1 |
| rounds online | 1 | BLS12-381, short signatures | cited | one partial signature from each signer, with no interaction among them; ePrint 2002/118, 1.1 |
| time of a party | 0.81 ms | BLS12-381, short keys, 8 virtual cores at 2.5 GHz, Go | cited | ePrint 2023/1553, Table 1 (Boldyreva-I) |
| time of the coordinator or prover | 74 ms | $`T = 65`$, BLS12-381, short keys, 8 virtual cores at 2.5 GHz, Go | cited | aggregation with the shares checked, at the paper's t = 64, where t + 1 shares combine; ePrint 2023/1553, Table 1 (Boldyreva-I) |
| signature | 48 B | BLS12-381, short signatures | cited | draft-irtf-cfrg-bls-signature-05, 1.1 |
| public key | 96 B | BLS12-381, short signatures | cited | draft-irtf-cfrg-bls-signature-05, 1.1 |
| certificate | 96 B | vote and seed | cited | 48 without the seed |
| vote | 96 B | vote and seed | cited | 48 without the seed |

<a id="bls-aggregate"></a>**[BLS aggregation](https://doi.org/10.1007/3-540-39200-9_26)** ([reference](../references.md#bls-aggregate))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| time of a party | 0.37 ms | BLS12-381, a typical laptop | cited | draft-irtf-cfrg-bls-signature-05, 1.1 |
| time to verify | 2.7 ms | $`N = 1`$, BLS12-381, a typical laptop | cited | draft-irtf-cfrg-bls-signature-05, 1.1 |
| signature | 96 B | BLS12-381, short keys | cited | plus a bitmap of N/8 bytes; draft-irtf-cfrg-bls-signature-05, 1.1 |
| public key | 48 B | BLS12-381, short keys | cited | for each signer; draft-irtf-cfrg-bls-signature-05, 1.1 |

<a id="chilldkg"></a>**[ChillDKG](https://github.com/BlockstreamResearch/bip-frost-dkg)** ([reference](../references.md#chilldkg))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds, key generation | 2 | secp256k1 | computed | two messages from each party, and a last message from the coordinator; draft, figure of the message flow |

<a id="roast"></a>**[ROAST](https://eprint.iacr.org/2022/550)** ([reference](../references.md#roast))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 9 | 17 of 25, worst | computed | N - T + 1 sessions of one round trip; the paper counts 2(N - T) + 3 one-way rounds with the first preprocessing step; ePrint 2022/550, Theorem 4.3 and Section 4.3 |
| rounds online | 1 | 17 of 25, nobody disrupts | computed | one session; ePrint 2022/550, 4.3 |

<a id="arctic"></a>**[Arctic](https://eprint.iacr.org/2024/466)** ([reference](../references.md#arctic))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 97 B | 256-bit group | cited | Arctic, Table 1 |
| time of a party | 1 ms | 5 of 10 | cited | under 1 ms for any group of up to 10 with 2T - 1 signers; Arctic, 1 |
| time of a party | 100 ms | 10 of 20 | cited | under 100 ms for any group of up to 20 with 2T - 1 signers; Arctic, 1 |
| time of a party | 1 s | 11 of 25, one core | cited | the paper's t = 11 (T - 1 = 10 corrupt); a signing set of 25; Arctic, 1 |

<a id="das-ren"></a>**[Das and Ren](https://eprint.iacr.org/2023/1553)** ([reference](../references.md#das-ren))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 224 B | BLS12-381, short keys | cited | a partial signature with its proof; Table 1 |
| time of a party | 3.92 ms | BLS12-381, short keys, 8 virtual cores at 2.5 GHz, Go | cited | partial signing; Table 1 |
| time of the coordinator or prover | 150 ms | $`T = 65`$, BLS12-381, short keys, 8 virtual cores at 2.5 GHz, Go | cited | aggregation at the paper's t = 64, shares checked; Table 1 |

<a id="gs23"></a>**[Groth and Shoup](https://eprint.iacr.org/2023/1175)** ([reference](../references.md#gs23))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 1,056 B | 256-bit group | computed | 24 scalars and 9 points of 32 bytes each (1,065 with 33-byte compressed points); the paper counts 2λ bits a point (section 8.1), so 42λ = 10,752 bits (1,344 B), which it gives as roughly 10,000 bits; ePrint 2023/1175, 1 |

<a id="musig-dn"></a>**[MuSig-DN](https://eprint.iacr.org/2020/1057)** ([reference](../references.md#musig-dn))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 1,189 B | 256-bit group | cited | as printed in Arctic, Table 1 |
| time of a party | 943 ms | secp256k1 | cited | to make the proof on the nonce; checking one takes 61 ms; section 1 |

## Stock verifier: local rejection

<a id="mithril"></a>**[Mithril](https://eprint.iacr.org/2026/013)** ([reference](../references.md#mithril))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 76.2 kB | 2 of 3, ML-DSA-65 | computed | 5 attempts of 4,416 B for w and 3,200 B for z, times 2 runs; before the message, each run sends only a 32 B hash; ePrint version, Appendix A, Fig. 10 (Fig. 9a of the NIST 2025 conference version); Section 3.5 |
| bytes online | 944 kB | 3 of 5, ML-DSA-65 | computed | 62 attempts of 7,616 B, times 2 runs; before the message, each run sends only a 32 B hash; ePrint version, Appendix A, Fig. 10 (Fig. 9a of the NIST 2025 conference version); Section 3.5 |
| bytes, online and offline | 45.8 kB | 2 of 2, ML-DSA-65 | cited | averaged over successful signing; Table 9 |
| bytes, online and offline | 76.2 kB | 2 of 3, ML-DSA-65 | computed | 38.1 kB per run (K = 5 parallel attempts), times 2 runs at a success rate of 1/2; ePrint version, Appendix A, Fig. 10 (Fig. 9a of the NIST 2025 conference version); Section 3.5 |
| bytes, online and offline | 137 kB | 3 of 3, ML-DSA-65 | cited | averaged over successful signing; Table 9 |
| bytes, online and offline | 91.4 kB | 2 of 4, ML-DSA-65 | computed | 45.7 kB per run (K = 6), times 2 runs, as its Table 9 averages; Fig. 9a of the NIST 2025 conference version; Section 3.5 |
| bytes, online and offline | 305 kB | 3 of 4, ML-DSA-65 | computed | 152.3 kB per run (K = 20), times 2 runs, as its Table 9 averages; Fig. 9a of the NIST 2025 conference version; Section 3.5 |
| bytes, online and offline | 396 kB | 4 of 4, ML-DSA-65 | cited | averaged over successful signing; Table 9 |
| bytes, online and offline | 122 kB | 2 of 5, ML-DSA-65 | computed | 61.0 kB per run (K = 8), times 2 runs, as its Table 9 averages; Fig. 9a of the NIST 2025 conference version; Section 3.5 |
| bytes, online and offline | 944 kB | 3 of 5, ML-DSA-65 | computed | 472.2 kB per run (K = 62), times 2 runs at a success rate of 1/2; ePrint version, Appendix A, Fig. 10 (Fig. 9a of the NIST 2025 conference version); Section 3.5 |
| bytes, online and offline | 147 kB | 3 of 5, ML-DSA-44 | computed | 73.5 kB per run, times 2; Table 3 |
| bytes, online and offline | 3.12 MB | 4 of 5, ML-DSA-65 | computed | 1,561.3 kB per run (K = 205), times 2 runs, as its Table 9 averages; Fig. 9a of the NIST 2025 conference version; Section 3.5 |
| bytes, online and offline | 1.19 MB | 5 of 5, ML-DSA-65 | computed | 594.1 kB per run of K = 78 attempts, times 2 runs; ePrint version, Appendix A, Fig. 10 |
| bytes, online and offline | 1.45 MB | 3 of 6, ML-DSA-65 | computed | 723.5 kB per run (K = 95), times 2 runs, as its Table 9 averages; Fig. 9a of the NIST 2025 conference version; Section 3.5 |
| bytes, online and offline | 12.2 MB | 4 of 6, ML-DSA-65 | computed | 6,123.3 kB per run (K = 804), times 2 runs, as its Table 9 averages; Fig. 9a of the NIST 2025 conference version; Section 3.5 |
| bytes, online and offline | 18.3 MB | 5 of 6, ML-DSA-65 | computed | 9,139.2 kB per run (K = 1,200), times 2; ePrint version, Appendix A, Fig. 10 (Fig. 9a of the NIST 2025 conference version); Section 3.5 |
| bytes, online and offline | 3.81 MB | 6 of 6, ML-DSA-65 | computed | 1,904.0 kB per run (K = 250), times 2; ePrint version, Appendix A, Fig. 10 (Fig. 9a of the NIST 2025 conference version); Section 3.5 |
| bytes, online and offline | 200 kB | 3 of 7, ML-DSA-44, one run | cited | the authors' estimate for one run, beyond the printed parameters; section 3.5 of the USENIX version |
| bytes, online and offline | 300 kB | 3 of 8, ML-DSA-44, one run | cited | the authors' estimate for one run, beyond the printed parameters; section 3.5 of the USENIX version |
| rounds online | 4 | all three | cited | 2 + 4 rounds on average: two online rounds per attempt, two attempts; Table 1 |
| rounds online | 2 | all three, one run | cited | three rounds per run, the first free of the message; Remark 2; Table 1 |
| rounds offline | 2 | all three | cited | one round per attempt, free of the message and of the signer set; Table 1; Remark 2 |
| chance of success | 0.5 | all three | cited | target for one run of K parallel attempts; Section 3.5 |
| time of a party | 1.4 ms | 2 of 2, ML-DSA-65 | cited | signing and combining, Apple M3, averaged over successful signing; Table 9 |
| time of a party | 3.6 ms | 3 of 3, ML-DSA-65 | cited | signing and combining, Apple M3, averaged over successful signing; Table 9 |
| time of a party | 12.8 ms | 4 of 4, ML-DSA-65 | cited | signing and combining, Apple M3, averaged over successful signing; Table 9 |
| time of a party | 4.45 ms | 3 of 5, ML-DSA-44 | computed | 2.2263 ms per run, signing and combining, Apple M3, times 2 runs; Table 4 |
| elapsed time | 751 ms | 4 of 6, ML-DSA-44, one run | cited | Taipei, Virginia and London; Table 6 |
| largest $`N`$ | 6 | all three | cited | Parameters are printed up to N = 6. At ML-DSA-44, N = 7 costs up to about 6 MB and N = 8 up to about 70 MB per attempt. The preview writeup calls it practical up to at least N = 8; Section 3.5; preview writeup, abstract |
| signatures for one key | $`2^{50}`$ | all three | cited | calls to the parties' signing oracles for which the parameters are set; Section 3.5; Theorem 3.2 |
| loss | 2 bits | Rényi step | cited | Section 3.2, Games 10 and 11 |
| loss | 5 bits | $`N = 6`$, adaptive corruption by guessing | cited | Section 2.2 |

<a id="a-posteriori-sharing"></a>**[a posteriori sharing](https://eprint.iacr.org/2026/013)**

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| loss | 7 bits | a posteriori sharing, traffic up to 10 times | cited | Section 3.4 |
| loss | 12 bits | a posteriori sharing, unchanged traffic | cited | heuristic, by the lattice estimator, for shares of standard deviation sqrt(2); Section 3.4 |

<a id="finally"></a>**[Finally!](https://eprint.iacr.org/2025/872)** ([reference](../references.md#finally))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 5,600 B | $`N = 8`$, about 128-bit (own verifier) | cited | printed as total communication for N up to 8; by its size we read it as one party's bytes in one attempt; slide 41 |
| bytes, online and offline | 22.4 kB | $`N = 8`$, four attempts, about 128-bit (own verifier) | computed | our product, 4 x 5.6 kB, if the printed figure counts one attempt; an upper bound, since a party that rejects sends no response |
| rounds online | 2 | one attempt, about 128-bit (own verifier) | computed | three rounds per attempt (slides 41 and 43), of which the first takes neither the message nor the signer set (ShareSign1); attempts can run in parallel |
| rounds online | 8 | expected, four attempts in sequence, about 128-bit (own verifier) | computed | 2 rounds x 4 attempts, our count; parallel attempts take fewer |
| rounds offline | 1 | one attempt, about 128-bit (own verifier) | computed | as above |
| chance of success | 0.25 | about 128-bit (own verifier) | cited | the parameters are set for a total success probability of 1/4; section on parameters, Tables 3 and 4 |
| largest $`N`$ | 8 | about 128-bit (own verifier) | cited | abstract; slides 41 and 43 |
| signatures for one key | $`2^{64}`$ | about 128-bit (own verifier) | cited | 2^64, for the 2.7 kB set; section 1; Table 3 |
| signature | 2,700 B | $`N = 8`$, about 128-bit (own verifier) | cited | Gaussian form, N up to 8; Table 1; slide 41 |
| public key | 2,600 B | $`N = 8`$, about 128-bit (own verifier) | cited | Gaussian form; Table 1; slide 41 |

<a id="ml-dsaas"></a>**[ML-DSaaS](https://eprint.iacr.org/2026/814)** ([reference](../references.md#ml-dsaas))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 32 kB | 2 of 3, ML-DSA-65 | computed | 5 responses of 3,200 B, times 2 runs; Table 4 (Mithril's parameters) |
| bytes online | 13 kB | 2 of 3, ML-DSA-44 | cited | measured mean; Mithril sends 33.1 kB in the same test; the level is our reading of the sizes; Table 3 |
| bytes online | 397 kB | 3 of 5, ML-DSA-65 | computed | 62 responses of 3,200 B, times 2 runs; Table 4 (Mithril's parameters) |
| bytes online | 85.1 kB | 3 of 5, ML-DSA-44 | cited | measured mean; Mithril sends 195.1 kB in the same test; the level is our reading of the sizes; Table 3 |
| bytes offline | 548 kB | 3 of 5, ML-DSA-65 | computed | 62 commitments of 4,416 B, times 2 runs; Table 4 (Mithril's parameters) |
| bytes, online and offline | 76.2 kB | 2 of 3, ML-DSA-65 | computed | 5 commitments of 4,416 B and 5 responses of 3,200 B, times 2 runs; Table 4 (Mithril's parameters) |
| bytes, online and offline | 944 kB | 3 of 5, ML-DSA-65 | computed | 62 commitments of 4,416 B and 62 responses of 3,200 B, times 2 runs; Table 4 (Mithril's parameters) |
| rounds online | 2 | all three | computed | one online round per run, with Mithril's success rate of 1/2; abstract; Proposition 1 |
| rounds online | 1 | all three, one run | cited | title and abstract |
| chance of success | 0.5 | all three | computed | Mithril's target for one run of K parallel attempts, since the parameters are the same; Table 4 (Mithril's parameters) |
| largest $`N`$ | 6 | all three | cited | Mithril's parameters; Tables 3 and 4 |
| elapsed time online | 315 ms | 2 of 3, ML-DSA-44, rtt ms 290 | cited | measured mean, Sydney and Europe; Mithril takes 771 ms in the same test; the level is our reading of the sizes; Table 3 |
| elapsed time online | 549 ms | 3 of 5, ML-DSA-44, rtt ms 290 | cited | measured mean, Sydney and Europe; Mithril takes 1,584 ms in the same test; the level is our reading of the sizes; Table 3 |

<a id="pebble"></a>**[Pebble](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf)** ([reference](../references.md#pebble))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 124 kB | 2 of 3, ML-DSA-65 | computed | all but a hash a run follows the message; Table 3's rate, with Mithril's packing |
| bytes online | 236 kB | 3 of 3, ML-DSA-65 | computed | all but a hash a run follows the message; Table 3's rate, with Mithril's packing |
| bytes, online and offline | 63.3 kB | 2 of 2, ML-DSA-65 | computed | 3 attempts of 4,416 B for w and 3,200 B for z (Mithril's packing), divided by 0.361; Table 3's rate, under Mithril's heuristic bound; Table 3 |
| bytes, online and offline | 124 kB | 2 of 3, ML-DSA-65 | computed | 5 attempts of 7,616 B (Mithril's packing), divided by 0.3082; Table 3's rate, under Mithril's heuristic bound; Table 3 |
| bytes, online and offline | 236 kB | 3 of 3, ML-DSA-65 | computed | 9 attempts of 7,616 B (Mithril's packing), divided by 0.2907; Table 3's rate, under Mithril's heuristic bound; Table 3 |
| rounds online | 2 | all three, one run | computed | three rounds per run, the first counted as offline by our reading; Algorithms 11 to 13 |
| rounds online | 6.49 | 2 of 3, ML-DSA-65 | computed | 2 online rounds per run, divided by 0.3082; the first of three is counted as offline, by our reading; Algorithms 11 to 13; Table 3 |
| rounds online | 6.88 | 3 of 3, ML-DSA-65 | computed | 2 online rounds per run, divided by 0.2907; the first of three is counted as offline, by our reading; Algorithms 11 to 13; Table 3 |
| chance of success | 0.361 | 2 of 2, ML-DSA-65 | cited | one run of K = 3 attempts, measured over 200 sessions under Mithril's heuristic bound on the norm of cs; Table 3 |
| chance of success | 0.308 | 2 of 3, ML-DSA-65 | cited | one run of K = 5 attempts, measured over 200 sessions under Mithril's heuristic bound on the norm of cs; Table 3 |
| chance of success | 0.291 | 3 of 3, ML-DSA-65 | cited | one run of K = 9 attempts, measured over 200 sessions under Mithril's heuristic bound on the norm of cs; Table 3 |
| largest $`N`$ | 3 | all three | cited | Tables 2 and 3 |
| signatures for one key | $`2^{61.7}`$ | 2 of 3, ML-DSA-65 | computed | 2^64/5: K times the number of signing queries is 2^64, with K = 5; Section 6.1 |

<a id="pebble-ada"></a>**[associated data in the nonce](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf)**

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 2.69 s | 2 of 3, ML-DSA-65 | cited | one host, retries included; Table 7 |

## Stock verifier: MPC

<a id="quorus"></a>**[Quorus](https://eprint.iacr.org/2025/1163)** ([reference](../references.md#quorus))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 1.07 MB | $`T = 3`$, $`f = 1`$, round-optimized, attempts in sequence, ML-DSA-65 | computed | 0.21 MB x 5.09; Tables 2 and 3 |
| bytes online | 2.19 MB | $`T = 3`$, $`f = 1`$; $`T = 7`$, $`f = 3`$; $`T = 63`$, $`f = 31`$, communication-optimized, attempts in sequence, ML-DSA-65 | computed | 0.43 MB x 5.09, the same at any size; Tables 2 and 3 |
| bytes online | 4.2 MB | $`T = 3`$, $`f = 1`$, communication-optimized, 8 attempts in parallel, 35 rounds, ML-DSA-65 | cited | printed for 15 parties (Table 5); this form's bytes do not depend on the number of parties (section 5.1, Table 3) |
| bytes online | 2.02 MB | $`T = 3`$, $`f = 1`$, round-optimized, 8 attempts in parallel, 19 rounds, ML-DSA-65 | computed | 0.21 MB x 8 x 1.20; Tables 3 and 5 |
| bytes online | 2.2 MB | $`T = 15`$, $`f = 7`$, communication-optimized, attempts in sequence, ML-DSA-65 | cited | Table 5 |
| bytes online | 7.6 MB | $`T = 15`$, $`f = 7`$, round-optimized, attempts in sequence, ML-DSA-65 | cited | Table 5 |
| bytes online | 14.5 MB | $`T = 15`$, $`f = 7`$, round-optimized, 8 attempts in parallel, 19 rounds, ML-DSA-65 | cited | Table 5 |
| bytes online | 4.2 MB | $`T = 15`$, $`f = 7`$, communication-optimized, 8 attempts in parallel, 35 rounds, ML-DSA-65 | cited | Table 5 |
| bytes offline | 34.4 MB | $`T = 15`$, $`f = 7`$, one attempt, ML-DSA-65 | cited | Table 4, for one successful signing command, which is one attempt in the paper's terms (section 5.1), as in Table 3 |
| bytes, online and offline | 21.9 MB | $`T = 3`$, $`f = 1`$, online and offline, round-optimized, attempts in sequence, ML-DSA-65 | computed | (0.21 + 4.1) MB x 5.09; at three signers this form sends least; Tables 2 to 4 |
| bytes, online and offline | 23.1 MB | $`T = 3`$, $`f = 1`$, online and offline, communication-optimized, attempts in sequence, 149 rounds, ML-DSA-65 | computed | (0.43 + 4.1) MB x 5.09; Tables 2 to 4 |
| bytes, online and offline | 43.6 MB | $`T = 3`$, $`f = 1`$, online and offline, communication-optimized, 8 attempts in parallel, 35 rounds, ML-DSA-65 | computed | 4.2 MB + 4.1 MB x 8 x 1.20, since each attempt spends its preprocessing; Tables 3 to 5 |
| bytes, online and offline | 41.4 MB | $`T = 3`$, $`f = 1`$, online and offline, round-optimized, 8 attempts in parallel, 19 rounds, ML-DSA-65 | computed | (0.21 + 4.1) MB x 8 x 1.20, since each attempt spends its preprocessing; Tables 3 to 5 |
| bytes, online and offline | 32.6 MB | $`T = 3`$, $`f = 1`$, round-optimized, with the offline count of Beskar's Table 8, ML-DSA-65 | computed | (6.2 + 0.21) MB x 5.09; Beskar, Table 8; Quorus, Table 3 |
| bytes, online and offline | 62.8 MB | $`T = 7`$, $`f = 3`$, online and offline, attempts in sequence, ML-DSA-65 | computed | (0.43 + 11.9) MB x 5.09; 63.9 MB in 81 rounds in the round-optimized form; Tables 2 to 4 |
| bytes, online and offline | 345 MB | $`T = 15`$, $`f = 7`$, online and offline, round-optimized, 8 attempts in parallel, 19 rounds, ML-DSA-65 | computed | 14.5 MB + 34.4 MB x 8 x 1.20, since each attempt spends its preprocessing; Tables 4 and 5 |
| bytes, online and offline | 183 MB | $`T = 15`$, $`f = 7`$, online and offline, round-optimized, 81 rounds, ML-DSA-65 | computed | (1.5 + 34.4) MB x 5.09; Tables 2 to 5 |
| bytes, online and offline | 334 MB | $`T = 15`$, $`f = 7`$, online and offline, communication-optimized, 8 attempts in parallel, 35 rounds, ML-DSA-65 | computed | 4.2 MB + 34.4 MB x 8 x 1.20, since each attempt spends its preprocessing; Tables 4 and 5 |
| bytes, online and offline | 177 MB | $`T = 15`$, $`f = 7`$, online and offline, attempts in sequence, ML-DSA-65 | computed | (0.43 + 34.4) MB x 5.09; with Beskar's count of Quorus's offline phase (58.8 MB per attempt), 301 MB; Tables 2 to 4 |
| bytes, online and offline | 301 MB | $`T = 15`$, $`f = 7`$, with the offline count of Beskar's Table 8, ML-DSA-65 | computed | (58.8 + 0.43) MB x 5.09; Beskar, Table 8; Quorus, Table 3 |
| bytes, online and offline | 554 MB | $`T = 31`$, $`f = 15`$, online and offline, ML-DSA-65 | computed | (0.43 + 108.4) MB x 5.09; Tables 2 to 4 |
| bytes, online and offline | 1.01 GB | $`T = 31`$, $`f = 15`$, with the offline count of Beskar's Table 8, ML-DSA-65 | computed | (197.5 + 0.43) MB x 5.09; Beskar, Table 8; Quorus, Table 3 |
| bytes, online and offline | 1.89 GB | $`T = 63`$, $`f = 31`$, online and offline, attempts in sequence, ML-DSA-65 | computed | (0.43 + 369.9) MB x 5.09; Tables 2 to 4 |
| bytes, online and offline | 3.57 GB | $`T = 63`$, $`f = 31`$, with the offline count of Beskar's Table 8, ML-DSA-65 | computed | (700.9 + 0.43) MB x 5.09; Beskar, Table 8; Quorus, Table 3 |
| rounds online | 16 | one attempt, round-optimized; 29 communication-optimized, ML-DSA-65 | cited | Table 3 |
| rounds online | 149 | $`T = 3`$, $`f = 1`$, communication-optimized, expected, attempts in sequence, ML-DSA-65 | cited | printed for 15 parties (Table 5); an attempt takes 29 rounds at any size (Table 3); with 23.1 MB in all |
| rounds online | 35 | $`T = 3`$, $`f = 1`$, communication-optimized, expected, 8 attempts in parallel, ML-DSA-65 | cited | printed for 15 parties (Table 5); an attempt takes 29 rounds at any size (Table 3); with 43.6 MB in all |
| rounds online | 81 | $`T = 3`$, $`f = 1`$, round-optimized, expected, attempts in sequence, ML-DSA-65 | cited | printed for 15 parties (Table 5); an attempt takes 16 rounds at any size (Table 3) |
| rounds online | 19 | $`T = 3`$, $`f = 1`$, round-optimized, expected, 8 attempts in parallel, ML-DSA-65 | cited | printed for 15 parties (Table 5); an attempt takes 16 rounds at any size (Table 3); with 41.4 MB in all |
| rounds online | 149 | $`T = 15`$, $`f = 7`$, communication-optimized, expected, attempts in sequence, ML-DSA-65 | cited | 81 round-optimized; 35 and 19 with 8 attempts in parallel; Table 5 |
| rounds online | 19 | $`T = 15`$, $`f = 7`$, round-optimized, expected, 8 attempts in parallel, ML-DSA-65 | cited | with 345 MB in all; Table 5 |
| rounds online | 81 | $`T = 15`$, $`f = 7`$, round-optimized, expected, attempts in sequence, ML-DSA-65 | cited | with 183 MB in all; Table 5 |
| rounds online | 35 | $`T = 15`$, $`f = 7`$, communication-optimized, expected, 8 attempts in parallel, ML-DSA-65 | cited | with 334 MB in all; Table 5 |
| rounds offline | 81 | 81 at 3 parties to 103 at 63, ML-DSA-65 | cited | Table 4 |
| chance of success | 0.196 | one attempt, ML-DSA-65 | computed | 1 / 5.09 expected attempts; Table 2 |
| time of a party | 8.7 ms | $`T = 3`$, $`f = 1`$, one attempt online, single thread, network ignored, ML-DSA-65 | cited | Table 6 |
| time of a party | 12.5 ms | $`T = 7`$, $`f = 3`$, one attempt online, single thread, network ignored, ML-DSA-65 | cited | Table 6 |
| time of a party | 25.7 ms | $`T = 15`$, $`f = 7`$, one attempt online, single thread, network ignored, ML-DSA-65 | cited | Table 6 |
| time of a party | 261 ms | $`T = 63`$, $`f = 31`$, one attempt online, single thread, network ignored, ML-DSA-65 | cited | Table 6 |

<a id="quorus-2"></a>**[Quorus 2.0](https://eprint.iacr.org/2026/3044)** ([reference](../references.md#quorus-2))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 20.4 | expected, if 5.1 attempts run in sequence, ML-DSA-65 | computed | 4 rounds x 5.1 attempts, our count; the abstract does not say how attempts run, and parallel attempts take fewer |
| rounds online | 4 | one attempt, by our reading; the abstract does not say how attempts run; parameter set not stated | cited | abstract |
| rounds offline | 20 | an upper bound; parameter set not stated | cited | fewer than 20; abstract, which also reports 3.3 times fewer bytes online than round-optimized Quorus |
| elapsed time | 1 s | online, tens of parties over a wide area; an upper bound; parameter set not stated | cited | abstract |

<a id="shield"></a>**[SHIELD](https://cse.usf.edu/~attilaayavuz/article/26/SP2026Yavuz.pdf)** ([reference](../references.md#shield))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 56.2 MB | 2 of 2, 5.1 attempts, ML-DSA-65 | computed | 11.028 MB x 5.1; Table 8, section 6.3 |
| bytes online | 56.6 MB | 3 of 3, 5.1 attempts, ML-DSA-65 | computed | 11.092 MB x 5.1; Table 8, section 6.3 |
| bytes online | 57.2 MB | 5 of 5, 5.1 attempts, ML-DSA-65 | computed | Table 7, section 6.1; (10.9 + 0.064 x 5) MB x 5.1 |
| bytes online | 61.1 MB | 17 of 17, extrapolated from 2 to 5 measured; 5.1 attempts, ML-DSA-65 | computed | (10.9 + 0.064 x 17) MB x 5.1; Table 7, section 6.1 |
| rounds online | 23 | one attempt | cited | Table 7 |
| rounds online | 117.3 | 5 of 5, expected, 5.1 attempts in sequence, ML-DSA-65 | computed | 23 rounds x 5.1 attempts, at any size; Table 7; section 6 |
| chance of success | 0.196 | one attempt, ML-DSA-65 | computed | 1 / 5.1 average repetitions; section 6 |
| elapsed time | 224 s | 2 of 2, online part and preprocessing for one attempt, amortized, low latency, ML-DSA-65 | cited | 3.727 min; 11.365 min at 5 parties; Table 10 |
| elapsed time | 252 ms | 5 of 5, one attempt online, low latency, ML-DSA-65 | cited | Table 6 |

<a id="triptych"></a>**[Triptych](https://eprint.iacr.org/2026/3084)** ([reference](../references.md#triptych))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 2.52 MB | 16 of 16, mean over parties, 5.1 attempts in sequence, ML-DSA-65 | computed | 7.90 MB / 16 x 5.1; the evaluator's share differs; Table 6 |
| bytes online | 490 kB | 64 of 64, one attempt, ML-DSA-44 | cited | abstract |
| bytes online | 3.68 MB | 64 of 64, mean over parties, 5.1 attempts in sequence, ML-DSA-65 | computed | Table 6; 46.2 MB / 64 x 5.1 |
| bytes offline | 246 MB | 16 of 16, mean over parties, 5.1 attempts; edaBits from a dealer are not counted, ML-DSA-65 | computed | 772 MB / 16 x 5.1; Table 6 |
| bytes, online and offline | 13.3 MB | 2 of 2, mean over parties, 4.25 attempts, ML-DSA-44 | computed | (0.31 + 5.93) MB / 2 x 4.25; edaBits from a dealer are not counted; Tables 6 and 7 |
| bytes, online and offline | 34 MB | 4 of 4, mean over parties, 4.25 attempts, ML-DSA-44 | computed | (0.94 + 31.1) MB / 4 x 4.25; edaBits from a dealer are not counted; Tables 6 and 7 |
| bytes, online and offline | 72.9 MB | 8 of 8, mean over parties, 4.25 attempts, ML-DSA-44 | computed | (2.27 + 135) MB / 8 x 4.25; edaBits from a dealer are not counted; Tables 6 and 7 |
| bytes, online and offline | 249 MB | 16 of 16, mean over parties, 5.1 attempts, ML-DSA-65 | computed | (7.90 + 772) MB / 16 x 5.1; Table 6 |
| bytes, online and offline | 502 MB | 32 of 32, mean over parties, 5.1 attempts, ML-DSA-65 | computed | (18.5 + 3,132) MB / 32 x 5.1; Table 6 |
| bytes, online and offline | 1.01 GB | 64 of 64, mean over parties, 5.1 attempts, ML-DSA-65 | computed | (46.2 + 12,609) MB / 64 x 5.1; Table 6 |
| rounds online | 4 | one attempt | cited | abstract |
| rounds online | 20.4 | 16 of 16, expected, 5.1 attempts in sequence, as in Table 7, ML-DSA-65 | computed | 4 rounds x 5.1 attempts; abstract; Table 7 caption |
| chance of success | 0.196 | one attempt, ML-DSA-65 | computed | 1 / 5.1 expected attempts; Table 7 caption |
| elapsed time | 43.2 ms | 16 of 16, online, one attempt, LAN, ML-DSA-65 | cited | 309 ms on their WAN; Table 6 |
| elapsed time | 2.91 s | 16 of 16, offline, one attempt, LAN, ML-DSA-65 | cited | 15.1 s on their WAN; Table 6 |

<a id="beskar"></a>**[Beskar](https://eprint.iacr.org/2026/3023)** ([reference](../references.md#beskar))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 12 kB | $`T = 3`$, $`f = 1`$, one attempt, ML-DSA-44 | cited | an end of the range 12 to 494 KB for 3 to 63 parties; Table 1 |
| bytes online | 168 kB | $`T = 5`$, $`f = 2`$, 5.09 attempts in sequence, all-to-all, ML-DSA-65 | computed | 8.232 kB x 4 x 5.09; Table 4a |
| bytes online | 42 kB | 5 of 5, $`f = 2`$ | computed | 8.232 kB x 5.09, with each message counted once; Table 4a |
| bytes online | 621 kB | $`T = 15`$, $`f = 7`$, 5.09 attempts in sequence, all-to-all, ML-DSA-65 | computed | 8.712 kB x 14 x 5.09; the 8.232 kB of the 5-party table, with its term 2nλ taken at n = 15; Table 4a |
| bytes online | 494 kB | $`T = 63`$, $`f = 31`$, one attempt, ML-DSA-44 | cited | an end of the range 12 to 494 KB for 3 to 63 parties; Table 1 |
| bytes offline | 55 MB | $`T = 3`$, $`f = 1`$, 5.09 attempts; priced, not built, ML-DSA-65 | computed | 10.8 MB x 5.09; Table 8 |
| bytes offline | 352 MB | $`T = 15`$, $`f = 7`$, 5.09 attempts; priced, not built, ML-DSA-65 | computed | 69.1 MB x 5.09; Table 8 |
| bytes offline | 1.09 GB | $`T = 31`$, $`f = 15`$, 5.09 attempts; priced, not built, ML-DSA-65 | computed | 213.5 MB x 5.09; Table 8 |
| bytes, online and offline | 55.1 MB | $`T = 3`$, $`f = 1`$, offline and online, 5.09 attempts; offline priced, not built, ML-DSA-65 | computed | (10.8 MB + 8.232 kB x 2) x 5.09; the online message is that of the 5-party table; Tables 8 and 4a |
| bytes, online and offline | 131 MB | $`T = 7`$, $`f = 3`$, offline and online, 5.09 attempts; offline priced, not built, ML-DSA-65 | computed | (25.7 MB + 8.232 kB x 6) x 5.09; the online message is that of the 5-party table; Tables 8 and 4a |
| bytes, online and offline | 352 MB | $`T = 15`$, $`f = 7`$, offline and online, 5.09 attempts; offline priced, not built, ML-DSA-65 | computed | 69.1 MB x 5.09 offline; online is not printed at 15 parties and adds about 0.6 MB if the 8.232 kB message of the 5-party table goes to 14 others; Table 8; Table 4a |
| bytes, online and offline | 1.09 GB | $`T = 31`$, $`f = 15`$, offline and online, 5.09 attempts; offline priced, not built, ML-DSA-65 | computed | (213.5 MB + 8.232 kB x 30) x 5.09; the online message is that of the 5-party table; Tables 8 and 4a |
| bytes, online and offline | 3.73 GB | $`T = 63`$, $`f = 31`$, offline and online, 5.09 attempts; offline priced, not built, ML-DSA-65 | computed | (731.5 MB + 8.232 kB x 62) x 5.09; the online message is that of the 5-party table; Tables 8 and 4a |
| rounds online | 3 | one attempt | cited | abstract |
| rounds online | 3 | 10 attempts in parallel, about 93% chance of a signature, ML-DSA-44 | cited | Table 2 caption; abstract |
| rounds online | 15.3 | expected, 5.09 attempts in sequence, ML-DSA-65 | computed | 3 rounds x 5.09 attempts, the count under its bytes; ten attempts in parallel give a signature in 3 rounds about nine times in ten, for about twice the bytes; abstract; Table 2 |
| rounds offline | 145 | 145 at 3 parties to 167 at 63, ML-DSA-65 | cited | Table 8 |
| elapsed time | 700 ms | $`T = 5`$, online, three continents, 8 attempts in parallel; under 700, ML-DSA-44 | cited | abstract |
| storage | 121 kB | $`N = 7`$, tables for one attempt, up to 7 parties, ML-DSA-44 | cited | section 1 |

<a id="trilithium"></a>**[Trilithium](https://eprint.iacr.org/2025/675)** ([reference](../references.md#trilithium))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 653 kB | 2 of 2, the busier signer, all attempts, ML-DSA-65 | cited | 638 KiB; the other signer sends 607 KiB; Table 3 |
| bytes, online and offline | 380 MB | 2 of 2, the helper, all attempts; each signer sends about 0.65 MB, ML-DSA-65 | cited | 362 MiB per signature; Table 3 |
| bytes, online and offline | 653 kB | 2 of 2, the busier signer, all attempts; the helper aside, ML-DSA-65 | cited | 638 KiB; the other signer sends 607 KiB; Table 3 |
| bytes, key generation | 2.79 MB | 2 of 2, the helper; each signer sends 880 KiB, ML-DSA-65 | cited | 2.66 MiB; key-generation table; slide 38 |
| bytes, key generation | 901 kB | 2 of 2, each signer; the helper aside, ML-DSA-65 | cited | 880.11 KiB; Table 1 |
| rounds online | 14 | one attempt | cited | slide 39 |
| rounds online | 71.4 | 2 of 2, expected, attempts in sequence, ML-DSA-65 | computed | 14 rounds x 5.1 attempts, the count of FIPS 204; the bytes of Tables 3 and 2 stand in the ratio 5.08; section on benchmarks; Tables 2 and 3 |
| elapsed time | 310 ms | 2 of 2, one attempt between the signers, no latency, ML-DSA-65 | cited | 155 + 155 ms; the row also prints 430 ms, which we read as the helper's work; Table 5 |

<a id="cs19"></a>**[Cozzo and Smart](https://eprint.iacr.org/2019/1060)** ([reference](../references.md#cs19))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 12.5 s | one attempt, an estimate and a lower bound; hash in the clear, round-2 Dilithium, level 3 | cited | 76,544 daBits at 0.163 ms, plus under a second of garbling; section 3.1; by our reading the rate is that of Table 2 in an early version of Rotaru and Wood (a later version prints 0.167 ms), for two parties, a 128-bit prime and 40 bits of statistical security |

<a id="duolithium"></a>**[Duolithium](https://cyber.ee/uploads/Kravtsenko_cybersecurity_2025_d4d6912bce.pdf)** ([reference](../references.md#duolithium))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 238 MB | 2 of 2, the helper, 5.1 attempts, ML-DSA-65 | computed | 46.7 MB x 5.1; Table 3 |
| bytes, online and offline | 413 kB | 2 of 2, each signer, 5.1 attempts; the helper aside, ML-DSA-65 | computed | 81 kB x 5.1, as measured (56 kB per attempt if packed ideally); under 10 kB more outside the attempts; Table 3 |
| bytes, key generation | 2.78 MB | 2 of 2, each signer; the helper sends 23.0 MB, ML-DSA-65 | cited | Table 2 |
| rounds online | 17 | one attempt | cited | in the prototype; the part before the challenge could run ahead; Sections 5.2 and 6 |
| rounds online | 86.7 | 2 of 2, expected, attempts in sequence, ML-DSA-65 | computed | 17 rounds x 5.1 attempts; Section 6 |
| elapsed time | 15 s | 2 of 2, mean for a signature, Python, three machines on Ethernet, ML-DSA-65 | cited | Table 6 |

## Stock verifier: homomorphic encryption

<a id="thed"></a>**[THED](https://eprint.iacr.org/2026/638)** ([reference](../references.md#thed))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 23.6 kB | 17 of 25, ML-DSA-44, one run of 8 attempts | cited | printed as 23.6 KB per party (abstract), for up to 128 decryptors in the synchronous setting (introduction), and as 19.5 and 4.10 KB for the two rounds (section 5.2 and Table 2); the size is ours, within that range; we count both rounds as online, since the authors have the first decryption wait for the message; the abstract says that one round lends itself to preprocessing, which we read as the computation before that decryption, in randomized signing (introduction and section 3) |
| bytes, online and offline | 27.1 kB | 17 of 25, ML-DSA-44 | computed | 23,600 B divided by the success rate 0.870 of a run; holds for up to 128 decryptors |
| rounds online | 2.3 | expected, restarts included, ML-DSA-44 | computed | 2 rounds per run, divided by the success rate 0.870; abstract; section 5 |
| rounds online | 2 | ML-DSA-44, one run | cited | abstract; 2.3 on average with restarts (2 divided by 0.870) |
| chance of success | 0.87 | ML-DSA-44, one run of 8 attempts | cited | 870 of 1,000 runs gave a signature (section 5) |
| elapsed time | 1.24 s | FHE evaluation of one run, ML-DSA-44, one RTX 5090 GPU | cited | introduction and Table 2 (section 5.3) of the CCS version (1,041 ms and 198 ms); an earlier abstract prints 1.343 s |
| elapsed time | 198 ms | after the challenge, ML-DSA-44, one RTX 5090 GPU | cited | section 5.3, Table 2, PartSign 2 |
| bytes verified | 2,420 B | ML-DSA-44 | cited | one stock signature; FIPS 204, Table 2 |
| largest $`T`$ | 128 | ML-DSA-44 | cited | the largest set of decryptors priced; the scheme allows any T and N |
| signatures for one key | $`2^{64}`$ | ML-DSA-44 | cited | 2^64, the authors' figure for their 60 bits of flooding; Appendix D.1 and the end of Appendix B |

<a id="asy22"></a>**[Agrawal, Stehlé and Yadav](https://eprint.iacr.org/2022/634)** ([reference](../references.md#asy22))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 1 | – | cited | abstract |

<a id="gks24"></a>**[Gür, Katz and Silde](https://eprint.iacr.org/2023/1318)** ([reference](../references.md#gks24))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 750 kB | 3 of 5, 128-bit, 1 | cited | section 7.1: about 750 kB per party, an estimate; the whole traffic of a session, all of it online |
| bytes online; bytes, online and offline | 3 MB | 3 of 5, 128-bit, 2^64 | cited | section 7.3: about 3 MB per party, an estimate; the whole traffic of a session, all of it online |
| rounds online | 2 | 3 of 5 | cited | abstract |
| signatures for one key | $`2^{64}`$ | 128-bit | cited | 2^64 for the 46.6 kB set; smaller sets serve 1 or 365 signatures; Table 1 |
| signature | 10.4 kB | 3 of 5, 128-bit, 365 | cited | Table 1, the authors' estimate |
| signature | 8,500 B | 3 of 5, 128-bit, 1 | cited | Table 1, the authors' estimate |
| signature | 46.6 kB | 3 of 5, 128-bit, 2^64 | cited | Table 1, the authors' estimate |
| public key | 13.6 kB | 3 of 5, 128-bit, 2^64 | cited | Table 1, the authors' estimate |
| public key | 3,100 B | 3 of 5, 128-bit, 365 | cited | Table 1, the authors' estimate |
| public key | 2,600 B | 3 of 5, 128-bit, 1 | cited | Table 1, the authors' estimate |

<a id="bgg18"></a>**[the universal thresholdizer](https://eprint.iacr.org/2017/956)** ([reference](../references.md#bgg18))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 1 | any signature | cited | abstract; section 8.2 |

<a id="balsamic"></a>**[Balsamic](https://eprint.iacr.org/2026/2604)** ([reference](../references.md#balsamic))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 5.25 MB | 2 of 3, UOV, passive | cited | one response, with no preprocessing for each signature; abstract |
| rounds online | 1 | – | cited | abstract |
| elapsed time | 10.7 s | 2 of 3, UOV, passive, one GPU, RTX 6000 Ada | cited | one partial signature; 7.77 s on a GB300; abstract |

<a id="cckj26"></a>**[one-round threshold XMSS and SPHINCS+](https://eprint.iacr.org/2026/2360)** ([reference](../references.md#cckj26))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 1 | – | cited | abstract |
| elapsed time | 690 ms | XMSS | cited | online signing; SPHINCS+ takes about a hundred times longer; abstract |

<a id="tortl"></a>**[TORTL](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/TORTL-PW03.pdf)** ([reference](../references.md#tortl))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, key generation | 59 kB | 4 of 5, 128-bit, own ring | cited | section 4: roughly 59 kB per party in round two, about 14.5 kB for each of four keys |

## Stock verifier: budgeted leakage

<a id="talus"></a>**[TALUS](https://arxiv.org/abs/2603.22109v5)** ([reference](../references.md#talus))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 3,680 B | ML-DSA-65, enclave | cited | the one message of a signer after the request, which the preview writeup (PW02) prints as 3.6 KB for any T and N; 1,280 x 23 bits; version 5 gives no byte count for the nonce pieces sent ahead |
| bytes online | 3,680 B | 2 of 3; 3 of 5; 13 of 25, ML-DSA-65, MPC | cited | a lower bound: the response share alone, which the preview writeup (PW02) prints as 3.6 KB for any T and N; the sizes are ours, with N at least 2T - 1; 1,280 x 23 bits (version 1, sec. 7.10 and Table 7); version 5 gives no byte count for the opening of w1 or the preprocessing (version 1 prices its earlier preprocessing, Table 12) |
| rounds online | 2 | ML-DSA-65, MPC | cited | one round in the enclave profile; version 5, Table 1 and sec. 7.2 |
| rounds online | 1 | ML-DSA-65, enclave | cited | 1.004 attempts on average; version 5, Table 1 and sec. 6 |
| rounds online | 2 | 13 of 25, ML-DSA-65, MPC | cited | two rounds per attempt, stated for any N at least 2T - 1, and the size is ours; 1.004 attempts on average; version 5, Tables 1 and 4, sec. 7.1 and 7.2 |
| chance of success | 0.317 | ML-DSA-65, offline | cited | share of nonces that pass boundary clearance; 3.15 candidates per nonce; version 5, Prop. 1 |
| chance of success | 0.996 | 3 of 5, ML-DSA-65, online | cited | measured by the authors on the enclave profile's code, over 12,645 attempts; 1.004 attempts on average; version 5, App. H, Table 4 |
| elapsed time | 4.1 ms | $`T = 3`$, ML-DSA-65, MPC | cited | arithmetic of all parties for one signature, run on one machine with no network; the figures equal version 1's, and the authors defer timing the current design; version 5, sec. 10 and footnote 4; version 1, Table 9; 0.68 + 3.15 x 1.08 |
| elapsed time | 1.5 ms | $`T = 3`$, ML-DSA-65, enclave | cited | arithmetic for one signature, run on one machine with no network; version 5, sec. 10; 0.29 + 3.15 x 0.39 |
| bytes verified | 3,309 B | ML-DSA-65 | cited | one stock signature; FIPS 204, Table 2 |
| signatures for one key | 16,384 | ML-DSA-65 | cited | attempts are counted across all signer sets and coordinators; 2^13 at ML-DSA-44; version 5, sec. 8.3 and 8.4 |
| loss | 10 bits | $`T = 2`$, $`Q s`$ 16,384, outside, ML-DSA-65 | computed | 118 bits certified from a base of 128, for a committee of three nonce shares; version 5, App. D, Table 3; 128 - 118 |

<a id="kao"></a>**[Kao's Shamir-nonce scheme](https://arxiv.org/abs/2601.20917v6)** ([reference](../references.md#kao))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 40.2 kB | 3 of 5, ML-DSA-65, P1 (enclave) | computed | 12.3 KB per party per attempt as printed (our breakdown, from Algorithm 3); 3.2 attempts, a mean of 25 measurements; version 6, sec. 5.11 and Table 5; (32 + 4,416 + 32 + 3,680 + 4,416) x 3.2 |
| bytes offline | 23.6 kB | 3 of 5, ML-DSA-65, P1 (enclave) | computed | 3,680 B to each other signer an attempt; version 6, Remark 8 and Table 5; 2 x 3,680 x 3.2 |
| bytes, online and offline | 52 kB | 2 of 3, ML-DSA-65, P1 (enclave) | computed | 3.2 attempts, a mean of 25 measurements; version 6, sec. 5.11, Remark 8, Table 5; (12,576 + 1 x 3,680) x 3.2 |
| bytes, online and offline | 63.8 kB | 3 of 5, ML-DSA-65, P1 (enclave) | computed | version 6, sec. 5.11, Remark 8, Table 5; 40,243 + 23,552 |
| bytes, online and offline | 101 kB | 7 of 11, ML-DSA-65, P1 (enclave) | computed | 2.9 attempts, a mean of 25 measurements; version 6, sec. 5.11, Remark 8, Table 5; (12,576 + 6 x 3,680) x 2.9 |
| bytes, online and offline | 230 kB | 16 of 21, ML-DSA-65, P1 (enclave) | computed | 3.4 attempts; version 6, sec. 5.11, Remark 8, Table 5; (12,576 + 15 x 3,680) x 3.4 |
| rounds online | 3 | attempt, ML-DSA-65, P1 (enclave) | cited | the nonce sharing adds one offline round; version 6, Table 2 |
| rounds online | 9.6 | 3 of 5, ML-DSA-65, P1 (enclave) | computed | 3 rounds x 3.2 attempts in sequence; version 6, Tables 2 and 5 |
| rounds online | 10.2 | 16 of 21, ML-DSA-65, P1 (enclave) | computed | 3 rounds x 3.4 attempts in sequence; version 6, Tables 2 and 5 |
| elapsed time | 5.8 ms | 3 of 5, ML-DSA-65, P1 (enclave) | cited | one signature, online phase alone, one machine, no network; version 6, Table 5 |
| elapsed time | 31.3 ms | 16 of 21, ML-DSA-65, P1 (enclave) | cited | one signature, online phase alone, one machine, no network; version 6, Table 5 |
| bytes verified | 3,309 B | ML-DSA-65 | cited | one stock signature; FIPS 204, Table 2 |
| signatures for one key | 14,500 | $`T = 17`$, ML-DSA-65 | computed | 96 / 0.0066 ≈ 14,500, where the stated bound reaches zero for 17 signers and one hash query; the paper prints 16,000 and sets no cap; version 6, Thm 2, Cor. 9 and Remark 28 |
| loss | 0.0066 bits | one signing query, up to 17 signers, ML-DSA-65 | cited | version 6, Theorem 2 |
| loss | 10.6 bits | $`T = 17`$, $`Q s`$ 1,600, ML-DSA-65 | cited | from a base of 96 bits; version 6, Thm 2 |

<a id="summed-nonce-wall"></a>**[TALUS's bound on summed nonces](https://arxiv.org/abs/2603.22109v5)**

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| signatures for one key | $`2^{30.4}`$ | $`T = 2`$, ML-DSA-65, key recovery by an outside observer | cited | printed as 2^30.4, for two nonce pieces (the enclave profile at T = 2); three pieces give 2^31.0 and nine give 2^29.6; version 5, sec. 8.1, App. C and Table 3 |

## Other verifiers: flooding, masks and rejection sampling

<a id="raccoon-t"></a>**[threshold Raccoon](https://eprint.iacr.org/2024/184)** ([reference](../references.md#raccoon-t))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 40.8 kB | 2 of 3, 128-bit (own verifier) | computed | the paper's formula, 40,800 + 16 T bytes with pairwise MACs, at this T; all three rounds follow the message; section 9 |
| bytes online; bytes, online and offline | 40.8 kB | 3 of 5, 128-bit (own verifier) | computed | the paper's formula, 40,800 + 16 T bytes with pairwise MACs, at this T; all three rounds follow the message; section 9 |
| bytes online; bytes, online and offline | 40.9 kB | 7 of 10, 128-bit (own verifier) | computed | the paper's formula, 40,800 + 16 T bytes with pairwise MACs, at this T; all three rounds follow the message; section 9 |
| bytes online; bytes, online and offline | 41.1 kB | 17 of 25, 128-bit (own verifier) | computed | the paper's formula, 40,800 + 16 T bytes with pairwise MACs, at this T; all three rounds follow the message; section 9 |
| bytes online; bytes, online and offline | 41.9 kB | 67 of 100, 128-bit (own verifier) | computed | the paper's formula, 40,800 + 16 T bytes with pairwise MACs, at this T; all three rounds follow the message; section 9 |
| bytes online | 59.6 kB | $`T = 1024`$, 192-bit (own verifier) | cited | the table's figure holds for any T up to 1,024 and leaves out the MAC tags; Table 2 |
| rounds online | 3 | – | cited | the first round already hashes the message and the signer set; Figure 5 |
| rounds offline | 0 | – | cited | Figure 5 |
| chance of success | 1 | – | cited | no rejection test; section 5 |
| time of a party | 11.1 ms | $`T = 4`$, 128-bit (own verifier), one core, i7-12700 at 4.5 GHz | cited | section 9 |
| time of a party | 10.6 ms | $`T = 4`$, 128-bit (own verifier), one core, i7-12700 at 2.1 GHz | computed | (20.092 + 0.539 + 1.588) million cycles at 2.1 GHz; Table 3 |
| time of a party | 13.2 ms | $`T = 16`$, 128-bit (own verifier), one core, i7-12700 at 2.1 GHz | computed | (20.076 + 2.102 + 5.559) million cycles at 2.1 GHz; Table 3 |
| time of a party | 24.5 ms | $`T = 64`$, 128-bit (own verifier), one core, i7-12700 at 2.1 GHz | computed | (21.830 + 8.216 + 21.350) million cycles at 2.1 GHz; Table 3 |
| time of a party | 71.7 ms | $`T = 256`$, 128-bit (own verifier), one core, i7-12700 at 2.1 GHz | computed | (33.549 + 32.788 + 84.333) million cycles at 2.1 GHz; Table 3 |
| time of a party | 116 ms | $`T = 1024`$, 128-bit (own verifier), one core, i7-12700 at 4.5 GHz | cited | section 9 |
| storage | 13.4 kB | $`N = 25`$, 128-bit (own verifier) | computed | section 9; 12,556 + 32 N bytes |
| time to verify | 0.23 ms | 128-bit (own verifier), one core, i7-12700 at 4.5 GHz | cited | section 9 |
| largest $`N`$ | 1,024 | – | cited | section 1.1, footnote 3 |
| largest $`T`$ | 1,024 | – | cited | Table 2 |
| signatures for one key | $`2^{64}`$ | 192-bit (own verifier) | cited | printed as 2^64; Table 2 |
| signatures for one key | $`2^{60}`$ | 128-bit (own verifier) | cited | printed as 2^60; Table 2 |
| signature | 18.9 kB | 192-bit (own verifier) | cited | Table 2 |
| signature | 12.7 kB | 128-bit (own verifier) | cited | an upper bound on the encoding; section 9 |
| public key | 5,800 B | 192-bit (own verifier) | cited | Table 2 |
| public key | 3,856 B | 128-bit (own verifier) | cited | section 9 |

<a id="krt24"></a>**[adaptive threshold Raccoon](https://eprint.iacr.org/2024/1033)** ([reference](../references.md#krt24))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 30.7 kB | 128-bit (own verifier) | computed | our sum on threshold Raccoon's parameters, for any T up to 1,024: a string and a hash of 32 bytes each, a signature on the view (2,420 bytes if ML-DSA-44), 15,680 and 12,544 bytes; section 1.2; the paper prints no sizes |
| bytes, online and offline | 44.2 kB | 192-bit (own verifier) | computed | our sum on threshold Raccoon's parameters, for any T up to 1,024: a string and a hash of 48 bytes each, a signature on the view (3,309 bytes if ML-DSA-65), 21,952 and 18,816 bytes; sections 5.1 and 5.2; threshold Raccoon, Table 2 |
| rounds online | 4 | – | cited | the message first enters in the second of the four (Figure 5); section 1.1 |
| rounds offline | 1 | – | cited | section 1.1 |
| signatures for one key | $`2^{60}`$ | 128-bit (own verifier) | cited | 2^60, on threshold Raccoon's parameters (its Table 2) |
| signatures for one key | $`2^{64}`$ | 192-bit (own verifier) | cited | 2^64, on threshold Raccoon's parameters (its Table 2) |
| signature | 12.7 kB | 128-bit (own verifier) | cited | a standard Raccoon signature on threshold Raccoon's parameters (sections 1.1 and 5.1); threshold Raccoon, section 9 |
| signature | 18.9 kB | 192-bit (own verifier) | cited | a standard Raccoon signature on threshold Raccoon's parameters (sections 1.1 and 5.1); threshold Raccoon, Table 2 |

<a id="pelican"></a>**[Pelican](https://eprint.iacr.org/2024/959)** ([reference](../references.md#pelican))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 923 kB | 16 of 48, 128-bit (own verifier) | computed | broadcast messages, without their authentication; rounds 1, 3 and 4 of Table 2, the whole traffic of a session; Table 2; 56 T + 12.8 + 14 kB at T = 16 |
| bytes online; bytes, online and offline | 118 MB | 1024 of 3072, 192-bit (own verifier) | computed | the whole traffic of a session; Table 2; 115 T + 25.6 + 28.2 kB at T = 1,024 |
| bytes, key generation | 909 kB | 16 of 48, 128-bit (own verifier) | computed | rounds 1 and 3 of Table 2; Table 2; 56 T + 12.8 kB at T = 16 |
| rounds online | 4 | – | cited | the message is an input from round 1 and is first hashed in round 4 (Figures 6 and 7); section 1.3 |
| signatures for one key | $`2^{36}`$ | 16 of 48, 128-bit (own verifier) | cited | 2^36; Table 2 |
| signatures for one key | $`2^{48}`$ | 1024 of 3072, 192-bit (own verifier) | cited | 2^48; Table 2 |
| signature | 12.3 kB | 16 of 48, 128-bit (own verifier) | cited | Table 2 |
| signature | 26.4 kB | 1024 of 3072, 192-bit (own verifier) | cited | Table 2 |
| public key | 12.8 kB | 16 of 48, 128-bit (own verifier) | cited | Table 2 |

<a id="short-sharing"></a>**[short secret sharing](https://eprint.iacr.org/2026/419)**

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| storage | 278 GB | 7 of 60, 128-bit (own verifier), replicated | cited | 259 GiB, an estimate extrapolated beyond the scheme's range; ePrint 2026/2841, Table 1 |
| storage | 716 kB | 7 of 60, 128-bit (own verifier), Vandermonde | cited | 699 KiB, an estimate for the party with the fewest pieces; ePrint 2026/2841, Table 1 |

<a id="sec26"></a>**[short sharing from expanders](https://eprint.iacr.org/2026/2841)** ([reference](../references.md#sec26))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| storage | 6,574 B | 46 of 60, $`f = 6`$, 128-bit (own verifier) | cited | an ideal entropy-coded estimate; the reconstruction threshold is empirical; Table 1 |

<a id="krt24-static"></a>**[stateless three-round threshold Raccoon](https://eprint.iacr.org/2024/1033)** ([reference](../references.md#krt24-static))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 28.2 kB | 128-bit (own verifier) | computed | our sum for any T up to 1,024: the opening and the response, 15,680 + 12,544 bytes; Figure 3; threshold Raccoon, section 9 |
| bytes online | 40.8 kB | 192-bit (own verifier) | computed | our sum for any T up to 1,024, after the first round, which takes no message: the opening and the response, 21,952 + 18,816 bytes; Figure 3; threshold Raccoon, Table 2 |
| bytes, online and offline | 40.8 kB | 192-bit (own verifier) | computed | our sum on threshold Raccoon's parameters, for any T up to 1,024: 48 + 21,952 + 18,816 bytes; section 3.2; threshold Raccoon, Table 2 |
| bytes, online and offline | 28.3 kB | 2 of 3; 3 of 5; 7 of 10; 17 of 25; 67 of 100, 128-bit (own verifier) | computed | our sum on threshold Raccoon's parameters, for any T up to 1,024: 32 + 15,680 + 12,544 bytes, its messages less the row mask and the MAC tags (section 3.2); Unmasking TRaccoon prints 28.2 kB for this form (Table 1) |
| rounds online | 2 | – | computed | Figure 3; three rounds, of which the first takes neither the message nor the signer set |
| rounds offline | 1 | – | computed | Figure 3; as above |
| signatures for one key | $`2^{60}`$ | 128-bit (own verifier) | cited | 2^60, on threshold Raccoon's parameters (its Table 2) |
| signatures for one key | $`2^{64}`$ | 192-bit (own verifier) | cited | 2^64, on threshold Raccoon's parameters (its Table 2) |
| signature | 12.7 kB | 128-bit (own verifier) | cited | the same as threshold Raccoon's, by section 1.1; threshold Raccoon, section 9 |
| signature | 18.9 kB | 192-bit (own verifier) | cited | the same as threshold Raccoon's, by section 1.1; threshold Raccoon, Table 2 |

<a id="thaigis"></a>**[ThAigis-2P](https://eprint.iacr.org/2026/2987)** ([reference](../references.md#thaigis))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| chance of success | 0.92 | parallel 10 | cited | above 0.92 for ten candidates at once, 0.22 to 0.25 for one; abstract |

<a id="thimza"></a>**[Thimza](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/Thimza-PW03.pdf)** ([reference](../references.md#thimza))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 16.7 kB | $`T = 1024`$, 128-bit (own verifier) | cited | all three rounds, of which the first (a hash) can run ahead; 16.3 KiB, which holds for up to 1024 signers at any T; Table 1 and section 4 |
| bytes, online and offline | 16.7 kB | 17 of 25, 128-bit (own verifier) | cited | 16.3 KiB, which does not depend on the threshold; Table 1 and section 4 |
| rounds online | 2 | – | computed | the preview counts three rounds and says that the first round's arithmetic can be prepared while the machine is idle; section 2; three rounds, of which the first takes neither the message nor the signer set |
| rounds offline | 1 | – | computed | section 2; as above |
| time of a party | 2.2 ms | $`T = 4`$, 128-bit (own verifier) | cited | section 4 |
| time of a party | 6.8 ms | $`T = 64`$, 128-bit (own verifier) | cited | one core; section 4 |
| time of a party | 78 ms | $`T = 1024`$, 128-bit (own verifier) | cited | section 4 |
| signature | 13.1 kB | 128-bit (own verifier) | cited | Table 1 (section 3) |
| public key | 3,891 B | 128-bit (own verifier) | cited | Table 1 (section 3) |

<a id="unmasking-traccoon"></a>**[Unmasking TRaccoon](https://eprint.iacr.org/2025/849)** ([reference](../references.md#unmasking-traccoon))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 31.4 kB | second set, not compatible with threshold Raccoon, 128-bit (own verifier) | cited | signing, when nobody cheats, for 2^60 signatures; Table 3 |
| bytes, online and offline | 28.2 kB | 128-bit (own verifier) | cited | signing, when nobody cheats, for any T up to 1,024 and 2^50 signatures; a failure adds an estimated 60 + 6.4 T kB per signer; Tables 1 and 3; slide 45 of the Crypto 2025 talk |
| rounds online | 3 | – | cited | three rounds (abstract); the first algorithm takes neither message nor signer set (Figure 4), as in the stateless form above, and we count it as online since the paper's games take both at that round; the protocol that names a cheater runs only after a failure |
| signatures for one key | $`2^{50}`$ | 128-bit (own verifier) | cited | 2^50, the set that is compatible with threshold Raccoon; Tables 1 and 3 |
| signatures for one key | $`2^{60}`$ | second set, not compatible with threshold Raccoon, 128-bit (own verifier) | cited | 2^60; Table 3 |
| signature | 12.7 kB | 128-bit (own verifier) | cited | Table 1 and slide 45 of the Crypto 2025 talk; Table 3 prints 12.4 kB |
| signature | 14.9 kB | second set, not compatible with threshold Raccoon, 128-bit (own verifier) | cited | Table 3 |

## Other verifiers: two rounds and multisignatures

<a id="hermine"></a>**[Hermine](https://eprint.iacr.org/2026/419)** ([reference](../references.md#hermine))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 20 kB | $`N = 16`$, 128-bit | cited | Table 3; read as in the next row |
| bytes offline | 53.2 kB | $`N = 16`$, 128-bit | cited | Table 3; we read its last two columns by size as the first message and the response |
| bytes, online and offline | 153 kB | $`N = 16`$, 192-bit | computed | 48-bit modulus, T up to 8; Table 3; 122,880 + 29,952 bytes |
| bytes, online and offline | 73.2 kB | $`N = 16`$, 128-bit | cited | both rounds, for each party, from a set for N up to 16 and T up to 8 (section 7); we know no set for 17 of 25; Table 1, and the row of Table 3 adds to the same 73,216 B |
| bytes, online and offline | 74.2 kB | 64 of 64, 128-bit | cited | 72.5 KiB, as measured by Thimza's authors with their own code; Thimza preview, Table 1 |
| rounds online | 1 | – | cited | preview writeup, section 1 |
| rounds offline | 1 | – | cited | preview writeup, section 1 |
| storage | 716 kB | 7 of 60, 128-bit | computed | a lower bound on secret shares, extrapolated by LaTSEC's authors; LaTSEC (ePrint 2026/2948), Table 1; 699 KiB x 1,024 |
| largest $`N`$ | 64 | – | cited | the design target in the abstract; section 7 sets parameters for N up to 16 and T up to 8, and the benchmarks run up to 64 of 64 |
| signatures for one key | $`2^{27}`$ | sets with a 30-bit modulus | cited | rows for 192 and 256 bits, and 2^28 at 128 bits, with shorter signatures (4,832 B at 128 bits); Table 3 |
| signatures for one key | $`2^{64}`$ | sets with a 48-bit modulus | cited | rows for 192 and 256 bits; Table 3 |
| signatures for one key | $`2^{60}`$ | the set with a 48-bit modulus, 128-bit | cited | 2^60, the set of the 11.3 kB signature; Table 3 |
| signature | 11.3 kB | 8 of 16, 128-bit | cited | 48-bit modulus; Table 3; 11.3 kB in Table 1 |
| signature | 16.9 kB | 8 of 16, 192-bit | cited | 48-bit modulus; Table 3 |
| public key | 2,816 B | 128-bit | cited | 48-bit modulus; Table 3 |
| count | 1,024 | refreshes of one key, 48-bit modulus, 128-bit | cited | 2^10, and 2^14 at 192 and 256 bits; Table 3, whose third column we read as the bound on refreshes of Table 2 |

<a id="kettle"></a>**[Kettle](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/Kettle-PW03.pdf)** ([reference](../references.md#kettle))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 1,900 B | $`N = 1023`$, 128-bit (HAWK-1024), honest | cited | section 4 |
| bytes offline | 36.6 MB | $`N = 1023`$, 128-bit (HAWK-1024), honest | cited | section 4 |
| rounds online | 2 | – | cited | 3 in the form with linear offline traffic; section 4 |
| rounds offline | 10 | – | cited | section 4 |
| signature | 1,221 B | $`N = 1023`$, 128-bit (HAWK-1024) | cited | section 4 |

<a id="oriole"></a>**[Oriole](https://eprint.iacr.org/2026/793)** ([reference](../references.md#oriole))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 214 kB | $`N = 1024`$, 128-bit | cited | both rounds; Figure 12, our reading of the column |
| rounds online | 1 | – | cited | abstract |
| rounds offline | 1 | – | cited | abstract |
| signatures for one key | $`2^{60}`$ | – | cited | section 4.6 |
| signature | 160 kB | $`N = 1024`$, 128-bit | cited | Figure 12; section 1 |
| public key | 1.92 MB | $`N = 1024`$, 128-bit | cited | Figure 12, our reading of the column |

<a id="ringtail"></a>**[Ringtail](https://eprint.iacr.org/2024/1113)** ([reference](../references.md#ringtail))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 10.8 kB | $`T = 1024`$, 128-bit | cited | holds for up to 1024 signers; Table 3 |
| bytes online | 14.7 kB | $`T = 1024`$, 192-bit | computed | our count for any T up to 1,024: 5 ring elements of 512 coefficients at 46 bits; Table 2 |
| bytes, online and offline | 613 kB | 2 of 3; 3 of 5; 7 of 10; 17 of 25, 128-bit | computed | the paper's formula, 612,864 + 16 T bytes for both rounds, at each T; 614 kB at 67 of 100; Table 3 |
| bytes, online and offline | 629 kB | $`T = 1024`$, 128-bit | computed | the paper's formula, 612,864 + 16 T bytes for both rounds, at this T; Table 3 |
| bytes, online and offline | 774 kB | $`T = 1024`$, 192-bit | computed | our count for both rounds and any T up to 1,024, without the MAC tags: 6 x 43 + 5 ring elements of 512 coefficients at 46 bits (Table 2); the same count for the 128-bit set, 8 x 49 + 7 elements of 256 coefficients at 48 bits, gives the 612,864 bytes of Table 3 |
| rounds online | 1 | – | cited | abstract |
| rounds offline | 1 | – | cited | abstract |
| time of a party | 156 ms | $`T = 4`$, 128-bit, one core, AWS c5.4xlarge | computed | both rounds, 18.995 + 131.944 + 4.601 ms, of which the last follows the message; Table 4 |
| time of a party | 208 ms | $`T = 16`$, 128-bit, one core, AWS c5.4xlarge | computed | both rounds, 29.084 + 164.646 + 13.904 ms, of which the last follows the message; Table 4 |
| time of a party | 440 ms | $`T = 64`$, 128-bit, one core, AWS c5.4xlarge | computed | both rounds, 73.684 + 313.938 + 52.036 ms, of which the last follows the message; Table 4 |
| time of a party | 4.72 s | $`T = 1024`$, 128-bit, one core, AWS c5.4xlarge | computed | both rounds, 978.182 + 2949.853 + 794.288 ms, of which the last follows the message; Table 4 |
| time to verify | 1.33 ms | 128-bit, one core, AWS c5.4xlarge | cited | 1.33 to 1.63 ms over the rows; Table 4 |
| largest $`T`$ | 1,024 | – | cited | abstract |
| signatures for one key | $`2^{60}`$ | – | cited | section 1.1 |
| signature | 20.4 kB | $`T = 1024`$, 192-bit | cited | printed as 19.9 KB, in KiB: Table 3 gives 13,702 B for the 13.4 KB of Table 2; Table 2 |
| signature | 13.7 kB | $`T = 1024`$, 128-bit | cited | holds for up to 1024 signers; 13.4 KB in the abstract; Table 3 |
| public key | 4,608 B | $`T = 1024`$, 128-bit | cited | Table 3 |

<a id="tanuki"></a>**[Tanuki](https://eprint.iacr.org/2024/496)** ([reference](../references.md#tanuki))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 28.7 kB | $`T = 1024`$, 128-bit, March 2024 | cited | the version of March 2024, whose last round still sends a mask: printed as 28 KB, in KiB, when the coordinator already holds the commitments, and 225 KB otherwise; Table 2 |
| bytes online | 38.4 kB | $`T = 1024`$, 192-bit, March 2024 | cited | the version of March 2024: printed as 37.5 KB, in KiB, and 300 KB when the commitments travel online (Table 2); the Crypto 2024 version prints 19 KB (section 8.3) |
| bytes online | 14.4 kB | $`T = 1024`$, 128-bit | cited | holds for up to 1024 signers; as printed in Ringtail, Table 3; the authors' Crypto 2024 version prints 14 KB (section 8.3) |
| bytes offline | 267 kB | $`T = 1024`$, 128-bit | cited | printed as 261 KB, in KiB; Table 2 |
| bytes offline | 452 kB | $`T = 1024`$, 192-bit | cited | printed as 441 KB, in KiB; Table 2 |
| bytes, online and offline | 282 kB | 17 of 25, 128-bit | cited | both rounds, from a set for any T up to 1,024; as printed in Ringtail, Table 3, for the scheme of Espitau, Katsumata and Takemure |
| bytes, online and offline | 296 kB | $`T = 1024`$, 128-bit, March 2024 | computed | the version of March 2024, whose last round still sends a mask: 267,264 ahead and 28,672 online; ePrint 2024/496, Table 2 |
| bytes, online and offline | 282 kB | $`T = 1024`$, 128-bit | cited | both rounds; holds for up to 1024 signers; as printed in Ringtail, Table 3, for the scheme of Espitau, Katsumata and Takemure |
| rounds online | 1 | – | cited | abstract |
| rounds offline | 1 | – | cited | abstract |
| largest $`T`$ | 1,024 | – | cited | the caption of the size table (section 8.3) |
| signatures for one key | $`2^{59}`$ | – | cited | 2^59 by the caption of the size table in the Crypto 2024 version (section 8.3); 2^60 in the version of March 2024 |
| signature | 14.8 kB | $`T = 1024`$, 192-bit | cited | printed as 14.5 KB, in KiB; Table 2 |
| signature | 11.1 kB | $`T = 1024`$, 128-bit | cited | holds for up to 1024 signers; printed as 10.8 KB, which the paper counts in KiB (section 8.3); Ringtail's Table 3 gives the same 11,059 B; ePrint 2024/496, Table 2 |
| public key | 5,632 B | $`T = 1024`$, 128-bit | cited | printed as 5.5 KB, in KiB; Table 2 |

<a id="zt25"></a>**[Zhu and Tessaro's proof](https://eprint.iacr.org/2025/436)** ([reference](../references.md#zt25))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 1.01 MB | $`N = 1024`$, 192-bit | cited | at ring degree 512, 27 nonces, challenge weight 64; thesis, Figure 13.5 |
| bytes, online and offline | 767 kB | $`N = 1024`$, 128-bit | cited | both rounds; at ring degree 512, 27 nonces, challenge weight 64; thesis, Figure 13.5 |
| rounds online | 1 | – | cited | the scheme of Espitau, Katsumata and Takemure; thesis, section 13.2 |
| rounds offline | 1 | – | cited | as above |
| signatures for one key | $`2^{60}`$ | 128-bit | computed | at 2^60 the rule for the nonce's width (thesis, section 13.2.2) gives the width 2^52.6 of Figure 13.5 ([the rule](../proofs/room-for-two-rounds.md#3-zhu-and-tessaros-rule), [the check](../code/calc/published/room.py)) |
| signature | 42.9 kB | $`N = 1024`$, 192-bit | cited | at ring degree 512, 27 nonces, challenge weight 64; thesis, Figure 13.5 |
| signature | 30.9 kB | $`N = 1024`$, 128-bit | cited | at ring degree 512, 27 nonces, challenge weight 64; thesis, Figure 13.5 |
| public key | 8,720 B | $`N = 1024`$, 128-bit | cited | at ring degree 512, 27 nonces, challenge weight 64; thesis, Figure 13.5 |

<a id="aker"></a>**[Aker](https://eprint.iacr.org/2026/2899)** ([reference](../references.md#aker))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 2.09 s | 2 of 2, SLH-DSA-SHAKE-128f | cited | online signing between two single-GPU servers over the Internet; 760 ms with a lower signature limit; abstract |

<a id="adp24"></a>**[Alkadri, Döttling and Pu](https://eprint.iacr.org/2024/449)** ([reference](../references.md#adp24))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 25 kB | 7 of 7, 128-bit | cited | three rounds, with restarts set to 2^-25 for each signer; Tables 1 and 3 |
| bytes, key generation | 7,000 B | 7 of 7, 128-bit | cited | Table 1 |
| rounds online | 2 | – | computed | three rounds by the paper, of which the first takes no message and can run ahead; section 1.2 |
| rounds offline | 1 | – | computed | as above |
| time of a party | 41 ms | 7 of 7, 128-bit | cited | Table 1 |
| time to verify | 2 ms | 7 of 7, 128-bit | cited | Table 1 |
| signature | 12 kB | 7 of 7, 128-bit | cited | Table 1 |
| public key | 7,000 B | 7 of 7, 128-bit | cited | Table 1 |

<a id="atmaca"></a>**[ATMACA](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/ATMACA-PW03.pdf)** ([reference](../references.md#atmaca))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 6 MB | $`T = 3`$, Falcon-512 | computed | our division of the authors' estimate, 18 MB for three parties, by three; one attempt, which passes with probability 0.999; preprocessing aside; section 4 |
| rounds online | 180 | Falcon-512 | estimated | an upper estimate of the mean, for one attempt; Table 1 |

<a id="catz24"></a>**[Chairattana-Apirom, Tessaro and Zhu](https://eprint.iacr.org/2024/467)** ([reference](../references.md#catz24))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 1.49 MB | $`N = 5`$, 128-bit, original | cited | both rounds; the paper's own set for five parties; Figure 7 and the text beside it |
| bytes, online and offline | 1.24 MB | $`N = 32`$, 128-bit, AOM-MISIS | cited | both rounds, at the parameters of Zhu and Tessaro's later proof; Zhu's thesis, Figure 13.3 |
| bytes, online and offline | 2.02 MB | $`N = 32`$, 128-bit, original | cited | both rounds; as printed in Zhu's thesis, Figure 13.3 |
| rounds online | 1 | – | cited | abstract |
| rounds offline | 1 | – | cited | abstract |
| signatures for one key | $`2^{64}`$ | 128-bit, original | cited | 2^64; section 1 |
| signature | 258 kB | $`N = 5`$, 128-bit, original | cited | the paper's own set for five parties; Figure 7 and the text beside it |
| signature | 440 kB | $`N = 32`$, 128-bit, original | cited | Zhu's thesis, Figure 13.3 |
| signature | 144 kB | $`N = 32`$, 128-bit, AOM-MISIS | cited | Zhu's thesis, Figure 13.3 |
| public key | 47.5 kB | $`N = 5`$, 128-bit, original | cited | the paper's own set for five parties; Figure 7 and the text beside it |

<a id="dott"></a>**[DOTT](https://eprint.iacr.org/2020/1110)** ([reference](../references.md#dott))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 2.54 MB | 7 of 7, 128-bit | cited | as priced by Alkadri, Döttling and Pu; ePrint 2024/449, Table 1 |
| bytes, online and offline | 2.54 MB | 7 of 7, 128-bit | cited | as priced by Alkadri, Döttling and Pu, whose parameters expect 3 attempts; ePrint 2024/449, Tables 1 and 3; the paper itself prints no sizes |
| rounds online | 2 | one attempt | cited | for one attempt, of about 3 expected (section 3.2); abstract |
| signature | 2.54 MB | 7 of 7, 128-bit | cited | as priced in ePrint 2024/449, Table 1 |
| public key | 21 kB | 7 of 7, 128-bit | cited | ePrint 2024/449, Table 1 |

<a id="dualms"></a>**[DualMS](https://eprint.iacr.org/2023/263)** ([reference](../references.md#dualms))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 53 kB | 7 of 7, 128-bit | cited | as priced by Alkadri, Döttling and Pu, whose parameters expect 3 attempts; ePrint 2024/449, Tables 1 and 3 |
| rounds online | 2 | one attempt | cited | for one attempt; abstract |
| signature | 25 kB | $`N = 7`$, 128-bit | cited | as priced in ePrint 2024/449, Table 1 |
| signature | 25.3 kB | $`N = 32`$, about 120-bit | cited | 19.72 KB by the count of DualMS 2.0; Table 2 |
| signature | 38.2 kB | $`N = 1024`$, about 128-bit | cited | 30.91 KB by the count of DualMS 2.0; Table 2 |
| public key | 6,750 B | $`N = 32`$, about 120-bit | cited | 6.94 KB by the count of DualMS 2.0; Table 2 |

<a id="dualms-2"></a>**[DualMS 2.0](https://eprint.iacr.org/2026/1941)** ([reference](../references.md#dualms-2))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 19.4 kB | 32 of 32, one attempt, 128-bit | computed | our sum for one attempt: a first message of 6.78 KB and a response of 12.59 KB; about 5 attempts are expected; Table 1 and section 1.1 |
| bytes online | 28 kB | 1024 of 1024, one attempt, 128-bit | computed | our sum for one attempt: 10.00 KB and 18.02 KB; about 5 attempts are expected; Table 1 and section 1.1 |
| rounds online | 2 | one attempt | cited | for one attempt; abstract |
| signature | 8,860 B | $`N = 32`$, 128-bit | cited | abstract |
| signature | 11.6 kB | $`N = 1024`$, 128-bit | cited | abstract |
| public key | 4,380 B | $`N = 32`$, 128-bit | cited | aggregated key; abstract |

<a id="latsec"></a>**[LaTSEC](https://eprint.iacr.org/2026/2948)** ([reference](../references.md#latsec))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 61.6 kB | 46 of 60, $`f = 6`$, 128-bit | cited | three rounds; Table 1 |
| bytes, online and offline | 59.8 kB | 26 of 40, $`f = 5`$, 128-bit | cited | three rounds; printed as 58.408 KiB; Table 5 |
| bytes, online and offline | 61.6 kB | 46 of 60, $`f = 6`$, 128-bit | cited | three rounds; the authors' estimate, 60.1 KiB, and 59.99 KiB measured; Tables 1, 5 and 6 |
| rounds online | 3 | – | cited | three rounds; section 3 |
| time of a party | 7.6 ms | 46 of 60, $`f = 6`$, 128-bit | cited | section 8.4 |
| storage | 14.6 kB | 46 of 60, $`f = 6`$, 128-bit | computed | 14.3 KiB of secret share; abstract; 14.3 x 1,024 |
| time to verify | 0.76 ms | 46 of 60, $`f = 6`$, 128-bit | cited | one core; section 8.4 |
| signatures for one key | $`2^{62}`$ | 128-bit | cited | 2^62; Table 4 |
| signature | 43.6 kB | 46 of 60, $`f = 6`$, 128-bit | cited | the authors' worst-case estimate; their prototype averages 37.8 KiB; Table 1 and section 1 |

<a id="musig-l"></a>**[MuSig-L](https://eprint.iacr.org/2022/1036)** ([reference](../references.md#musig-l))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 1 | – | cited | for one attempt; title; section 1 |
| signature | 95.3 kB | $`N = 32`$, about 120-bit | cited | as priced in DualMS, Table 2 |
| signature | 104 kB | $`N = 1024`$, about 120-bit | cited | as priced in DualMS, Table 2 |
| public key | 24 kB | $`N = 32`$, about 120-bit | cited | DualMS, Table 2 |

<a id="olingo"></a>**[Olingo](https://eprint.iacr.org/2025/1789)** ([reference](../references.md#olingo))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 76 kB | $`N = 1024`$, optimistic, 128-bit, sequential | cited | the last round, whose proof follows only a failure; holds for up to 1024 parties; abstract, sections 1 and 7.4 |
| bytes online | 142 kB | $`N = 1024`$, 128-bit, sequential | cited | the last round, with a LaBRADOR proof; Table 4 prints 563 kB online with the proofs as built; holds for up to 1024 parties; section 1 |
| bytes, online and offline | 852 kB | $`N = 1024`$, 128-bit | cited | all three rounds, with all proofs; holds for up to 1024 parties; abstract and section 1 |
| bytes, online and offline | 786 kB | $`N = 1024`$, optimistic, 128-bit | computed | our sum: 852 kB less the 66 kB proof of the last round, which follows only a failure; this follows section 1, which pairs 852 kB with 142 kB online; Table 4 prints 563 kB online beside it, which LaBRADOR brings down to 76 + 66 kB by the authors' remark there, and on that pairing the sum would be 365 kB; sections 1 and 7.4, Table 4 |
| rounds online | 1 | sequential | cited | printed as 2 + 1 (0 + 3); the proof takes the message as known from the second round; Table 1 and the remark after Theorem 7 |
| rounds online | 3 | concurrent | cited | read from 2 + 1 (0 + 3) and the text beside it; Table 1 |
| rounds offline | 2 | sequential | cited | Table 1 |
| signatures for one key | $`2^{60}`$ | – | cited | abstract |
| signature | 11.3 kB | $`N = 1024`$, 128-bit | cited | holds for up to 1024 parties; abstract |
| public key | 4,400 B | $`N = 1024`$, 128-bit | cited | abstract |

<a id="share-mayo"></a>**[Share the MAYO](https://eprint.iacr.org/2024/1960)** ([reference](../references.md#share-mayo))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 9 | – | cited | about 9, as counted in Vinaigrette's preview, section 1 |

<a id="talh"></a>**[TALH and ASPEN](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/TALH-PW03.pdf)** ([reference](../references.md#talh))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 3 | TALH | cited | one for ASPEN; abstract |
| signatures for one key | $`2^{20}`$ | SLH-DSA verifier | cited | 2^10 to 2^20, against 2^64 for SLH-DSA; section 1 |

<a id="talong"></a>**[TalonG](https://eprint.iacr.org/2026/303)** ([reference](../references.md#talong))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 26.9 kB | $`T = 1024`$, 128-bit | cited | both rounds, which follow the message; abstract and Table 1 |
| rounds online | 2 | – | cited | section 1 |
| time of a party | 1.04 ms | $`T = 4`$, 128-bit | cited | column DSign; Table 4 |
| time of a party | 2.97 ms | $`T = 16`$, 128-bit | cited | column DSign; Table 4 |
| time of a party | 9.45 ms | $`T = 64`$, 128-bit | cited | column DSign; Table 4 |
| time of a party | 141 ms | $`T = 1024`$, 128-bit | cited | column DSign; Table 4 |
| signatures for one key | $`2^{60}`$ | 128-bit | cited | 2^60 signing and hash queries; Table 3 |
| signature | 17.7 kB | $`T = 1024`$, 128-bit | cited | abstract |
| public key | 2,000 B | $`T = 1024`$, 128-bit | cited | abstract |

<a id="tang23"></a>**[Tang, Pang, Chen and Zhang](https://eprint.iacr.org/2024/1067)** ([reference](../references.md#tang23))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 5.02 MB | 123-bit | computed | our product: 1.417 MB for one attempt, in units of 2^20 bytes, times 3.38 attempts; the table's formula has no term in the number of parties; preprocessing aside; Tables 3 and 4 |
| bytes online | 1.49 MB | one attempt, 123-bit | cited | printed as 1.417 MB, in units of 2^20 bytes; the table's formula has no term in the number of parties; preprocessing aside; Table 3 |
| bytes, key generation | 23.6 kB | 123-bit | cited | printed as 23 KB, in units of 1,024 B: the table's formula 4 nq K bits gives 23,552 B; Table 2 |
| rounds online | 50.7 | 123-bit | computed | our product: 15 rounds for one attempt, times 3.38 attempts in sequence; Tables 3 and 4 |
| rounds online | 15 | one attempt, 123-bit | cited | for one attempt; Table 3 |
| elapsed time | 500 ms | $`T = 2`$, 123-bit | cited | online phase; abstract |
| elapsed time | 7.3 s | $`T = 12`$, 123-bit | cited | online phase; abstract |

<a id="garg26"></a>**[threshold Falcon](https://eprint.iacr.org/2026/1300)** ([reference](../references.md#garg26))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 16 MB | 3 of 3, $`f = 1`$, Falcon-512, passive, honest majority | cited | online signing, amortized over 10 signatures; the figure may count one party or all of them; section 8.2 (Table 3 of the copy we read prints 2,131.51 MB for this setting) |
| bytes online | 163 MB | 4 of 4, Falcon-512 | cited | online signing, amortized over 2,000 signatures; one party's, by our reading, since Table 3 grows about as $`N - 1`$ and section 8.2 calls the traffic of a party linear |
| rounds online | 6,189 | Falcon-512 | cited | all but one corrupt, amortized over 2,000 signatures; not optimized for rounds; evaluation |
| rounds online | 4,643 | 3 of 3, $`f = 1`$, Falcon-512, passive, honest majority | cited | total rounds for 10 signatures; sections 8.2 and 8.3 |
| elapsed time | 3.45 s | 3 of 3, $`f = 1`$, Falcon-512, passive, honest majority | cited | online signing, amortized over 10 signatures; section 8.2 |
| elapsed time | 7.66 s | 4 of 4, Falcon-512 | cited | online signing, amortized over 2,000 signatures; Table 3 |

<a id="tsith"></a>**[Threshold Signatures in the Head](https://eprint.iacr.org/2026/1125)** ([reference](../references.md#tsith))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 24.4 kB | 128-bit, AES, 248 leaves | cited | after the message; preview, Table 1 |
| bytes, online and offline | 508 kB | 128-bit, AES, 248 leaves | cited | presigning and signing, without the phase that makes Beaver triples; preview, Table 1 |
| largest $`N`$ | 256 | – | cited | the planned limit, from Shamir sharing over GF(256); preview, section 2 |
| largest $`T`$ | 64 | – | cited | the planned limit, which an implementation may lower; preview, section 2 |
| signature | 33.4 kB | $`T = 17`$, 128-bit, AES, 248 leaves | computed | the paper's formula, 22.54 + 0.64 T kB, at this T; larger trees give shorter signatures for more traffic; preview, Table 1 |

<a id="fjj26"></a>**[threshold signatures with identifiable abort from one-way functions](https://eprint.iacr.org/2026/2238)** ([reference](../references.md#fjj26))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 4 | majority-vote bulletin board | cited | each signer sends one message; abstract |

<a id="topcoat"></a>**[TOPCOAT](https://link.springer.com/article/10.1007/s10791-024-09449-2)** ([reference](../references.md#topcoat))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 35.3 kB | 2 of 2, one run, 128-bit (TOPCOAT-256) | cited | one run of the three rounds, for one party; Table 4 |
| rounds online | 3 | one run | cited | for one run; abstract and Table 4 |
| signature | 9,880 B | 2 of 2, TOPCOAT-256, at least 128 bits by its own estimate | cited | 9.88 KB as printed, with a 1.39 KB public key; the abstract rounds it to about 10 KB in 3 rounds; abstract and conclusion |

<a id="tweed"></a>**[Tweed](https://eprint.iacr.org/2026/417)** ([reference](../references.md#tweed))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 177 kB | $`N = 1024`$, 128-bit | cited | both rounds, which follow the message; Figure 8 |
| rounds online | 2 | – | cited | section 1 |
| signatures for one key | $`2^{60}`$ | – | cited | concrete parameters |
| signature | 177 kB | $`N = 1024`$, 128-bit | cited | Figure 8 |
| public key | 68 kB | $`N = 1024`$, 128-bit | cited | Figure 8 |

## Aggregation by proofs

<a id="zz26"></a>**[Zhang and Zhang's ML-DSA aggregate](https://eprint.iacr.org/2026/2936)** ([reference](../references.md#zz26))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 2.68 s | 32768 of 32768, ML-DSA-44, 16 AMD Zen 5 cores, AVX2 | cited | abstract (prover) |
| elapsed time | 4.13 s | 32768 of 32768, ML-DSA-87, 16 AMD Zen 5 cores, AVX2 | cited | abstract (prover) |
| bytes verified | 2.71 MB | 32768 of 32768, ML-DSA-87 | computed | abstract (82.7 bytes per signature; the count is read from the sentence before); 82.7 B x 32,768 |
| bytes verified | 1.61 MB | 32768 of 32768, ML-DSA-44 | computed | abstract (49.2 bytes per signature); 49.2 B x 32,768 |

<a id="aerie"></a>**[Aerie](https://eprint.iacr.org/2026/2501)** ([reference](../references.md#aerie))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 130 ms | 1024 of 1024, Falcon-512, Apple M4 Max, 16 threads | cited | Table 2 (prover) |
| elapsed time | 650 ms | 32768 of 32768, Falcon-512, Apple M4 Max, 16 threads | cited | Table 2 (prover) |
| bytes verified | 104 kB | 1024 of 1024, Falcon-512 | cited | Table 2 (101.8 KiB, one salt per signature) |
| bytes verified | 105 kB | 1024 of 1024, Falcon-1024 | cited | Table 3 (102.8 KiB, one salt per signature) |
| bytes verified | 63.3 kB | 1024 of 1024, one common salt, Falcon-512 | cited | Table 2 (61.8 KiB, the authors' estimate); section C.7 |
| bytes verified | 1.38 MB | 32768 of 32768, Falcon-512 | cited | Table 2 (1,346.4 KiB with one salt per signature; 66.4 KiB is the estimated size with one common salt) |
| time to verify | 5.5 ms | 1024 of 1024, Falcon-512, Apple M4 Max, one thread | cited | Table 2 |
| time to verify | 53.6 ms | 32768 of 32768, Falcon-512, Apple M4 Max, one thread | cited | Table 2 |
| largest $`N`$ | 65,536 | Falcon-512 | cited | Theorem 5.9 (supported batch sizes) |
| loss | 40 bits | an upper bound on the runs of the prover by the extractor, beside the factor Q + 2, Falcon-512 and Falcon-1024 | cited | Theorem 5.9 and footnote 3 (K under 2^39.7 over all supported sets, and at most 2^38 at 1,024 Falcon-512 signatures) |

<a id="zkvm-route"></a>**[general-purpose zkVMs](https://eprint.iacr.org/2026/2423)** ([reference](../references.md#zkvm-route))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 22.1 s | 1 of 1, SP1 prover network, Groth16 wrap, ML-DSA-65 | cited | Kota's post on an NTT gadget for SP1, results (Groth16 proof in 22.07 s on the SP1 prover network); the post does not tie this run to its profile of 5,625,411 cycles |
| elapsed time | 792 ms | 1 of 1, Magnetar, ML-DSA-65, 12 cores, Apple M4 Max | computed | rough: 731 to 865 ms over the printed range; the count exceeds the 2^22 cycles at which the rate is stated, and the rows of the post's table add up to 1.1 million cycles, not to its total; Magnetar, abstract of the first version (6.5 to 7.7 million cycles per second; as revised, 7.2 to 8.7, and 9.5 to 12.8 optimized); the guest's count is SP1's; 5,625,411 cycles / 7.1 million per second |
| bytes verified | 260 B | 1 of 1, SP1 prover network, Groth16 wrap, ML-DSA-65 | cited | Kota's post; the wrap is not post-quantum |
| bytes verified | 614 kB | 1 of 1, Magnetar, 120 bits | cited | about 600 KiB for 2^22 cycles of any program; ePrint 2026/2423, abstract |

<a id="geode"></a>**[Geode archive certificates](https://eprint.iacr.org/2026/2739)** ([reference](../references.md#geode))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 660 s | 65536 of 65536, best case of 11 to 33 minutes, ML-DSA-87 | cited | README (faster prover, partly disk-bound) |
| bytes verified | 8.32 MB | 65536 of 65536, ML-DSA-87, unique decoding | computed | abstract (126.89 bytes per signature); 126.89 B x 65,536 |
| bytes verified | 6.82 MB | 65536 of 65536, ML-DSA-87, Johnson | computed | abstract (104.09 bytes per signature; classical bound only); 104.09 B x 65,536 |

<a id="hash-outside"></a>**hash outside the proof**

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 40 B | $`T = 1`$, added by each signature, Falcon-512 | cited | Aardal et al., Table 2 of the first version (salt of 320 bits) |
| bytes verified | 768 B | $`T = 1`$, added by each signature, ML-DSA-65 | computed | FIPS 204, Algorithm 28 (w1Encode); 6 x 256 coefficients x 4 bits / 8 |

<a id="labrador-falcon"></a>**[LaBRADOR aggregation of Falcon](https://eprint.iacr.org/2024/311)** ([reference](../references.md#labrador-falcon))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 5.96 s | 10000 of 10000, LaZer, Falcon-512, one core, Intel i5-11400H | cited | ethresear.ch 22282, results table (prover) |
| bytes verified | 73 kB | 500 of 500, without salts, Falcon-512, 121 bits | cited | revision of August 2024, Table 1 (estimate) |
| bytes verified | 93 kB | 500 of 500, Falcon-512, 121 bits | cited | revision of August 2024, Table 1 (estimate, salts included) |
| bytes verified | 122 kB | 1024 of 1024, Falcon-512, 121 bits | cited | revision of August 2024, Table 2 (estimate, salts included) |
| bytes verified | 474 kB | 10000 of 10000, LaZer, Falcon-512 | computed | Nevado, Kim, Stopar, ethresear.ch 22282, results table; 74.07 KB of proof, read as 1,000 bytes per KB (the post does not say), + 10,000 x 40 B of salts |
| time to verify | 2.65 s | 10000 of 10000, LaZer, Falcon-512, one core, Intel i5-11400H | cited | ethresear.ch 22282, results table |

<a id="fpr26"></a>**[Feneuil, Provin and Rivain's proof of an ML-DSA signature](https://eprint.iacr.org/2026/2961)** ([reference](../references.md#fpr26))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 2 s | 1 of 1, prototype, partly Python, ML-DSA-44 | cited | abstract |
| bytes verified | 87 kB | 1 of 1, ML-DSA-44 | cited | abstract |

<a id="flock"></a>**[Flock](https://eprint.iacr.org/2026/1329)** ([reference](../references.md#flock))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 395 kB | about 2^14 Keccak permutations, 100 bits | cited | Table 4, fast variant (386 KiB); the slim variant has 200 KiB |
| time to verify | 5.8 ms | about 2^14 Keccak permutations, 100 bits | cited | Table 4, fast variant, one thread |

<a id="gordiehowe"></a>**[GordieHowe](https://eprint.iacr.org/2026/2615)** ([reference](../references.md#gordiehowe))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 87.3 ms | 1 of 1, ML-DSA-44 | cited | abstract |
| bytes verified | 562 kB | 1 of 1, ML-DSA-44 | cited | abstract (549 KiB, at least 116 bits against quantum adversaries) |

<a id="hekate"></a>**[Hekate](https://github.com/oumuamua-labs/hekate)** ([reference](../references.md#hekate))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 433 ms | 1 of 1, ML-DSA-65, Apple M3 Max, 16 cores | cited | benchmarks page (433 and 478 ms) |
| bytes verified | 1.21 MB | 1 of 1, ML-DSA-65 | cited | benchmarks page (1,180 and 1,575 KiB in its two settings) |
| time to verify | 7.8 ms | 1 of 1, ML-DSA-65, Apple M3 Max, 16 cores | cited | benchmarks page (7.8 and 10.1 ms) |
| largest $`N`$ | 256 | ML-DSA-65 | cited | documentation, What the proof states (227 at ML-DSA-87) |

<a id="longfellow"></a>**[Longfellow](https://eprint.iacr.org/2024/2010)** ([reference](../references.md#longfellow))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 858 ms | 1 of 1, ML-DSA-44, Apple M4 | cited | IETF 125 CFRG slides, slide 14 |

<a id="loquat"></a>**[Loquat](https://eprint.iacr.org/2024/868)** ([reference](../references.md#loquat))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 420 s | 32 of 32, Aurora | cited | about 7 minutes by the abstract; Table 5 prints 160 s |
| bytes verified | 145 kB | 16 of 16, Fractal, recursive | cited | measured for 16 signatures in one proof within 28 GB, and estimated as a constant size under recursion; abstract, Tables 2 and 5 |
| bytes verified | 197 kB | 32 of 32, Aurora | cited | abstract (197 KB, read as 1,000 bytes per KB) |
| time to verify | 66 s | 32 of 32, Aurora | cited | abstract; Table 5 prints 20 s |
| signature | 46 kB | 1 of 1 | cited | one signature at the 100-bit setting; abstract and Table 3 |

<a id="orthus"></a>**[Orthus](https://eprint.iacr.org/2026/398)** ([reference](../references.md#orthus))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 2.66 s | 8192 of 8192, Falcon-512, one core, AMD Ryzen 9 9900X | cited | prover, as measured in Aerie, Table 6 |
| bytes verified | 113 kB | 8192 of 8192, one common salt, Falcon-512 | cited | 109.9 KiB as measured in Aerie, Table 6; the authors' note gives 110 to 115 KB |
| bytes verified | 117 kB | 65536 of 65536, one common salt, Falcon-512 | cited | 114.7 KiB as measured in Aerie, Table 6 |
| time to verify | 772 ms | 8192 of 8192, Falcon-512, one core, AMD Ryzen 9 9900X | cited | as measured in Aerie, Table 6 |

<a id="pqscale"></a>**[PQScale](https://uploads-ssl.webflow.com/642374103c1677f8f335c581/64771752dbe6933ceb1d712b_PQScale.pdf)** ([reference](../references.md#pqscale))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 94 kB | 1722 of 1722, Falcon | cited | about 94 KB; the cited post |

<a id="ts23"></a>**[Tomita and Shikata's aggregate](https://eprint.iacr.org/2023/471)** ([reference](../references.md#ts23))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 63.5 kB | 1024 of 1024, 128 bits, by the authors | cited | Table 2 (63.48 KB, an estimate, read as 1,000 bytes per KB) |
| bytes verified | 132 kB | 1048576 of 1048576, 128 bits, by the authors | cited | Table 2 (131.54 KB, an estimate) |
| signature | 6,300 B | 1 of 1, 128 bits, by the authors | cited | one signer's signature; Table 7 |
| public key | 583 kB | 1 of 1, 128 bits, by the authors | computed | the matrix B alone: 9 x 270 ring elements x 64 coefficients x 30 bits / 8; Table 6 |

## Multisignatures, sampling and chains

<a id="bcd"></a>**[Boneh-Chen-Datta synchronous signatures](https://eprint.iacr.org/2026/2121)** ([reference](../references.md#bcd))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 1 | – | cited | Definition 7.1, Construction 7.3 |
| bytes verified | 326 kB | $`N = 1024`$, 100 bits, 2^24, tree depth 1 | cited | printed as 326 KB; Table 2, Construction 6.2 |
| bytes verified | 586 kB | $`N = 1024`$, 100 bits, 2^24, tree depth 2 | cited | printed as 586 KB; a smaller reference string; Table 2, Construction 6.2 |
| bytes verified | 415 kB | $`N = 1048576`$, 100 bits, 2^24, tree depth 1 | cited | printed as 415 KB; Table 2, Construction 6.2 |
| signatures for one key | $`2^{24}`$ | – | cited | 2^24 slots with one message each in the priced set; Table 2 |

<a id="compact-certificates"></a>**[compact certificates](https://eprint.iacr.org/2020/1568)** ([reference](../references.md#compact-certificates))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 5.9 s | $`N = 1000000`$, Intel Xeon Silver 4215R, Ed25519 | cited | to build a certificate, checks of the signatures aside; section VII-B |
| bytes verified | 755 kB | $`N = 1024`$, k + q = 128, as the paper reads 128-bit security, ratio 2, ML-DSA-65 | computed | an upper bound: repeated picks and shared path nodes lower it; section IV, formula for numReveals; 128 reveals x (3,309 + 1,952 + 2 x 10 x 32) |
| bytes verified | 755 kB | 683 of 1024, $`f = 341`$, k + q = 128, as the paper reads 128-bit security, ML-DSA-65 | computed | an upper bound: 683 sign and more than 341 is proved, in 128 reveals x (3,309 + 1,952 + 2 x 10 x 32) |
| bytes verified | 396 kB | 683 of 1024, $`f = 341`$, held by the verifier, k + q = 128, as the paper reads 128-bit security, ML-DSA-65 | computed | the [mean](../code/calc/published/aggregation.py) with no keys and one tree, root included: 116.8 x 3,309 + 290.6 x 32 |
| bytes verified | 633 kB | 683 of 1024, $`f = 341`$, k + q = 128, as the paper reads 128-bit security, ML-DSA-65 | computed | the [mean](../code/calc/published/aggregation.py), keys included and weights aside: 128 draws reveal 116.8 signers x (3,309 + 1,952), and each of two trees shares 289.6 nodes of 32 B; sections IV-A and IV-C |
| bytes verified | 652 kB | 1024 of 1024, $`f = 512`$, k + q = 128, as the paper reads 128-bit security, ML-DSA-65 | computed | the [mean](../code/calc/published/aggregation.py) when all sign and more than half is proved: 120.4 signers and 293.9 nodes per tree |
| bytes verified | 650 kB | 550000 of 1000000, $`f = 500000`$, 128 bits classical, Ed25519 | cited | 55% sign and half is proved, in 931 reveals; section VII-B |
| bytes verified | 120 kB | 1000000 of 1000000, $`f = 500000`$, 128 bits classical, Ed25519 | cited | all sign and half is proved, in 129 reveals; section VII-B |
| time to verify | 72 ms | 550000 of 1000000, $`f = 500000`$, 128 bits classical, Ed25519 | cited | 55% sign and half is proved; section VII-B |
| time to verify | 9.3 ms | 1000000 of 1000000, $`f = 500000`$, 128 bits classical, Ed25519 | cited | all sign and half is proved; section VII-B |

<a id="dqs"></a>**[distributed quorum signatures](https://arxiv.org/abs/2607.17700)** ([reference](../references.md#dqs))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 1,248 B | 192 bits, WOTS-TS, w = 256 | computed | a vote and an approval of 624 B, each counted once as a broadcast; Table 6 |
| bytes online | 1.25 MB | $`N = 1000`$, 192 bits, 32 bytes, good case, WOTS-TS, w = 256 | cited | a node's traffic for one instance; aggregate BLS 285 KB; Table 6 |
| bytes, online and offline | 1,296 B | 192 bits, WOTS-TS, w = 256 | computed | 2 x (624 + 24): a vote and an approval, with their one-time public keys sent ahead; Tables 5 and 6 |
| elapsed time | 140 ms | $`N = 750`$, simulated Alpenglow | cited | median finalization; 130 ms with BLS; section 6, caption of the latency figure |

<a id="lattice-half-aggregation"></a>**[half-aggregation for lattice signatures](https://eprint.iacr.org/2021/263)**

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| fewest signatures with a gain | 138 | the parameters of Dilithium's level 3, in the authors' sequential scheme | cited | the aggregate first beats concatenation at this many signatures; the ratio is 0.9952 at a million; Boudgoust and Takahashi, Table 1 |

<a id="dkkw25"></a>**[hash-based multisignatures for Ethereum](https://eprint.iacr.org/2025/055)** ([reference](../references.md#dkkw25))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| time to verify | 0.0596 ms | 1 of 1, target-sum Winternitz, w = 4, δ = 1, SHA3-256, M3 Pro, 2^18 | cited | Table 2 |
| signatures for one key | $`2^{20}`$ | – | cited | the longest lifetime measured; 2^32 is named as desirable; section 8.1 |
| signature | 1,423 B | 1 of 1, target-sum Winternitz, w = 4, δ = 1, SHA3-256, 2^18 | cited | printed as 1.39 KiB; Table 2 |

<a id="leanvm"></a>**[leanVM](https://github.com/leanEthereum/leanVM)** ([reference](../references.md#leanvm))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 309 ms | 2 to 1, Keccak-256 | cited | leanVM README, benchmarks; its headline prints 0.30 s |
| elapsed time | 2.6 s | $`N = 1000`$, EIP-8292, 16 cores | cited | time to prove one aggregate; EIP-8292, Specification, table of proving times |
| elapsed time | 1.15 s | $`N = 1400`$, Keccak-256, rate 1/2 | cited | 1,217 signatures per second; on an M4 Max MacBook Pro, GPU not used; leanVM README, benchmarks |
| bytes verified | 222 kB | 2 to 1, Keccak-256 | cited | printed as 216.9 KiB, over leaves of 900 signatures; leanVM README, benchmarks |
| bytes verified | 189 kB | $`N = 125`$, about 124 bits classical, EIP-8292 | cited | printed as about 185 KiB; EIP-8292, Specification, table of proof sizes |
| bytes verified | 232 kB | $`N = 1000`$, about 124 bits classical, EIP-8292 | cited | printed as about 227 KiB; EIP-8292, Specification, table of proof sizes |
| bytes verified | 368 kB | $`N = 1400`$, aim of 128 bits in the ROM; not the definitive parameter set, Keccak-256, rate 1/2 | cited | printed as 359.5 KiB; leanVM README, benchmarks |
| time to verify | 7.45 ms | $`N = 1400`$, Keccak-256, rate 1/2 | cited | leanVM README, benchmarks |
| signatures for one key | $`2^{32}`$ | EIP-8450 | cited | 2^32 leaf indices; EIP-8450, abstract |
| signature | 1,198 B | 1 of 1, EIP-8292 | cited | printed as about 1.17 KiB; EIP-8292, Motivation |

<a id="lemur"></a>**[Lemur](https://eprint.iacr.org/2026/1161)** ([reference](../references.md#lemur))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 4.83 s | $`N = 8192`$, 2^20, 8 cores, Lemur+ | cited | aggregation; Lemur+, Table 4; its Table 1 prints 7.75 s |
| bytes verified | 186 kB | $`N = 1024`$, 128 bits, 2^20, Lemur | cited | predicted encoding length, printed as 185.5 KB; repository README |
| bytes verified | 56.9 kB | $`N = 1024`$, 128 bits, 2^20, Lemur+ | cited | printed as 56.90 KB; Lemur+, Table 5 |
| bytes verified | 53 kB | $`N = 8192`$, 128 bits, Lemur+ | cited | printed as 53 KB; Lemur+, Table 1 |
| bytes verified | 380 kB | $`N = 1048576`$, 128 bits, Lemur | cited | printed as 380 KB; Lemur, abstract |
| bytes verified | 56 kB | $`N = 1048576`$, 128 bits, 2^27, Lemur+ | cited | printed as 56 KB; Lemur 491 KB; Lemur+, Table 2; its Table 5 prints 62.00 KB |
| time to verify | 15 ms | $`N = 1024`$, 128 bits, 2^20, Lemur | cited | Lemur, abstract |
| time to verify | 290 ms | $`N = 8192`$, 2^20, 8 cores, Lemur+ | cited | Lemur+, Table 4 |
| signatures for one key | $`2^{20}`$ | – | cited | 2^20 slots in the priced sets; sets run to 2^27; Lemur+, Table 5 |

<a id="prawns"></a>**[PRAWNS](https://eprint.iacr.org/2026/2142)** ([reference](../references.md#prawns))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 1 | – | cited | section 3.1 |

<a id="alba"></a>**[ALBA](https://eprint.iacr.org/2023/1655)** ([reference](../references.md#alba))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| signatures revealed | 136 | 128 bits, 66/33 | cited | compact certificates: 160 or 192, each with a key opening; Figure 1 |

<a id="algorand-state-proofs"></a>**[Algorand state proofs](https://specs.algorand.co/crypto/crypto-state-proofs)** ([reference](../references.md#algorand-state-proofs))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| signatures for one key | 65,536 | – | cited | the most ephemeral keys under one commitment, each for 256 rounds; State Proof Keys |
| signatures revealed | 640 | – | cited | the most that a proof may hold; State Proofs, verification |

<a id="chipmunk"></a>**[Chipmunk](https://eprint.iacr.org/2023/1820)** ([reference](../references.md#chipmunk))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 118 kB | $`N = 1024`$, 112 bits claimed, 2^21 | cited | printed as 118 KB; Table 5 |
| bytes verified | 136 kB | $`N = 8192`$, 112 bits claimed, 2^21 | cited | printed as 136 KB; Table 5 |
| bytes verified | 479 kB | $`N = 8192`$, as printed by Lemur's authors, who revise its parameters | cited | printed as 479 KB; Lemur+, Table 1 |
| time to verify | 45 ms | $`N = 8192`$, 112 bits claimed, 24 threads | cited | Table 5 |
| signatures for one key | $`2^{21}`$ | – | cited | 2^21 slots in the priced set; sets run to 2^26; Tables 5 and 6 |

<a id="commonware-ml-dsa"></a>**[Commonware's post-quantum pull requests](https://github.com/commonwarexyz/monorepo/pull/5183)** ([reference](../references.md#commonware-ml-dsa))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 3,309 B | ML-DSA-65 | cited | one vote, counted once as a broadcast; FIPS 204, Table 2 |
| bytes online | 11 MB | $`N = 50`$, ML-DSA-65 | cited | certificates that a validator sends in one view; about 2 MB with Falcon-512; Commonware's Falcon proof of concept (pull request 208) |
| bytes verified | 22.7 kB | 34 of 50, FN-DSA-512 | cited | an attributable quorum certificate; 43.5 kB with FN-DSA-1024 and 112.5 kB with ML-DSA-65; Commonware pull request 5187 |
| bytes verified | 113 kB | 34 of 50, $`f = 16`$, ML-DSA-65 | cited | a quorum certificate at 50 validators, which matches 34 signatures; 22.7 KB with Falcon-512; Commonware's Falcon proof of concept (pull request 208) |
| certificate | 22.7 kB | 34 of 50, $`f = 16`$ | cited | Falcon-512; 112.5 kB with ML-DSA-65 |

<a id="handel"></a>**[Handel](https://arxiv.org/abs/1906.05132)** ([reference](../references.md#handel))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 900 ms | $`N = 4000`$, BLS on the BN256 curve | cited | the mean at a 99% threshold, which the paper reports as under 900 ms, at 56 KB per node; arXiv 1906.05132, I.C |

<a id="happier"></a>**HAPPIER** ([reference](../references.md#happier))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 221 s | $`N = 1024`$ | cited | aggregation, as printed in Lemur+, Table 1 |
| bytes verified | 2.4 MB | $`N = 1024`$ | cited | printed as 2396 KB; Lemur+, Table 1 |
| bytes verified | 2.96 MB | $`N = 65536`$ | cited | as printed in Lemur+, Table 1 |
| time to verify | 140 ms | $`N = 1024`$ | cited | as printed in Lemur+, Table 1 |

<a id="kll22"></a>**[Haystack](https://eprint.iacr.org/2022/241)** ([reference](../references.md#kll22))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 2 | – | cited | sections 1.3 and 5.3 |
| storage | 2.15 GB | 2^16 | cited | about 2 GiB of public data at typical parameters; it grows linearly with the number of coalitions; section 1.3 |

<a id="hints"></a>**[hinTS, weighted threshold signatures](https://eprint.iacr.org/2023/567)** ([reference](../references.md#hints))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| time of a party | 1 ms | – | cited | about 1 ms; abstract |
| time of the coordinator or prover | 500 ms | $`N = 1000`$ | cited | under 0.5 s; abstract |
| bytes verified | 896 B | classical | cited | evaluation |
| time to verify | 17.5 ms | classical | cited | abstract |
| signature | 896 B | – | cited | ePrint 2023/567, evaluation |

<a id="bss25"></a>**[random sampling light clients](https://drops.dagstuhl.de/storage/00lipics/lipics-vol354-aft2025/LIPIcs.AFT.2025.31/LIPIcs.AFT.2025.31.pdf)** ([reference](../references.md#bss25))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| signatures revealed | 128 | error 2^-128, unbiased randomness | cited | section 7 |
| signatures revealed | 10 | Polkadot, error set by the stake at risk | cited | 21 for Ethereum; Table 2 |

<a id="squirrel"></a>**[Squirrel](https://eprint.iacr.org/2022/694)** ([reference](../references.md#squirrel))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 572 kB | $`N = 1024`$, 112 bits claimed, 2^21 | cited | printed as 572 KB; Table 3 |
| bytes verified | 771 kB | $`N = 4096`$, 112 bits claimed, 2^24 | cited | printed as 771 KB; Table 1 |
| signatures for one key | $`2^{21}`$ | – | cited | 2^21 slots in the priced set; sets run to 2^26; Table 3 |

<a id="kclm22"></a>**[STARK aggregation of hash-based signatures](https://eprint.iacr.org/2021/1048)** ([reference](../references.md#kclm22))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| elapsed time | 25.7 s | 1024 of 1024, 123 bits, 8 cores, Intel Core i9 at 2.4 GHz | cited | prover; Table 3 |
| bytes verified | 170 kB | $`N = 1023`$, threshold form, any T, 123 bits | cited | under one 32-byte root of the keys; Table 3 and section 5.3 |
| bytes verified | 165 kB | 1024 of 1024, 123 bits | cited | aggregate form; Table 3 (165 KB, read as 1,000 bytes per KB) |
| bytes verified | 83 kB | 1024 of 1024, 96 bits | cited | aggregate form; Table 3 |
| time to verify | 10 ms | 1024 of 1024 | cited | at most: 3 to 10 ms over all rows; section 6.2 |
| signatures for one key | 1 | – | cited | a one-time key; the authors expect a many-time form to change sizes little; sections 1.1 and 6.2 |
| signature | 8,000 B | 1 of 1 | cited | one Lamport+ signature; Table 2 |

## Other building blocks

<a id="gargos"></a>**[Gargos](https://eprint.iacr.org/2025/1009)** ([reference](../references.md#gargos))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| time of a party | 5.82 ms | $`T = 3`$, secp256k1 | cited | expected by the authors' cost model, with no batching; preview, Table 1 |
| time of a party | 8.02 ms | $`T = 5`$, secp256k1 | cited | expected by the authors' cost model, with no batching; preview, Table 1 |
| time of a party | 12.5 ms | $`T = 9`$, secp256k1 | cited | expected by the authors' cost model, with no batching; preview, Table 1 |

## Lower bounds and proof techniques

<a id="golden"></a>**[Golden](https://eprint.iacr.org/2025/1924)** ([reference](../references.md#golden))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| time | 13.5 s | $`N = 50`$ | cited | total runtime for each party, by the abstract of the ePrint version, whose Table 1 gives it as an estimate for the optimized form on BLS12-381; the proceedings version prints 36.24 s |

## Seeds, coins and timelocks

<a id="pw-lattice-dprf"></a>**[almost key-homomorphic PRFs](https://crypto.stanford.edu/~klewi/papers/homprf-full.pdf)** ([reference](../references.md#pw-lattice-dprf))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 8 | LaKey, standard assumptions | cited | 5 under new assumptions; abstract of ePrint 2023/1254 |

<a id="pw-bls-beacon"></a>**[beacon from a unique threshold signature](https://eprint.iacr.org/2000/034)** ([reference](../references.md#pw-bls-beacon))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online | 19 kB | 67 of 100, $`f = 33`$ | computed | 48 B in each of two votes and two certificates that a node sends to 99 peers in each view |
| vote | 48 B | signatures in G1 | cited | added to each vote; one compressed point of BLS12-381 G1 |

<a id="pw-commonware-tle"></a>**[Commonware's timelock](https://github.com/commonwarexyz/monorepo)** ([reference](../references.md#pw-commonware-tle))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| ciphertext | 160 B | 32-byte message, signatures in G1 (MinSig) | cited | 112 B in the other variant |

<a id="pw-lattice-tibe"></a>**[lattice threshold IBE](https://eprint.iacr.org/2014/794)** ([reference](../references.md#pw-lattice-tibe))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 3 | 32 of 64, $`f = 21`$, Amber | cited | slides of January 2026, slide 38; the paper's parameters were revised later |
| ciphertext | 29.1 kB | 32 of 64, $`f = 21`$, Vandermonde | cited | slides of January 2026, slide 38; the paper's parameters were revised later |
| ciphertext | 28.5 kB | 32 of 64, $`f = 21`$, Shamir | cited | slides of January 2026, slide 38; the paper's parameters were revised later |

<a id="pw-pq-vrf"></a>**[post-quantum VRFs for one key](https://eprint.iacr.org/2020/1222)** ([reference](../references.md#pw-pq-vrf))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes verified | 608 B | iVRF, 2^18 rounds | cited | iVRF paper, Table 1 |
| bytes verified | 5,059 B | LB-VRF, one output per key | cited | LB-VRF proof, Table 3 (4.94 KiB) |
| bytes verified | 10.5 kB | LaV proof | cited | LaV, current version (10.27 KiB); 12 KiB in the first version |

<a id="pw-silk"></a>**[Silk](https://eprint.iacr.org/2026/2021)** ([reference](../references.md#pw-silk))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 2.06 MB | $`N = 121`$, $`f = 40`$, batch 50 | cited | 1.961 MiB sent per output and node, 5.414 outputs per second; average sent by a node; section VII |

<a id="pw-pvss-beacons"></a>**[beacons from verifiable sharing in groups](https://eprint.iacr.org/2017/216)** ([reference](../references.md#pw-pvss-beacons))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes, online and offline | 34.6 kB | $`N = 121`$, $`f = 40`$, batch 50 | cited | Rondo, 0.033 MiB per output and node, as measured in the Silk paper; average sent by a node; Silk, section VII |
| bytes, online and offline | 280 kB | $`N = 121`$, $`f = 40`$, batch 50 | cited | Spurt, 0.267 MiB per output and node, as measured in the Silk paper; average sent by a node; Silk, section VII |

<a id="pw-threshold-mlkem"></a>**[ML-KEM decapsulation in MPC](https://eprint.iacr.org/2026/2220)** ([reference](../references.md#pw-threshold-mlkem))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| rounds online | 289 | ML-KEM-1024 | cited | section 1.3; the abstract prints one more |

<a id="pw-pq-pvss"></a>**[post-quantum PVSS](https://eprint.iacr.org/2021/1397)** ([reference](../references.md#pw-pq-pvss))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes offline | 300 kB | $`N = 1000`$ | cited | an upper bound on the dealer's one broadcast, with proofs that rest on discrete logarithms, so that only secrecy is post-quantum; section 1; parameters are set for a threshold near N/2 (Appendix A.4) |

## Chains, links and light clients

<a id="blockula"></a>**[Blockula](https://github.com/jackdishman/blockula)** ([reference](../references.md#blockula))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 3,309 B | ML-DSA-65 | cited | one vote, counted once as a broadcast; FIPS 204, Table 2 |

<a id="cometbft-ml-dsa"></a>**[ML-DSA votes in CometBFT](https://docs.cosmos.network/sdk/latest/keys/post-quantum-keys)** ([reference](../references.md#cometbft-ml-dsa))

| Quantity | Value | Setting | Mark | Source and remarks |
|-|-|-|-|-|
| bytes online; bytes, online and offline | 3,309 B | ML-DSA-65 | cited | one vote, counted once as a broadcast; FIPS 204, Table 2 |
