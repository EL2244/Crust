# 4. Performance

This chapter reports the times of whole operations of our Rust crate ([terms](names.md)) on eleven server processors and compares them with liboqs, wolfSSL and the FrodoKEM team's code. The later sections cover single calls made between other work, compare the main loops with their port bounds, and close with alternative designs and open ideas.

For FrodoKEM-976 with A expanded by AES, an operation needs about 70 to 200 µs on the x86-64 server cores that have AVX-512 and vector AES instructions (VAES), for repeated calls with loaded keys. Expanding A by SHAKE instead multiplies that time by 3.7 to 5.4. Wherever we computed a port bound for the AES product that the crate selects, the product comes within about 12% of it, so most of what is left to gain lies in the SHAKE sets and in the first call after a pause.

## Repeated calls

Shown below is the time for one operation over repeated calls, with its keys loaded beforehand. A is re-expanded on each call.

| µs at n = 976 | AES: key generation | encapsulation | decapsulation | SHAKE: key generation | encapsulation | decapsulation |
|---|---|---|---|---|---|---|
| Granite Rapids | 124 | 126 | 126 | 571 | 594 | 590 |
| Emerald Rapids | 148 | 150 | 130 | 664 | 696 | 692 |
| Sapphire Rapids | 148 | 151 | 129 | 687 | 715 | 694 |
| Ice Lake | 199 | 201 | 177 | 852 | 879 | 870 |
| Cascade Lake | 612 | 597 | 562 | 1177 | 1171 | 1167 |
| Zen 5 | 87 | 90 | 70 | 332 | 334 | 332 |
| Zen 4 | 154 | 153 | 130 | 706 | 709 | 706 |
| Zen 3 | 225 | 226 | 209 | 1293 | 1296 | 1273 |
| Graviton 4 | 249 | 268 | 250 | 1453 | 1461 | 1464 |
| Graviton 3 | 267 | 287 | 269 | 1521 | 1530 | 1534 |
| Graviton 2 | 526 | 599 | 569 | 3111 | 3257 | 3261 |

The numbers are from the main run, one run on each of eleven shared cloud machines, and every process was pinned to a single core. The run repeats each measurement three times, and the tables give the fastest repeat unless they say otherwise. Graviton 4 is built on Neoverse V2, Graviton 3 on V1, and Graviton 2 on N1. The parts, the method, and the noise are set out in [bench/README.md](../bench/README.md#machines-and-builds). Measurements use the crate's public interface, and the system's random source, allocation, and wiping are part of the measured time. The timed builds lack the unused ends of heap blocks and, on Arm, the landing pads and the barrier after DIT is set, which costs under 20 ns. Tables at n = 640, 976, and 1344 appear in [bench/RESULTS.md](../bench/RESULTS.md). A twelfth core, [Neoverse N3](../bench/kernels/RESULTS.md#a-core-with-the-sha-3-instructions-on-both-vector-ports) at 3.4 GHz, completes the three operations in 349, 376, and 354 µs with AES and in 1842, 1843, and 1847 µs with SHAKE.

All our times are for the six FrodoKEM parameter sets; the eFrodoKEM sets run the same routines. They are taken on one busy core of a server, with that core's second hardware thread idle if it has one. With that thread busy, a decapsulation at n = 976 takes [1.1 to 2.3 times as long](../bench/RESULTS.md#a-busy-sibling-thread) on the four processors where we timed this, and the [gain from interleaving](2-x86-64.md#interleaved-keccak) changes. Timings could differ when many cores are busy, or on Apple or client processors.

If a protocol does not fix the choice, the AES sets are much faster. SHAKE decapsulation at n = 976 is slower than AES decapsulation by a [factor](../bench/RESULTS.md#shake-time--aes-time-at-n--976) between 4.7 and 6.1. The exception is Cascade Lake, the sole x86-64 processor here without VAES, where the factor is 2.1.

Decapsulation in the AES sets is faster than encapsulation even though it performs the same computation again. This is because the ciphertext is available up front and more of the hashing can be [overlapped](../README.md#overlapping-the-hashing). Interleaving Keccak with the product [reduces](../bench/RESULTS.md#976-aes-decapsulation--less-time-than-ours-optionsso-without-the-interleaved-keccak) 976-AES decapsulation time by 19% on Zen 5 and by 5 to 14% on nine other processors. Interleaving is switched off on Granite Rapids, where the two operations take almost the same time.

## Loading keys

A key is loaded once, after which the implementation retains the values that depend on the key alone. Loading a public key consists of hashing and unpacking it, which at n = 976 costs [18 to 43 µs](../bench/RESULTS.md#load-of-a-public-key--of-a-private-key-from-the-drafts-encoding-µs).

Under the [draft](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/)'s encoding, a private key includes the public key, its hash pkh, and the secret matrix Sᵀ. Loading such a key involves copying the bytes, range-checking Sᵀ's entries, verifying pkh, and unpacking the public key. The whole load needs 19 to 48 µs at n = 976, slightly more than for a public key, with [82 to 91%](../bench/RESULTS.md#routines-timed-alone-against-whole-operations--of-the-cycles) of the cycles spent on the hash. The crate additionally supports a seed form for keys it generates. This form is made up of the key-generation seeds followed by pkh and at n = 976 occupies 112 bytes instead of 31,296. Loading from this form reruns key generation, so it suits keys that are loaded once and kept.

## Comparison with liboqs

[liboqs](https://github.com/open-quantum-safe/liboqs) 0.15 includes the FrodoKEM team's code, [PQCrypto-LWEKE](https://github.com/microsoft/PQCrypto-LWEKE), as submitted to the third round of the NIST process. Being compact, portable and buildable on every machine we use, it makes a good baseline. We report the fastest of four builds for each operation.

The ratio depends on whether our time includes loading the key, because liboqs begins every call from the encoded key. The entries below are [ranges](../bench/RESULTS.md#summaries) of liboqs's time divided by ours, taken over the eleven processors and the three sizes.

| liboqs's time ÷ ours | AES | SHAKE |
|---|---|---|
| key generation | 1.5 to 3.8 | 1.1 to 2.9 |
| encapsulation, from the encoded public key | 1.8 to 4.2 | 1.2 to 3.1 |
| decapsulation, from the encoded private key | 1.8 to 4.6 | 1.2 to 3.1 |
| decapsulation, with a loaded key | 2.0 to 5.9 | 1.3 to 3.1 |

The third row has both implementations starting from the encoded key, with ours additionally verifying the hash embedded in the key. The fourth row is what matters for a server with a long-lived key. Cascade Lake accounts for the lowest AES ratios, and on the other ten processors all AES ratios are 1.9 or higher. The figure plots the first, second and fourth rows per processor at n = 976.

<picture><source media="(prefers-color-scheme: dark)" srcset="../figures/speedup-dark.png"><img src="../figures/speedup.png" width="560" alt="Time of liboqs 0.15 divided by the time of this implementation at n = 976, for key generation, encapsulation from the encoded key and decapsulation with a loaded key, on eleven processors, with AES and with SHAKE."></picture>

The ratios for the SHAKE sets are smaller on x86-64. liboqs and our code compute the same Keccak permutations for A in wide vectors (11,712 at n = 976), and in our code these make up roughly four fifths of a decapsulation's time.

Some of the gap is due to published techniques on which this note builds. The AES sets in liboqs 0.15 and 0.16 compute S′·A without the row-wise product from ["The Matrix Reloaded"](https://eprint.iacr.org/2021/711). That product, [adopted in 2021](https://frodokem.org/files/FrodoKEM-specification-20210604.pdf) by the FrodoKEM team, cuts up to 22% off a decapsulation according to the paper's authors. liboqs runs Keccak on no more than four states at once.

Two smaller differences work in favour of liboqs. liboqs 0.15 gives the name FrodoKEM to the draft's ephemeral sets, eFrodoKEM, which lack a salt and hash slightly less. Moreover, in our harness liboqs obtains its random bytes from a counter and does not allocate keys.

## Comparison with wolfSSL and the FrodoKEM team's code

[wolfSSL](https://www.wolfssl.com/wolfssl-adds-frodokem-post-quantum-key-encapsulation/) 5.9.4 includes a FrodoKEM implementation tuned for recent processors. Its x86-64 code generates A with VAES and runs Keccak on eight states using AVX-512, or on four using AVX2. For Arm it relies on NEON and the AES instructions, and SVE or SME routines can be compiled in. We timed it in a second run on eight of the processors, alongside this implementation, liboqs 0.16 and the team's current code. The four implementations all cover the draft's six FrodoKEM sets, and the other three each recover the shared secret from a private key and a ciphertext produced by our code. Among those three, wolfSSL leads in the AES sets on every processor, running between 1.04 and 2.4 times as fast as liboqs 0.16.

Entries in the table below divide wolfSSL's time, taken from the fastest of five builds, by ours, with both measured over repeated calls. In each library, encapsulation begins with the encoded key and decapsulation works on a loaded key.

| wolfSSL's time ÷ ours, n = 976 | AES: key generation | encapsulation | decapsulation | SHAKE: key generation | encapsulation | decapsulation |
|---|---|---|---|---|---|---|
| Granite Rapids | 2.17 | 2.09 | 2.27 | 1.29 | 1.26 | 1.25 |
| Ice Lake | 1.69 | 1.75 | 2.03 | 1.42 | 1.41 | 1.42 |
| Cascade Lake | 1.30 | 1.40 | 1.50 | 1.19 | 1.18 | 1.18 |
| Zen 5 | 2.11 | 1.95 | 2.67 | 1.48 | 1.46 | 1.49 |
| Zen 4 | 1.79 | 1.80 | 2.16 | 1.34 | 1.33 | 1.33 |
| Zen 3 | 1.36 | 1.34 | 1.49 | 1.17 | 1.19 | 1.25 |
| Graviton 3 | 1.98 | 2.01 | 2.26 | 2.36 | 2.36 | 2.38 |
| Graviton 2 | 2.97 | 2.53 | 2.77 | 2.09 | 1.99 | 2.00 |

Taken over all three sizes, the AES ratios lie between 1.17 and 3.02 and the SHAKE ratios between 1.15 and 2.41 ([all tables](../bench/RESULTS.md#comparison-with-other-libraries)). On Cascade Lake and Zen 3, where AES ratios are lowest, our code uses the buffered routines, which store rows of A before multiplying them. Our code and wolfSSL both verify the hash inside a private key when loading it. Once that load is counted, the decapsulation ratios at n = 976 are 1.48 to 2.64 for AES and 1.19 to 2.35 for SHAKE. A loaded key changes wolfSSL's encapsulation time by [less than 3%](../bench/RESULTS.md#the-other-libraries-among-themselves), because it hashes the public key on each call.

Several aspects of the setup work to wolfSSL's advantage. The figure in a cell comes from whichever build is fastest for that cell, and the build with assembly and default compiler options needs 4% more time at the median and as much as 43% more for the AES sets on Ice Lake. At 976-AES its 256-bit routines run faster than its 512-bit ones on the three Intel cores and on Zen 4, and they must be selected when building. Our harness aligns wolfSSL's keys and working memory to 64 bytes, sets up its key objects once and supplies its randomness from a counter.

The comparison leans towards our code in two ways. wolfSSL's SVE and SME routines did not run, as neither Arm core has SME, Graviton 2 lacks SVE and the Graviton 3 machine does not expose it. The Graviton 3 row may overstate the difference as a result. The Granite Rapids machine does not report its model, and we set by hand the choice that detection makes on that core, with interleaving disabled.

The matrix code in liboqs 0.16 is unchanged from 0.15, and this release applies the name FrodoKEM to the salted sets. Its ratios to our times differ by [at most 6%](../bench/RESULTS.md#by-processor--of-time-least--largest) from those of 0.15 on seven processors. It was built without SVE for Graviton 3, the eighth processor, and there its ratios are up to 11% higher. For the SHAKE sets on Ice Lake, liboqs 0.16 needs 2 to 17% less time than wolfSSL, and for SHAKE key generation on Zen 4 and Graviton 2 up to 5% less.

The team's current code computes S′·A with the row-wise product. Its encapsulation and decapsulation at 976-AES need 4 to 17% less time than liboqs 0.16's on five of the six x86-64 processors, but 3 to 10% more on Zen 4 and the Arm cores. Its SHAKE times are lower than those of liboqs on Zen 3, within about 10% of them on Arm and higher on the other five x86-64 processors. Like ours, its times include the system's random source. Across the three operations and sizes, they come to 1.6 to 6.0 times ours for AES and 1.5 to 3.1 times ours for SHAKE, with its calls beginning from encoded keys while our decapsulation uses a loaded key.

## Single calls

A server that decapsulates only occasionally makes each call on a core that has been busy with other work and whose caches contain other data. Accordingly, we [time single calls](../bench/RESULTS.md#single-calls) after a pause in vector work and with cold caches, and we measure how a call affects the code that runs after it. Encapsulation begins with the encoded key, while decapsulation works with a loaded key.

On some processors, calls made after a pause scatter far more from repeat to repeat than repeated calls do. Their figures are therefore medians over the repeats, with ranges added where the spread is wide. In the main run, on seven of the eleven processors, a call preceded by 10 ms of scalar code is [no more than 6% slower](../bench/RESULTS.md#the-median-repeat-after-the-pause) than in repeated calls at n = 976, and at no size more than 12% slower. Zen 5 and the three Arm processors have no repeat at n = 976 that is slower by more than about 2%.

The increases are larger on the other four processors, and on each one they fall mostly within one family of parameter sets. The table gives the least, median and greatest increase across all repeats of the three operations, for the [main run](../bench/RESULTS.md#a-call-after-10-ms-of-scalar-code--more-than-in-repeated-calls-the-three-operations-together) and for the [second run](../bench/RESULTS.md#the-same-in-the-second-run) of the previous section, which used different machines. Ratios to liboqs 0.15 span the three operations and three sizes of the main run. In the final column, liboqs is also timed after the same pause.

| Processor | Sets | % longer at n = 976, main run | second run | liboqs's time ÷ ours, repeated calls | after a pause |
|---|---|---|---|---|---|
| Ice Lake | AES | 24 / 29 / 36 | 33 / 51 / 63 | 2.42 to 4.08 | 2.05 to 3.11 |
| Zen 3 | AES | 37 / 68 / 85 | 85 / 104 / 142 | 1.91 to 3.22 | 1.61 to 2.32 |
| Granite Rapids | SHAKE | 27 / 30 / 33 | 7 / 11 / 56 | 1.45 to 1.78 | 1.02 to 1.23 |
| Sapphire Rapids | SHAKE | 8 / 28 / 31 | not timed | 1.45 to 1.84 | 1.08 to 1.48 |

On Ice Lake and Zen 3 the increases are larger in the second run, whose range hardly overlaps that of the first. In the main run on Ice Lake, the pause adds 51 to 62 µs to an AES call at every size, which is 58% at n = 640, and 19 to 63 µs to the same call in liboqs. Note 000002 of this repository discusses probable causes on these two cores. Ice Lake [powers down its wide vector units](../../000002-fast-p521-p384/writeup/11-machine.md#power-down-and-warm-up-of-wide-units) while they sit idle. Zen 3 [can throttle infrequent calls](../../000002-fast-p521-p384/writeup/11-machine.md#other-cores) at an unchanged clock, with widely spread results.

On Granite Rapids the second run leaves the size of the increase unresolved. Its median is lower, yet the [greatest repeats](../bench/RESULTS.md#the-same-for-each-operation-at-n--976-second-run) of the three operations reach 29, 31 and 56%; on that machine the AES calls also scatter, between 1 and 28%, as do those of the other libraries. On Sapphire Rapids seven of the main run's [nine repeats](../bench/RESULTS.md#the-same-for-each-operation-at-n--976-main-run) lie between 27 and 31% and the other two at 8%. At n = 640 the SHAKE sets slow down by 46% on Granite Rapids and 54% on Sapphire Rapids.

Outside the table, the repeats of the SHAKE sets at n = 640 on Zen 3 spread from 1 to 59%, and the second run records 8 to 14% for the SHAKE sets on Ice Lake and 6 to 10% for the AES sets on Cascade Lake. The second run says nothing about the pause on Zen 5, where the clock drifted and all four libraries show medians between 10 and 15%.

If wolfSSL and our code are both timed after the pause, wolfSSL at n = 976 needs 1.07 to 2.97 times our time with AES and 1.14 to 2.38 times with SHAKE. The AES ratios fall most on Ice Lake and Zen 3: to between 1.25 and 1.47 on Ice Lake and to between 1.07 and 1.31 on Zen 3. After the pause, wolfSSL's AES calls take 10% longer on Ice Lake (5 to 28%) and 83% longer on Zen 3 (58 to 95%). Ours take 51% and 104% longer.

The cost of cold caches is usually small, because A is never stored whole and an operation needs to fetch only a little. These increases are computed from the fastest repeats. Across processors, sets and operations, a cold L2 costs a median of 1% and at most 14%. After the process's memory has been flushed from all caches, the median is 5%. The short AES calls suffer most, slowing by as much as 21% at n = 976 and 41% at n = 640.

A call also evicts part of the caller's data. On nine processors, an 896 KB workload running on the same core is slowed by at most 111 µs in its next pass. The worst cases are 207 µs on Cascade Lake and 783 µs on Graviton 2. A call to liboqs causes a larger loss in some cases and a smaller one in others. A workload of this size does not fill a 2 MB L2, so on cores with such a cache a larger workload may lose more.

Lastly, a call [lowers the clock](../../000002-fast-p521-p384/writeup/11-machine.md#frequency-levels) of some Intel processors for as long as a few milliseconds. Scalar code that runs in the 4 ms after a 976-AES decapsulation loses 132 µs on Sapphire Rapids, 101 µs on Cascade Lake and 33 µs on Ice Lake. The effect of this on the choice of routines is discussed in [Chapter 2](2-x86-64.md#variant-selection-and-clock-frequency).

## Port bounds

The table shows the three main loops beside their port bounds: the product with A expanded by AES, serial hashing (the two-stream SHAKE routine `sponge2` on Granite Rapids and the standalone scalar permutation on Graviton 4), and generating rows of A from SHAKE. Port bounds are lower bounds on the cycle count of a fixed instruction sequence and say nothing about other designs. For the instruction counts behind each row, see [bench/kernels](../bench/kernels/RESULTS.md#port-bounds).

| At n = 976 | Processor | Measured | Bound |
|---|---|---|---|
| AES product, A·S / S′·A, thousands of cycles | Granite Rapids | 268 / 279 | 253 / 272 |
| | Zen 4 | 383 / 384 | 372 |
| | Zen 5 | 198 / 209 | 186 |
| | Graviton 4 | 520 / 518 | 506 |
| Serial Keccak, cycles per block | Granite Rapids | 692 | 640 |
| | Graviton 4 | 620 | 510 |
| SHAKE rows, cycles per round of 8 states | Granite Rapids | 49.9 | 47.5 |
| | Zen 4 | 61.5 | 47.5 |
| | Zen 5 | 33.4 | 23.8 |
| SHAKE rows, cycles per round of 3 states | Graviton 4 | 33.5 | 31 |

The AES product runs 2 to 6% above its bound, with S′·A on Zen 5 the exception at 12%, so any larger gain has to come from fewer instructions. The variants selected on Graviton 3, Graviton 2 and Neoverse N3 lie no more than 9% above the bounds derived from [measured instruction rates](../bench/kernels/RESULTS.md#aarch64-ports). A [search over instruction orders](../tools/schedule/README.md#results) on the three Graviton cores finds no order of the crate's chosen fused products that is more than 1% faster. Some other loops, `sponge2` and the three-state SHAKE routine `squeeze3` among them, do gain up to 5% on one processor from an order that the search finds, at a cost on another that selects them.

The Keccak loops on Granite Rapids sit 5 to 8% above their bounds, as do the rows on Graviton 4, whose 31 SHA-3 instructions per round share one port. The scalar permutation on Graviton 4 runs 22% over a bound set by 101 instructions per round at the measured rate of 4.75 per cycle. The SHAKE rows on AMD have the widest gaps, with Zen 4 at 29% and Zen 5 at about 40%. The Zen 4 bound assumes 0.5 cycles for `VPTERNLOGQ`, yet the instruction measures 0.63 cycles on its own, and a pair of it and a rotation 1.17; [at these rates](../bench/RESULTS.md#measured-loops--above-their-port-bounds) a round needs 53 cycles, leaving a gap of 16%. Unlike the bounds, the measured rounds include each block's output.

## Designs not pursued

A count or a short argument sets three alternatives aside.

[Strassen's method](https://doi.org/10.1007/BF02165411) brings no saving to a single operation, in which the second matrix has only eight columns. One level does away with n² multiply-adds at the price of [n² additions or more](../bench/RESULTS.md#sizes-and-counts-at-n--976) on A. It is useful for batches of operations that share A, where the secret matrix is wider. According to ["The Matrix Reloaded"](https://eprint.iacr.org/2021/711), it can be the best choice for batches of 8 and larger, and for batches of 128 it leads the row-wise product by 5 to 11%.

Bit-sliced Keccak has no room for its states in registers, which forces every step to load from L1 and store back to it.

Expanding A, unlike the product, could start before S′ is known. One option is to buffer a third of A while S′ is squeezed, which at n = 976 would tie up 0.6 MB of cache. The fused product runs for 209 thousand cycles on Zen 5, while the product over rows resident in L1 runs for [146 thousand](../bench/kernels/RESULTS.md#products-with-stored-rows-as--sa-thousands-of-cycles-for-976-rows). A third of the gap amounts to 21 thousand of a decapsulation's 314 thousand cycles, which limits the saving with these routines to [about 7%](../bench/RESULTS.md#estimates-and-differences).

## Open ideas

Expanding A in the SHAKE sets is the biggest cost left. It accounts for [78 to 87%](../bench/RESULTS.md#routines-timed-alone-against-whole-operations--of-the-cycles) of the cycles in a 976-SHAKE decapsulation. A caller that uses one key repeatedly could store A and skip the expansion, paying 0.8 MB, 1.9 MB or 3.6 MB of memory per key depending on the size. The crate does not cache A. Nor have we measured how much of the saving is left once the product has to read A from L2 or a more distant level.

The other ideas here would all need new routines, and proofs for each of them.

When only one of the three serial chains of Keccak permutations is running on a recent Intel core, that chain could use a faster single-state permutation. Note 000003 puts [one state in five 512-bit registers](../../000003-fast-mlkem-mldsa/writeup/keccak.md#one-state-with-avx-512) and absorbs a further block in [565 cycles](../../000003-fast-mlkem-mldsa/writeup/keccak.md#cost-of-a-call) on Granite Rapids and 563 on Sapphire Rapids. In our runs `sponge2` [needs](../bench/kernels/RESULTS.md#serial-keccak-cycles-a-block-sponge2-with-input-and-output-or-a-call) 685 and 683 on those cores to absorb one stream alone. For a 115-block chain the gap comes to [14 thousand cycles](../bench/RESULTS.md#estimates-and-differences). Given a loaded key, [at most one chain](1-ideas.md#scheduling-the-hashing) runs alone. The saving would accordingly come to about 3% of a 976-AES key generation or encapsulation, and below 1% for the SHAKE sets. Loading a public key is itself one of these chains. It would be a sixth shorter, which brings the saving to about 5% for an encapsulation from the encoded key. The five-register layout is slower than `sponge2` on Zen 4 and Zen 5.

More of the work could be handed to the general-purpose registers. AMD cores could absorb the public key during the AES product of key generation. They could also run a scalar state next to the eight SHAKE rows, which would cut no more than a ninth of the time spent on A. Arm cores could fit a scalar SHAKE stream into the products with stored rows, though on Arm the three serial chains add up to only between 4 and 6% of a 976-SHAKE decapsulation.

Other multiplication instructions might help too. Zen 3 could use a fused AVX2 loop without `VPDPWSSD`. A version of that loop with 32 registers needs [4 to 11% fewer cycles](../bench/RESULTS.md#variants-of-the-product-as-as-sa-sa--of-the-cycles) than the buffered product on Intel, but Zen 3 has only 16. `SMMLA` multiplies small matrices of bytes, doing the work of two `SDOT` instructions, and key generation on Graviton 3 and 4 could use it. `SDOT`, the byte dot product, already beats `MLA` for A·S with stored rows on these cores ([349 against 477](../bench/kernels/RESULTS.md#products-with-stored-rows-as--sa-thousands-of-cycles-for-976-rows-1) thousand cycles on Graviton 4, a difference of 3% of a 976-SHAKE key generation). Only recent editions of Arm's documentation, however, describe `SDOT` as data-independent ([chapter 5](5-constant-time.md#other-unlisted-instructions)).
