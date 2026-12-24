# 1. The techniques on each kind of core

The [README](../README.md) introduces the techniques on one example, a FrodoKEM-976-AES decapsulation on Zen 5. This chapter extends them to other cores and to the other two operations. Since cores differ in their execution ports and registers, and key generation multiplies A from the other side, the gain from a technique varies, and not every technique applies to every core. We consider three families: Intel cores with 512-bit vectors, represented by Granite Rapids; AMD's Zen 4 and Zen 5; and Arm's Neoverse V2, V1 and N1, in Graviton 4, 3 and 2.

All timings are for n = 976 with repeated calls. [bench/kernels](../bench/kernels/RESULTS.md) gives the figures for single routines and [bench/RESULTS.md](../bench/RESULTS.md) those for whole operations. The table gathers the results, in the terms of [a separate page](names.md).

| Technique | Applies to | Saving |
|---|---|---|
| fused loop: expansion of A and product in one pass | A from AES; Arm, and x86-64 with VAES and VNNI | the storing of A; with `VPDPWSSD`, 2 to 21% of the product at 256 bits |
| first two AES rounds shared between blocks | A from AES, every processor | a fifth of the AES work; 10 to 15% of the port bound |
| Winograd's inner product | A from AES; Zen 4 and Zen 5 | 17 to 25% of the product |
| two Keccak states in the vector registers | x86-64 | one of the three serial chains of hashing with AVX-512VL; without it, part of one in decapsulation |
| scalar Keccak interleaved with the product | A from AES; all timed processors except Granite Rapids | 5 to 19% of a decapsulation |
| Keccak states kept in place | A from SHAKE128 | with a new schedule, 8 to 27% of a permutation compared to s2n-bignum on Zen 3 and Arm |

## The fused loop for A·S and S′·A

Stored in full, the matrix A would occupy 0.8 MB at n = 640, 1.9 MB at n = 976 and 3.6 MB at n = 1344. No routine stores it whole. The fused loop goes a step further, handing every block of A, made up of eight consecutive entries in one row, straight from its last AES round to the multiplications. Bos et al. outline this approach for S′·A in section 3.3 of ["The Matrix Reloaded"](https://eprint.iacr.org/2021/711).

Encapsulation and decapsulation compute S′·A, and its sums run down the columns of A. Key generation computes A·S for an n × 8 matrix S, with sums that follow the rows. Because a block lies along a row, its eight entries go into eight separate sums in S′·A but into a single sum in A·S, each of them multiplied there by the corresponding entry of S. The blocks are mutually independent, which lets a routine put any block at any position in a register, and the positions are picked to fit the multiply-add instruction.

An Arm register fits one block, and `MLA` multiplies eight words by a single word. S′·A takes the block as the eight words and an entry of S′ as the single word. A·S swaps the roles, taking an entry of the block as the single word and the matching row of S as the eight words. Both products get by without a shuffle.

A 512-bit register on x86-64 has room for four blocks, and `VPDPWSSD` adds the products of two adjacent words to one sum. The instruction suits A·S, whose adjacent entries contribute to a common sum. The four blocks come from four rows at the same eight columns, the matching entries of a column of S are repeated once per block, and no shuffle is needed. S′·A, by contrast, adds words that lie in different rows. Its four blocks are consecutive ones from a single row, and each register needs one shuffle to interleave two rows. Under Winograd's inner product, each of the two products costs one shuffle per register (see [chapter 2](2-x86-64.md#winograds-inner-product-on-amd)).

Instead of fusing, a routine can write four rows of A to a buffer in L1 and multiply them in a separate loop. When both sides use 256-bit registers, the fused loop needs [16 to 21% fewer cycles](../bench/RESULTS.md#variants-of-the-product-as-as-sa-sa--of-the-cycles) than the buffered routines on Intel, and 2 to 13% fewer on Zen 4 and Zen 5. `VPDPWSSD` is absent from the buffered routines, and on Intel it is responsible for 44 to 77% of the gain. A fused loop without that instruction is 4 to 11% ahead on Intel.

The fused routines for x86-64 require the wide AES instructions (VAES) together with AVX-512 VNNI. On Ice Lake the code runs them [at 256 bits](2-x86-64.md#variant-selection-and-clock-frequency). Zen 3, Cascade Lake and other cores missing either one fall back on the buffered routines. Neoverse N1 completes an `MLA` [every two cycles](../bench/kernels/RESULTS.md#aarch64-ports) and the byte dot product `SDOT` four times as often, which is why its routines multiply bytes. The S′·A routine among them needs more shuffles and stores part of a strip of eight columns in memory (see [chapter 3](3-aarch64.md#multiplication-with-sdot)).

[wolfSSL](https://www.wolfssl.com/wolfssl-adds-frodokem-post-quantum-key-encapsulation/) has optimized the generation of A for the same wide x86-64 instructions, with "a fused VAES AES-128-ECB matrix generator".

## Port bounds with shared rounds and Winograd's inner product

The fused loop's port bound is reduced in two ways. [Sharing the first two AES rounds](../README.md#sharing-the-first-two-aes-rounds) starts every block at F(i) ⊕ G(j), a stored term for its row and one for its column, after which only rounds 3 to 10 need computing. [Winograd's inner product](../README.md#winograds-inner-product) trades 16 multiplications for nine multiplications and 16 additions. Listed in the table are [cycles for four blocks](../bench/RESULTS.md#port-bounds-of-the-product-cycles-for-four-blocks), i.e. 32 entries of A. Wherever the two products differ, the A·S figure comes first. Bold type marks the bounds belonging to the loops the code executes. Building the input blocks is not counted in the ten-round bounds.

| Cycles for four blocks | Granite Rapids | Zen 5 | Zen 4 | Graviton 4 |
|---|---|---|---|---|
| bound with all ten rounds | 10 | 9 | 18 | 19 |
| bound with two rounds shared | **8.5 / 9.15** | 8 | 16 | **17** |
| bound with Winograd's inner product as well | 11.25 | **6.25** | **12.5** | |
| measured, for the bound in bold | 9.0 / 9.4 | 6.6 / 7.0 | 12.9 / 12.9 | 17.5 / 17.4 |

The Intel cores issue 512-bit instructions to two ports, and just one of them handles AES. Ten rounds occupy that port for 10 cycles. Once two rounds are shared, the AES port ceases to be the limit and the bound is set by the total instruction count. Eight rounds, eight multiply-adds and the exclusive or of F and G amount to 17 instructions spread over two ports. S′·A also needs a shuffle as an eighteenth instruction, bringing the bound to 9 cycles, and to 9.15 at n = 976, where the strips of 32 columns do not divide n and the first two overlap. No other entry in the table includes an overlap. Hence sharing the rounds cuts the bound by 15% for A·S and by 10% for S′·A, from 10 down to 9. Winograd's method contributes additions and shuffles that occupy these two ports too. For eight blocks they push the count to 45 instructions, and the bound goes up.

Zen 4 and Zen 5 send AES and multiplications to a common pair of ports and run the loop's other instructions alongside them. The bound is therefore decided by those two kinds of instruction alone. For four blocks, the shared rounds take their count from 18 down to 16, and Winograd's inner product takes it further, to 12.5. Shared rounds also shrink the Winograd loop's count for eight blocks, from 29 to 25, a cut of 14%. Zen 4's counts are identical, but it gets through them at half the rate, as it breaks every 512-bit instruction into two 256-bit operations.

For Neoverse V2 the bound spreads all vector operations across four ports. Per block the count is one operation per round, because `AESE` and `AESMC` execute as a fused pair, plus one exclusive or with the last round key and eight `MLA`. This comes to 19 operations with ten rounds, or 17 when two rounds are shared. The exclusive or of F and G is free, since `AESE` starts with one. `MLA` executes on [two of the four ports](../bench/kernels/RESULTS.md#aarch64-ports). For the multiplications of four blocks these two need 16 cycles, which is within the bound. Because all vector operations count, Winograd's inner product would increase the bound here as it does on Intel, and the Arm code does without it.

The buffered routines and those for N1 share the first two rounds in the same way, and they likewise save a fifth of the AES work.

## Scheduling the hashing

Each operation contains three serial chains of roughly 116 Keccak permutations, for the secret matrix, the noise and a hash. If run in sequence, the three would need time equal to [115% of S′·A](../bench/kernels/RESULTS.md#shares) on Zen 5; the figure is 85% on Granite Rapids and 42% on Graviton 4. [Two mechanisms](../README.md#overlapping-the-hashing) let them overlap with other work, by processing two Keccak states jointly in the vector registers and by interleaving a scalar Keccak with the product.

<picture><source media="(prefers-color-scheme: dark)" srcset="../figures/timeline-dark.png"><img src="../figures/timeline.png" width="560" alt="Timelines of FrodoKEM-976-AES in thousands of cycles. Zen 5 encapsulation, 398: S′, the product, then E′ together with the hash. Zen 5 decapsulation, 314: S′ together with the hash, then the product with E′ interleaved. Graviton 4 encapsulation, 725: S′, the product with E′ interleaved, then the hash. Graviton 4 decapsulation, 675: S′, then the product with E′ and the hash interleaved in turn."></picture>

The secret-matrix chain is always first, as the product requires the secret matrix. Noise is added once the product is done, and its generation can proceed while the product runs. Where the hash goes varies from operation to operation. Decapsulation hashes the ciphertext it received, which is available at the outset. Key generation and encapsulation hash what they output themselves, which means the hash can at best trail the noise by a few blocks, within a pipeline that squeezes, samples, adds, packs and absorbs. The table below shows where the noise and the hash are computed when A is expanded with AES. In it, "paired" denotes two states running together within a single routine.

| | Key generation | Encapsulation | Decapsulation |
|---|---|---|---|
| x86-64 with AVX-512VL | noise and hash paired, after the product | noise and hash paired, after the product | noise interleaved, hash paired with S′ |
| x86-64 without AVX-512VL | noise interleaved, hash after the product | noise interleaved, hash after the product | noise interleaved, hash paired with S′ |
| Arm | both interleaved | noise interleaved, hash after the product | both interleaved |

Given AVX-512VL, the x86-64 routine `sponge2` advances two streams in nearly the time needed for one, eliminating a chain from each operation. A chain costs 80 thousand cycles on Zen 5, whereas an encapsulation with a loaded key needs 398 thousand. Lacking AVX-512VL, decapsulation pairs its two streams all the same, through an AVX2 two-state permutation; on Zen 3 this needs [1200 cycles](../bench/kernels/RESULTS.md#serial-keccak-cycles-a-block-sponge2-with-input-and-output-or-a-call), where a scalar permutation of one state needs 873.

Granite Rapids is an exception to the first row. On that processor interleaving [reduces the clock frequency](2-x86-64.md#variant-selection-and-clock-frequency), so decapsulation squeezes the noise before the product. Interleaving shortens a decapsulation by [5 to 19%](../bench/RESULTS.md#976-aes-decapsulation--less-time-than-ours-optionsso-without-the-interleaved-keccak) on each of the other ten processors that we timed, when the core's second hardware thread is [idle or absent](2-x86-64.md#interleaved-keccak).

Arm relies on interleaving alone for overlap, and its product lasts long enough to hold two chains. Key generation produces its result eight rows at a time, in the order in which it is hashed, which lets the hash follow during the product itself. Encapsulation's result comes out eight columns at a time, so hashing must wait for the product to finish. Scalar instructions each occupy an issue slot in the loop, which is why the Keccak round should be short. Ours adopts the deferred rotations described by [Becker and Kannwischer](https://eprint.iacr.org/2022/1243) and contains [no rotation instructions](3-aarch64.md#a-scalar-keccak-round-without-rotations).

If A is instead expanded with SHAKE128, no interleaving takes place. The x86-64 code continues pairing two streams wherever the table lists them as paired, while the Arm code runs the three chains separately. Taken in series, these chains make up [4 to 16%](../bench/RESULTS.md#routines-timed-alone-against-whole-operations--of-the-cycles) of a 976-SHAKE decapsulation.

## Generating A with SHAKE128

The SHAKE parameter sets generate every row of A as a separate stream of 8, 12 or 16 permutations for n = 640, 976 and 1344, and row generation accounts for 78 to 87% of a 976-SHAKE decapsulation. One routine keeps several states in place until their rows are complete. A Keccak state consists of 25 lanes, each 64 bits wide. How many states are processed together depends on the register file.

| Core | States | Location |
|---|---|---|
| AVX-512, 512 bits | 8 | 25 registers, each with one lane of every state |
| AVX-512VL, 256 bits | 4 | the same, at half the width |
| AVX2 | 4 | on the stack, since 16 registers are too few |
| Neoverse V1, V2 and V3, with the SHA-3 instructions | 3 | two in vector registers, one in general-purpose registers |
| other Arm cores with them | 2 | both in vector registers |
| Arm without them | 4 | two in vector registers; two alternate in general-purpose registers, with the waiting one on the stack |

V1 and V2 execute the SHA-3 instructions on one of their four vector ports, which leaves time for a scalar state beside the two vector states. V3 is assigned the identical routine but was not timed. The two-state routine is not chosen on any of the eleven processors of the main run. Its timings on Neoverse N3 appear in [chapter 3](3-aarch64.md#generating-a-with-shake128).

Rows are produced 4 to 24 at a time, multiplied while they sit in cache and overwritten afterwards. A permutation retains all 24 of its rounds, so what can be eliminated is the loading and storing of states around them. Against the fastest four-way routine in [s2n-bignum](https://github.com/awslabs/s2n-bignum), a permutation uses [8% fewer cycles](../bench/kernels/RESULTS.md#s2n-bignum) on Zen 3 and between 11 and 27% fewer on the three Arm cores. The rounds are scheduled differently too, which means that keeping the states in place accounts for only part of this gain.

## The 8 × 8 products and loaded keys

The operations are completed by two small products whose results are 8 × 8. The public key contains B = A·S + E. Encapsulation sets C to S′·B + E″ plus the encoded message and transmits it alongside B′ = S′·A + E′. Here E″ denotes an additional noise matrix. Decapsulation recovers the message from C − B′·S.

A loaded key has B in unpacked, transposed form, and Sᵀ is part of a private key. Consequently each of the two products consists of inner products between eight rows of length n and eight other rows. Such a product is A·S with an eight-row A. Hence the SHAKE sets' routines for multiplying stored rows compute it, and no extra routine is required. A loaded key additionally records the public-key hash pkh and, in the AES parameter sets, seedA's key schedule. The F and G tables are not saved with the key, and each product computes them anew.
