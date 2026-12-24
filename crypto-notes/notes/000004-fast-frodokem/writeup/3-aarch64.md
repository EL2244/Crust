# 3. The aarch64 routines

This chapter describes our Rust crate's Arm routines ([terms](names.md)): the matrix product fused with the AES expansion of A, the scalar Keccak interleaved with it, the generation of A from SHAKE128, and the noise sampler. Eight 16-bit entries of A fill one 128-bit NEON register, as does one AES block. The architecture provides 32 of these registers, alongside 31 general-purpose ones. AES and the multiplications occupy the vector registers but barely touch the general-purpose registers, which are thus available to Keccak.

The fused product runs at 4.4 cycles per block on Neoverse V2, with a port bound of 4.25. Interleaving Keccak into the product reduces decapsulation time by 11 to 14% on Neoverse V2, V1 and N1. The reduction for key generation is slightly larger, and that for encapsulation about half as large. The scalar Keccak round used in the interleaving contains no rotation instructions. Used on its own as a permutation, it runs on these three cores in 7 to 9% fewer cycles than the faster of s2n-bignum's scalar routines.

The timings use n = 976 with repeated calls and loaded keys, measured on the Neoverse V2, V1 and N1 cores of Graviton 4, 3 and 2 respectively. Timings of routines on Neoverse N3 are named as such. Figures for single routines are taken from [bench/kernels](../bench/kernels/RESULTS.md), and those for whole operations from [bench/RESULTS.md](../bench/RESULTS.md).

## The fused product

The product is split into tiles, and a fused routine computes one tile per call. An S′·A tile is a strip of eight columns of the result, beginning at column j, and reads the block of A at column j from every one of the n rows. Its sums, eight rows of eight 16-bit values, occupy eight registers from the first block to the last.

After the two [shared first AES rounds](../README.md#sharing-the-first-two-aes-rounds), block (i, j) has state F(i) ⊕ G(j), with F(i) determined by the row and G(j) by the column. G(j) is computed once per tile, as j does not vary within it. At row i the loop requires F(i) and the column of S′ multiplying row i, and a table stores the pair adjacently, letting one pointer reach both. `AESE` starts by XORing its two operands, a state and a round key. The code computes both terms without the round key that ends round 2, and the tile adds that key to G(j) in advance. One `AESE` on F(i) and G(j) thereby merges the two as it begins round 3, with no instruction spent on the merge. The loop is software-pipelined, computing AES rounds for the next group of blocks while it multiplies the current one.

A·S swaps the roles of rows and columns. Its tiles are eight rows of the result, and the table stores the terms for the columns. In both products the table's terms include the constant term of the identity behind the shared rounds, the state R(0, 0) of block (0, 0) after two rounds, so in S′·A it is part of F rather than G.

The routine `prep` fills the table once per product, and the products with stored rows read the secret matrix from such a table too. The table has 32 bytes for each row and 256 more, which the loop reads ahead into. The Lean theorems about the tiles assume a table that was filled for the same variant (`mla` or `dot`, below), product and round keys. The table still holds the secret matrix after the last tile, and the calling Rust code [wipes it](5-constant-time.md#clearing-secrets-after-a-call).

### Multiplication with `MLA`

The by-element form of `MLA` multiplies eight 16-bit words by one word and accumulates the products, modulo 2¹⁶, into eight sums. S′·A multiplies a block of A by each of the eight words in a column of S′, while in A·S each word of the block multiplies the matching row of S. Either way, eight `MLA` instructions use the block exactly as AES leaves it, unshuffled. This is the `mla` variant.

Per block, the work is rounds 3 through 10, an XOR with the last round key, and eight `MLA`. That makes 17 operations when a fused `AESE`/`AESMC` pair is treated as one. Spread over the four vector ports of V2 and V1, they bound a block at 4.25 cycles. `MLA` executes on [two of the four ports](../bench/kernels/RESULTS.md#aarch64-ports), and on those two the eight multiplications need four cycles, within this bound. The two products run at [4.4 cycles per block](../bench/kernels/RESULTS.md#products-cycles-a-block-this-run--main-run--bound-at-these-rates) on V2 and at 4.4 to 4.6 on the two V1 machines we timed. N3, with two vector ports, has a bound of 8.5 cycles and comes in under 8.6.

### Multiplication with `SDOT`

N1's `MLA` throughput is one every two cycles, so a block cannot go below 16 cycles, and the `mla` tiles measure 16.2 to 16.3. N1 sustains four times that rate for `SDOT`. `SDOT` multiplies signed bytes, accumulating four products into every 32-bit sum. Entries of S and S′ lie between −12 and 12 and fit in a signed byte. Each 16-bit entry of A is written as 256h + l. High-byte and low-byte sums accumulate separately and are merged in a final step. The eight `MLA` are thus replaced by eight `SDOT`. The result is the `dot` variant.

The routines do not check the range of the secret entries, and the theorems for `prep` and the `dot` variants assume it. The sampler guarantees it for the matrices it produces. For a private key read in the draft's encoding, whose S goes through `prep` and the product with stored rows (`rows_as`) in decapsulation, it comes from the [range check at loading](5-constant-time.md#declassified-values).

`SDOT` treats both of its byte operands as signed. A high byte h of 128 or more is interpreted as h − 256. That alters the entry by 2¹⁶, a change that disappears modulo 2¹⁶. Read the same way, a low byte of 128 or more is off by 256, but in the fused loop the fix adds nothing to the instruction count. If the top bit of every low byte of the last round key is flipped, the signed value becomes l − 128 for all l. As a result, every entry of A is short by 128, and each result falls short by 128 times the sum of the corresponding row of Sᵀ or S′. These eight corrections are stored in the table and added once the tile is finished.

To split the bytes, S′·A spends two shuffles per block and A·S one. That brings a block to 19 or 18 operations, bounded at 9.5 and 9.0 cycles on N1's two vector ports. The tiles need 10.1 to 10.2 and 9.2. Sixteen registers are filled by the 32-bit sums, restricting A·S tiles to four rows. An S′·A tile cannot accommodate the sums of both bytes at the same time. Instead, the low bytes of A go to an unused quarter of the table and are multiplied in a second loop. No other fused loop stores any part of A.

If A is read from memory, as with the SHAKE parameter sets, no round key is available to alter, and `dot` corrects the low byte another way. Before the high byte is extracted, 128 is added to every entry. The addition carries one into h precisely when l ≥ 128, and those are exactly the cases where the signed reading of l is 256 too small. The [products with stored rows](../bench/kernels/RESULTS.md#products-with-stored-rows-as--sa-thousands-of-cycles-for-976-rows-1) need 601 thousand cycles for A·S and 1053 thousand for S′·A on N1, against more than 1900 thousand each for `mla`, with S′·A timed in calls of 16 rows. In calls of 24 rows, as the crate makes them on N1, `dot` needs [980 thousand](../tools/schedule/raw/graviton2-rows.txt) for S′·A.

## Interleaved Keccak

While a tile is using the vector ports, the general-purpose registers take on the operation's serial SHAKE work: squeezing the noise and hashing a key or a ciphertext. Gopal et al. call arrangements of this kind [function stitching](https://www.intel.com/content/dam/www/public/us/en/documents/white-papers/communications-ia-cryptographic-paper.pdf). Keccak advances by one round for every eight blocks of A, and for every twelve when the variant is `dot`. Within a tile, up to two states are permuted in sequence, and any blocks left over proceed with no Keccak work. Between one tile and the next, the calling Rust code absorbs input into one state and copies output out of the other. The product leaves enough general-purpose registers for a whole state. [Note 000003](../../000003-fast-mlkem-mldsa/writeup/keccak.md#interleaving-with-arithmetic) interleaves a permutation with ML-KEM and ML-DSA arithmetic, but keeps the state in memory between rounds.

Squeezing a noise matrix at n = 976 needs roughly 116 permutations, and hashing a public key or a ciphertext needs roughly as many. A product spans 122 tiles, enough to contain two such chains. The `dot` variant computes A·S in four-row tiles, of which there are twice as many, each permuting a single state. The noise, E or E′ with E″, is added after the multiplications, and its generation always fits inside the product. Interleaving a hash requires its input to be ready in time. Key generation qualifies, since it builds the public key row by row, and decapsulation does too, because it has the ciphertext at the outset. Encapsulation's tiles yield columns whereas the ciphertext is hashed row by row, which puts the hash after the product. The table shows the [time saved](../bench/RESULTS.md#976-aes-on-arm--less-time-than-ours-optionsso-without-the-interleaved-keccak) relative to a build without interleaving.

| Operation | Interleaved with the product | V2 | V1 | N1 |
|---|---|---|---|---|
| key generation | E, ahead of the rows, and the hash of the public key, behind them | 14.5% | 15.5% | 11.9% |
| encapsulation | E′ and E″ | 7.3% | 6.9% | 5.5% |
| decapsulation | E′, E″ and the hash of the ciphertext | 14.3% | 13.5% | 10.8% |

Across the [main run](../bench/kernels/RESULTS.md#cycles-that-a-permutation-inside-a-tile-adds) and a [separate run on other machines with the same cores](../bench/kernels/RESULTS.md#cycles-that-a-permutation-inside-a-tile-adds-this-run), and for the variants chosen by the crate, an interleaved permutation makes a tile longer by 133 to 145 cycles on V2 and by 130 to 153 cycles on N1. A standalone permutation costs 620 cycles on V2 and 862 cycles on N1. The standalone figure for V1 is 659 cycles. When a V1 tile permutes two states, each adds between 82 and 91 cycles on one machine and between 157 and 174 on the other. Tiles are used by the AES parameter sets alone, and the SHAKE parameter sets compute the noise and the hash separately from the product.

## A scalar Keccak round without rotations

Inside the product's loop, every instruction of the scalar round occupies an issue slot, which is why the round should be short. Implemented directly, a round needs 76 exclusive ors, 25 and-nots and 29 rotations. The aarch64 instructions `EOR` and `BIC` can rotate their second operand, and when they do, they [run at the rate of a plain `EOR`](../bench/kernels/RESULTS.md#instructions-alone-cycles-for-one-of-each) on V2, V1, N1 and N3, with a one-cycle latency in the case of `EOR`. [Becker and Kannwischer](https://eprint.iacr.org/2022/1243) (INDOCRYPT 2022) showed how to exploit this by postponing the rotations. Under this scheme a register contains its lane only up to a left rotation not yet applied, and we name that pending rotation the register's rotation offset.

Suppose, for instance, that at the start of a round x2 contains a lane at offset 44 and x7 contains a lane of the same column at offset 1. If ≪ and ≫ denote rotations, their sum is

    (x2 ≪ 44) ⊕ (x7 ≪ 1) = (x2 ⊕ (x7 ≫ 43)) ≪ 44,

which means that `eor x28, x2, x7, ror #43` computes it, placing the result at offset 44 in a temporary register, x28 in this case. More generally, the instruction rotates its second operand by the difference between the two offsets, and the result inherits the offset of the first operand.

If a round is to be the body of a loop, each lane must end the round at the offset it started from, and explicit rotations may be needed to achieve that. [s2n-bignum](https://github.com/awslabs/s2n-bignum)'s scalar round, taken from mlkem-native, is built on the same method and rotates three of the column parities. The operand order of each instruction is still free, and a suitable order leaves no rotation at all. One order of this kind is described in [note 000003](../../000003-fast-mlkem-mldsa/writeup/keccak.md#deferred-rotations), with three lanes at offset zero passing that offset on to their column parities. The order derived here is a different one, with every offset following from the round constant, itself at offset zero.

Write C[x] for the column parities and D[x] = C[x − 1] ⊕ (C[x + 1] ≪ 1) for the word that θ adds to column x. In the instruction that adds the round constant to lane 0, the constant is the first operand, and lane 0 lands at offset zero as a result. C[0] starts from lane 0, and D[1] is built from C[0] and C[2] with C[0] first, which puts both at offset zero. When D[1] is combined with a lane of column 1, D[1] is the first operand, and the lane's offset becomes its rotation ρ. The step π sends these five lanes to five distinct columns, and χ does not change their offsets, as each lane is the first operand of its result. One round later, C[1] to C[4] each take one of these lanes as first operand and inherit its offset. Any other lane is at the offset of its D[x] plus its ρ, and each D[x] is at the offset of a parity.

These rules determine all 25 offsets from those of lane 0 and the four lanes that lead C[1] to C[4], whatever offsets the other lanes had before the round, and the same values consequently come back after every round. Not counting the load of the constant, the round comes to [101 instructions](../bench/kernels/RESULTS.md#aarch64-loops) (76 `EOR` and 25 `BIC`). The only explicit rotations are at loads and stores of a state and where a block of output is written.

Combining one column with its D[x] before starting the last parity lets the round fit in 30 registers, 25 for the lanes and five as temporaries. Those 30 are all of the general-purpose registers except x18, which the platform reserves. A loop containing the round accordingly stores its pointers on the stack and reloads them at points where the round has a register free.

The tiles use this round, as do two of the row routines in the next section and the standalone permutation `sha3_keccak_f1600_x1_scalar`, which performs all other hashing on V2, V1 and N1.

| Cycles per permutation | V2 | V1 | N1 |
|---|---|---|---|
| `sha3_keccak_f1600_x1_scalar` | 620 | 659 | 862 |
| [bound](../bench/kernels/RESULTS.md#scalar-permutation-cycles-this-run--main-run--24--101-at-the-rate-of-scalar-eor-s2n-bignum-main-run--24--104) at the measured rate of scalar `EOR` | 510 | 607 | 809 |
| `sha3_keccak_f1600` of s2n-bignum | 666 | 723 | 929 |

`sha3_keccak_f1600` is the faster of the two scalar routines in s2n-bignum on these cores, and the standalone permutation runs in 7 to 9% fewer cycles than it does. As the three rotations are 3 of the 104 operations in that routine's round, they account for about 3%. The rest we attribute to scheduling. Note 000003's round likewise has 101 logical instructions, and a call that uses it to [absorb a block](../../000003-fast-mlkem-mldsa/writeup/keccak.md#deferred-rotations) costs 620, 671 and 878 cycles on V2, V1 and N1. On N3, where the crate uses the SHA-3 instructions, our scalar permutation is on a par with both of s2n-bignum's, at 956 cycles against [972 and 953](../bench/raw/other-arm.txt).

## Generating A with SHAKE128

When SHAKE128 expands A, Keccak can use both register files, and each state squeezes one row of A. We adopt Becker and Kannwischer's hybrid scheme. Two states share the vector registers, one in each 64-bit half, and the scalar round is interleaved with the vector rounds. The length of a vector round sets how many scalar states fit, and it depends in turn on how many ports execute the SHA-3 instructions `XAR`, `BCAX`, `RAX1` and `EOR3`. [Note 000003](../../000003-fast-mlkem-mldsa/writeup/keccak.md#hybrid-calls) treats these hybrids for general Keccak calls. The crate provides three routines for the rows of A.

`squeeze3` runs one scalar round alongside each vector round, and thus carries a single scalar state. Its targets are V1 and V2, cores that issue the SHA-3 instructions to [one of their four vector ports](../bench/kernels/RESULTS.md#instructions-mixed-cycles-for-one-of-each). Of the 111 operations in its vector round, just 31 use those instructions. Shifts and logical instructions on the other ports make up the remainder. As in note 000003, a search decides this [mix](../../000003-fast-mlkem-mldsa/writeup/keccak.md#mixing-instructions) one instruction at a time. Those 31 operations bound the round at 31 cycles. In practice a round needs 33.5 cycles on V2 and 33.8 on V1.

`squeeze4` targets cores lacking the SHA-3 instructions, N1 among them. On these a vector round has 159 operations and lasts long enough to cover two scalar rounds. It permutes one scalar state during the first twelve vector rounds and another during the last twelve, while the inactive state waits on the stack.

`squeeze2` is meant for cores where all vector ports execute the SHA-3 instructions. There a vector round has just 66 operations, fewer than the scalar round, and the two vector states run without any scalar state alongside. For serial hashes these cores use `sha3_keccak_f1600_x1_sha3`, which applies the same round to one state. On N3 it needs 811 cycles, against 956 for the scalar permutation; on V2 and V1 it needs 1554.

All three routines load their states once, retain them until the rows are finished, and write out the 168 bytes of every SHAKE128 block. The vector rounds realise π by renaming, writing results to other registers instead of moving any lane. Four rounds bring every lane back to its original register, which is why the loop body contains four vector rounds. Column parities carry over from one round to the next.

| Cycles per permutation of one state | V2 | V1 | N1 | N3 |
|---|---|---|---|---|
| `squeeze2` | 773 | 776 | | **414** |
| `squeeze3` | **268** | **270** | | 459 |
| `squeeze4` | 341 | 355 | **577** | 514 |
| s2n-bignum, four states (V2, V1, N1) or two (N3) | 349 | 372 | 651 | 419 |

Bold marks the routine the crate selects, and our figures include the stores. The last row lists the fastest multi-state routine in s2n-bignum for each core. These are general-purpose permutations that load and store their states on every call. The crate selects `squeeze2` on none of the eleven processors of the main run. [N3](../bench/kernels/RESULTS.md#a-core-with-the-sha-3-instructions-on-both-vector-ports) executes the SHA-3 instructions on both of its vector ports, and it is there that `squeeze2` is the fastest of the three.

Completed rows are multiplied from memory 16 at a time with `squeeze2`, 12 with `squeeze3` and 24 with `squeeze4`.

## Noise sampling

The `sample` routine turns SHAKE output into entries of the secret and noise matrices. FrodoKEM derives each entry from a 16-bit word r and a cumulative distribution table. Its magnitude is the count of table entries t satisfying ⌊r/2⌋ > t, which is equivalent to r > 2t + 1. The twelve bounds 2t + 1 reside in registers, and the routine works on sixteen words at a time: it compares them against the bounds with `CMHI` and subtracts the resulting masks, each 0 or −1, from a count. When r's low bit is set, a mask built from that bit negates the count. Branches and memory addresses are independent of the data.

## Variant selection

The crate selects its routines based on the features and core identifier reported by Linux.

| Core | Products | Rows from SHAKE128 | Single permutation |
|---|---|---|---|
| V1, V2 and V3, with the SHA-3 instructions | `mla` | `squeeze3` | scalar |
| others with the SHA-3 instructions | `mla` | `squeeze2` | SHA-3 instructions |
| N1 | `dot`, if the build enables `dotprod` | `squeeze4` | scalar |
| others | `mla` | `squeeze4` | scalar |

V3 receives the same routines as V2 and was not timed.

`dot` runs on N1 alone. On V2 and V1 a block costs 5.2 to 6.4 cycles in the `dot` tiles and 4.4 to 4.6 in the `mla` tiles. A·S with stored rows is faster with `dot` on these cores, needing 349 and 397 thousand cycles versus 477 and 478. `dot` is not selected on them, because Arm lists `SDOT` as data-independent in recent editions only ([chapter 5](5-constant-time.md#other-unlisted-instructions)).

## Routines and code generation

All 14 FrodoKEM routines and both Keccak permutations are produced by the script [gen_frodo_aarch64.py](../code/src/frodo/asm/gen_frodo_aarch64.py).

| Routine | Variants | Computes |
|---|---|---|
| `prep` | `mla`, `dot` | the table of a product: the secret matrix, beside the AES terms F or G |
| `as`, `sa` | `mla`, `dot` | one tile of A·S or S′·A, with interleaved Keccak |
| `rows_as`, `rows_sa` | `mla`, `dot` | the products with rows of A read from memory |
| `squeeze2`, `squeeze3`, `squeeze4` | | rows of A from SHAKE128 |
| `sample` | | the noise distribution, in place |
| `sha3_keccak_f1600_x1` | `scalar`, `sha3` | one Keccak permutation |

Within the product and Keccak loops, instruction order is supplied as data, the outcome of a search on measured times. The generator loads it from [schedule_aarch64.txt](../code/src/frodo/asm/schedule_aarch64.txt), along with the padding placed ahead of some loops and the positions where a tile reloads its table pointer, and any order that swaps two dependent instructions is rejected. An `AESMC` always comes directly after its `AESE`, because the cores fuse the pair, and register allocation for the scalar round's temporaries happens after the order is settled. For the vector rounds of `squeeze3` the search also picks the registers and the steps that use SHA-3 instructions, and the resulting rounds are saved as text in [sha3_rounds_aarch64.txt](../code/src/frodo/asm/sha3_rounds_aarch64.txt).

[tools/schedule](../tools/schedule/README.md) performs a search of this kind by simulated annealing on the ratio of the times of old and new code, the method of [note 000002](../../000002-fast-p521-p384/writeup/12-search-measure.md#searching-for-instruction-schedules). Rather than the stored order, its starting point is the routine in the form the generator emits, with instruction kinds spread evenly. After 30 minutes per routine on V2, V1 or N1, most [results](../tools/schedule/README.md#results) for the routines the crate picks on each are no more than 1% off the crate's times. The `mla` tiles trail by 2 to 4% on V1, and by 1 to 5% when a single order is searched jointly for V2 and V1.

Each routine has one order in the crate, shared by every core that selects that routine, and an order tuned for one core can be up to 12% slower on another. `squeeze3` gains roughly 2.5% from a search on V2 or on V1, while a single order searched for both cores makes it 5% faster on V2 and 1.4% slower on V1. A gain in the search's calls also need not transfer to the crate's. The order found for `rows_sa_dot` runs 5% faster on N1 in the search's 16-row calls, yet [0.8% slower](../tools/schedule/raw/graviton2-rows.txt) in the 24-row calls that the crate makes on that core.

The [Lean proofs](../lean/README.md) concern the generated machine code and are indifferent to how an order was found. Changing the order, the padding, or a reload point alters nothing but the machine code read by the proofs. New `squeeze3` rounds also change the list of registers between rounds in that routine's proof. [prove.py](../tools/schedule/prove.py) builds the proofs for the result of a search and rewrites that list; `check.sh` runs it on x86-64 orders only.
