# Timing of individual routines

[kernels.c](kernels.c) invokes every assembly routine of our Rust crate ([names](../../writeup/names.md#routines-and-variants)) that the processor supports, by its symbol and at n = 976. [s2n.c](s2n.c) does the same for s2n-bignum's Keccak routines. `../build.sh` compiles both alongside the assembly sources, and `../run.sh` relies on [solo.c](../solo.c) to time repeated calls. Results are tabulated in [RESULTS.md](RESULTS.md). Within the names, `as` denotes the matrix product A·S and `sa` denotes S′·A. A tile is the portion of a product that one call computes.

| Name in `../raw/` | What is timed |
|---|---|
| `aes_as_*/0`, `aes_sa_*/0` | one product, with A expanded by AES |
| `aes_as_*/116`, `aes_sa_*/116` | the same, with 116 blocks of SHAKE256 output interleaved |
| `sa_*/c`, `as_*/c` (aarch64) | all tiles of one product, each permuting c interleaved Keccak states |
| `shake_rows*` | all 976 rows, 12 blocks each |
| `squeeze2/100`, `squeeze3/100`, `squeeze4/100` | 100 calls of 12 blocks |
| `rows_as_*`, `rows_sa_*` | products with 976 rows, read from one batch of stored rows; on aarch64 `rows_sa_*` takes 16 rows a call, where the crate passes 12, 16 or 24 by core |
| `sponge2_*` | 116 blocks: absorbing and squeezing, or only one of them |
| `keccak*/100` | 100 calls |
| `sample`, `prep_*` | one call, on 8n words |

[ports.py](ports.py) generates loops of independent instructions, alone and in mixes, and their timings show which instructions share execution ports. The instructions used are 512-bit ones on x86-64 and vector and scalar ones on aarch64. The final two sections of the tables are produced by [design.py](../design.py). They cover aarch64 instruction rates, timed by `../run.sh ports`, with the bounds derived from them, and each loop's instruction counts as read from the assembly.
