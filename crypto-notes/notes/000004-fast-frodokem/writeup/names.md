# Terms and names

This page defines the terms common to the chapters and the tool pages, and the names of routines, variants and builds in the tables. The [README](../README.md) introduces the ideas behind them.

## Terms

| Term | Meaning |
|---|---|
| the crate | `fastfrodo`, our implementation in [code/](../code/): Rust around 40 assembly routines |
| routine | one of these 40 assembly functions, 24 for x86-64 and 16 for aarch64 |
| wrapper | a Rust function that passes slices to a routine |
| the draft | the [Internet-Draft](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/) of FrodoKEM, version 03, which the crate implements |
| standard sets, eFrodoKEM sets | the draft's six FrodoKEM parameter sets and its six ephemeral ones, which have no salt |
| AES sets, SHAKE sets; 976-AES | the sets that expand the public matrix A by AES-128 or by SHAKE128; a set is named by its dimension n (640, 976 or 1344) and this choice |
| the draft's encoding, seed form | the two stored forms of a private key: s, the public key, Sᵀ and the hash pkh of the public key; or the seeds of key generation and pkh |
| load, loaded key | reading a key from bytes, with its checks, and the unpacked key that results |
| product | A·S in key generation or S′·A in encapsulation and decapsulation, for the secret matrix S or S′ |
| fused, buffered | a product that multiplies each block of A as it leaves AES, or one that first stores four rows of A |
| stored rows | rows of A that were written to memory before they are multiplied, as in the SHAKE sets |
| strip, step, tile | the rows or columns of A along which a fused loop advances; one pass of the loop on x86-64; the part of a product that one call computes on aarch64 |
| shared rounds; F, G | the first two AES rounds, computed once for each row and each strip; the state of block (i, j) after them is [F(i) ⊕ G(j)](../README.md#sharing-the-first-two-aes-rounds) |
| port bound | the least number of cycles that a loop needs, from the count of its instructions on each execution port |
| chain | one of the three serial runs of about 116 Keccak permutations in an operation at n = 976: for the secret matrix, for the noise and for a hash |
| interleaving | running a scalar Keccak permutation inside a product, on the general-purpose registers |
| the sampler | the routine that turns random words into entries of the secret and noise matrices |
| the rule on loaded words | on x86-64, a word loaded into a general-purpose register reaches no address or jump without a fence; [chapter 5](5-constant-time.md#loads-on-zen-3-and-zen-4) has the full rule and the effect on Zen 3 and Zen 4 behind it |
| main run, second run | the [timings](../bench/README.md) on eleven processors against liboqs 0.15, and those on eight processors against three libraries |

Note [000002](../../000002-fast-p521-p384/README.md) of this repository treats P-384 and P-521; note [000003](../../000003-fast-mlkem-mldsa/README.md) treats ML-KEM and ML-DSA. The Lean proofs build on notes [000014](../../000014-standards/README.md), which states standards in Lean, and [000015](../../000015-processor-model/README.md), which models both processors.

## Routines and variants

`as` in a name denotes A·S, and `sa` denotes S′·A. A *variant* is a method of computing a product, chosen by the processor.

| Name | Architecture | What it is |
|---|---|---|
| `aes_as_*`, `aes_sa_*` | x86-64 | a product with A from AES |
| `vnni`, `wino`, `vl` | x86-64 | fused variants: 512 bits, 512 bits with Winograd's inner product, 256 bits |
| `vaes`, `aesni` | x86-64 | buffered variants, with two blocks or one for each AES instruction |
| `shake_rows8`, `shake_rows4_vl`, `shake_rows4_avx2` | x86-64 | rows of A from SHAKE128, eight or four at a time |
| `sponge2` | x86-64 | two SHAKE streams at once, one absorbing and one squeezing |
| `as_*`, `sa_*` | aarch64 | one tile of a product with A from AES |
| `mla`, `dot` | aarch64 | variants that multiply by `MLA` or by `SDOT` |
| `prep_*` | aarch64 | fills the table that a product reads: the secret matrix, beside F or G |
| `squeeze2`, `squeeze3`, `squeeze4` | aarch64 | rows of A from SHAKE128, on two, three or four states |
| `rows_as_*`, `rows_sa_*` | both | a product with stored rows |
| `sample` | both | the sampler |
| `sha3_keccak_f1600_*` | both | Keccak permutations on one state (`x1`) or two (`x2`) |

## Labels in the benchmark tables

| Label | Meaning |
|---|---|
| ours, oqs, wolf, team | the crate, liboqs, wolfSSL and the FrodoKEM team's PQCrypto-LWEKE |
| ours-*word* | the crate [built with switches](../bench/README.md#additional-builds) and run with the setting *word*: a variant, `inner` or `no-inner` (interleaving on or off), `512` (512-bit routines where the crate would choose 256 bits), `baseline` (AVX-512 and VAES, or the SHA-3 instructions, hidden) |
| ours-madd | the crate [without `VPDPWSSD`](../bench/alt/README.md) |
| repeated, pause, cold | calls back to back; one call after 10 ms of scalar code; one call with the L2 cache cold |
| idle, chain, wide, sort, same | what the core's other thread runs: nothing, one or eight sequences of dependent additions, a sort, or the same operation |
