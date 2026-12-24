# Shared code

The libraries and prototypes here serve several pages. Each folder's README says what it holds and how to run it.

## Prototypes of whole designs

| Folder | What it holds |
|-|-|
| [`recursive-proof`](recursive-proof/) | The recursive design's proof, its sixteen circuits and a test ledger |
| [`cell-prototype`](cell-prototype/) | A prototype of the cell design |
| [`sealed-cells`](sealed-cells/) | Prototypes of the sealed-cell and standard-parts designs |
| [`blake3-proof`](blake3-proof/) | A proof system for BLAKE3, and payments built on it |

## Wallet proofs

| Folder | What it holds |
|-|-|
| [`escrow-ledger-seal`](escrow-ledger-seal/) | Wallet proofs with encrypted witnesses, for a full payment |
| [`flat-proof`](flat-proof/) | Shared parts of two short proofs for BLAKE3 circuits |
| [`flat-releases`](flat-releases/) | Real payments of the flat design, for its block prover |
| [`group-proof`](group-proof/) | The logged design's wallet prover |
| [`ring-proofs`](ring-proofs/) | Proofs of the ring relations of shifted ML-DSA keys |
| [`signature-rows`](signature-rows/) | Checking ML-DSA signatures inside a wallet proof |
| [`stream-proof`](stream-proof/) | Streaming proofs, at small and insecure parameters |
| [`wallet-proof`](wallet-proof/) | The tower design's wallet proof, and its batch proof |

## Batch and block proofs

| Folder | What it holds |
|-|-|
| [`keccak-batch`](keccak-batch/) | A wallet proof and the layers of a batch prover for Keccak |
| [`keccak-block-proof`](keccak-block-proof/) | The flat design's block proof |
| [`masked-seal`](masked-seal/) | The masked seal, which aggregates wallet proofs |
| [`proof-node`](proof-node/) | BLAKE3 proofs that verify other proofs |
| [`terminal-common`](terminal-common/) | Common parts of the layered block provers |
| [`terminal-layers`](terminal-layers/) | Layers of a block proof |

## Signatures and delivery

| Folder | What it holds |
|-|-|
| [`aes-signer`](aes-signer/) | Reference code for the AES-256 proof signature |
| [`key-proof`](key-proof/) | A signature that proves knowledge of a BLAKE3 preimage |
| [`shifted-keys`](shifted-keys/) | Lattice signatures under shifted keys |
| [`standard-vectors`](standard-vectors/) | Published vectors, run through our ML-KEM, ML-DSA and SLH-DSA code |
| [`private-read`](private-read/) | Reading a record privately from one server |
| [`uniform-ciphertext`](uniform-ciphertext/) | Writing an ML-KEM ciphertext as uniform bytes |

## Device firmware

| Folder | What it holds |
|-|-|
| [`cortex-emulator`](cortex-emulator/) | A Cortex-M4 emulator with a cycle model and fault injection |
| [`device-kit`](device-kit/) | Hashes, ring arithmetic and ports that the signers share |
| [`device-shell`](device-shell/) | The wallet shell, which shows a request and calls a signer |
| [`hash-tree-device`](hash-tree-device/) | The hash-tree signers |
| [`mldsa-signer`](mldsa-signer/) | ML-DSA |
| [`shifted-key-device`](shifted-key-device/) | Signers for keys that the device shifts |
| [`slh-signer`](slh-signer/) | SLH-DSA |

## Arithmetic and hashing

| Folder | What it holds |
|-|-|
| [`binary-kernels`](binary-kernels/) | Binary-field and hash kernels |
| [`blake3-lanes`](blake3-lanes/) | Keyed BLAKE3, 16 hashes at a time |
| [`box-arithmetic`](box-arithmetic/) | Ring arithmetic for private lookups |
| [`flat-oracles`](flat-oracles/) | The flat design's random oracles, and its measured sizes |
| [`neon`](neon/) | Kernels for AArch64, and the 128-bit x86 intrinsics on it |
| [`ring-fold`](ring-fold/) | Arithmetic for the lattice folds |
| [`simd`](simd/) | Vector primitives for binary fields, AES and BLAKE3 |
| [`simd-ntt`](simd-ntt/) | A vector NTT modulo 30-bit primes |
| [`tower-kernels`](tower-kernels/) | Kernels for binary tower fields |
| [`wide-field`](wide-field/) | Arithmetic modulo a 255-bit prime |

## Sizes, bounds and models

| Folder | What it holds |
|-|-|
| [`flat-counts`](flat-counts/) | Sizes and bounds for the flat design's format |
| [`ledger-readings`](ledger-readings/) | The flat design's security bounds, in numbers |
| [`logged-design`](logged-design/) | Models shared by the logged design's scripts |
| [`merge-bound`](merge-bound/) | The extraction bound for merged proofs |
| [`one-time-key-reuse`](one-time-key-reuse/) | The cost of forgery when a one-time key signs twice |
| [`polynomial-test`](polynomial-test/) | A cost model for Ligero with polynomial challenges |
| [`row-tails`](row-tails/) | Errors and sizes of proof tails |
| [`tachyon-sizes`](tachyon-sizes/) | The sizes of Tachyon's proofs and payments |
| [`tower-ladder`](tower-ladder/) | The quantum bound for a tower of proofs |
| [`wallet-reads`](wallet-reads/) | What a wallet's private reads cost |
| [`lattice_size.py`](lattice_size.py) | Core-SVP estimates for LWE and SIS instances, with [its output](lattice_size.out) |
| [`lattice_prices.py`](lattice_prices.py) | Our main LWE instances under the dual and hybrid attacks too, with [its output](lattice_prices.out). It reads [stored runs](lattice_prices.json) of the [lattice estimator](https://github.com/malb/lattice-estimator), which [`lattice_prices_estimator.py`](lattice_prices_estimator.py) repeats under SageMath |

## Tools

| Folder | What it holds |
|-|-|
| [`assembly_sizes.py`](assembly_sizes.py) | Runs the generators of assembly and compares what they write, with [the sizes](assembly_sizes.out) |
| [`assembly_test.py`](assembly_test.py) | Short tests of the stored assembly files against the references of their folders, with [the results](assembly_test.out) |
| [`landing_pads.py`](landing_pads.py) | Tests that the assembly for AArch64 and x86-64 has landing pads, with [the results](landing_pads.out) |
| [`landing_steps.sh`](landing_steps.sh) | Runs assembly for x86-64 under the rules of landing pads and shadow stacks, with [the results](landing_steps.out) |
| [`keccakf.h`](keccakf.h), [`keccakf.py`](keccakf.py) | Keccak-f[1600] as in FIPS 202, one state at a time |
| [`gate-statement`](gate-statement/) | A benchmark statement on Grøstl's permutation |
| [`lean-native`](lean-native/) | Running the Lean validators as native programs |
| [`row-layout`](row-layout/) | Laying out operations as constraints |
