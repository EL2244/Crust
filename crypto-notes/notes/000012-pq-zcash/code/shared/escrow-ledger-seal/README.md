# Wallet proofs with encrypted witnesses, for a full payment

In two of our constructions a wallet proof carries its own witness, encrypted, so that the security proof can read the witnesses of a whole chain without rewinding every proof. This Rust crate measures what that costs. It compiles [the registry design's](../../../notes/systems/registry-specification.md) payment, with two inputs, two outputs and BLAKE3 as its hash, into such a proof, and replaces 128 of them with one block proof. The payment signs with [the ladder hypertrees](../../../notes/signing/ladder-hypertree-signatures.md), in the parameter set whose one-time signatures need no field arithmetic (the *skip set*), at 656 hash calls per signature in place of the design's 640, and takes about 1,800 calls in all. In the code the encrypted witness is the *escrow*, a wallet proof is a *leaf*, and the block proof is the *seal*.

The key is the wallet's own, and no authority holds a copy. The extractor, which exists only in the security proof, recovers it from the prover's random-oracle queries. The argument `ppk` chooses between [a registered key](../../../notes/recursion/registered-escrow-leaves.md) (0) and [a key per proof](../../../notes/recursion/keeled-escrow-nodes.md) (1). Someone who has recorded a wallet's proofs can decrypt them after stealing its seed or, with a key per proof, after being given the secret that views its sent payments (Section F of each page).

## Running it

The crate needs x86-64 with AVX-512. Build it with

    RUSTFLAGS="-C target-cpu=native" cargo build --release --features w512

The feature makes the wallet proof's Merkle trees binary with 64-byte nodes, in place of ternary with 45-byte ones. `sh checks.sh` runs every program on example arguments, and writes `NAME.out` without the timings. [`timings.py`](../../recursion/registered-escrow-leaves/timings.py) times `leaf` and `seal` beside plain recursion.

| Program | What it does |
|-|-|
| `leaf` | Prints the sizes and times of one wallet proof |
| `seal` | Prints a block proof's round errors, size and times, tries cheating wallets and aggregators, and drops transactions. It also runs Vis, the extractor's step that reads the ciphertexts from the aggregator's oracle queries. The proofs use a list decoder for this. Here it interpolates the committed word from each of the disjoint sets of positions that determine it (the cosets of the encoding), until one fits |
| `decode` | Sizes the compiled circuit, checks that it decrypts and simulates, and fuzzes it against the relation computed directly |
| `form` | Checks that the compiled gates have the form of Section B of the page on registered keys: at most 16 products in a gate, public constants for each lane, and the ciphertext only times one switch. It also catches seven planted changes of the circuit |
| `total` | Runs decryption on random statements, ciphertexts and keys |
| `extract` | Tries honest, simulated and false wallet proofs. It also recovers a registered key by rewinding: it makes one commitment answer two challenges, which a wallet must never do |
| `activation` | Tests the circuits that register a key and renew it |

In `src/`, the relation is `relation.rs`, its compiler is `compiler.rs`, and the two proofs start from `leaf.rs` and `seal.rs`. [The registered-key prototype](../../recursion/registered-escrow-leaves/) shares the proofs' modules.

## Where it stops

The prototype gives costs, which Section J of [the page on registered keys](../../../notes/recursion/registered-escrow-leaves.md) reports, and no theorem covers it as a whole. With a key per proof, it leaves out the shares and tags that force the key into the prover's queries, so that mode is unsound.

Its wallet proof uses other weights than the pages do for rows and glue (Section J of the page on registered keys). Its block proof differs from those that the two pages analyze. It is bit-sliced across the 128 wallet proofs, so all of them must open the same positions, which takes a round trip to the wallets. The example is sized for about 100 bits: the block proof's own trees have 28-byte SHAKE256 nodes, and each round has at least 103 bits, grinding included. `errs` in `seal.rs` computes these round errors from the degrees, list sizes and numbers of positions. A proof that they bound the soundness of this layout is an open problem.

The circuits are tested rather than proved correct. Randomness is seeded, test labels come from the generator SplitMix64, and the 128 wallet proofs repeat a few wallets.

The circuits also accept a preimage of the value `crs`, as a simulation trapdoor, so whoever knows one can forge proofs. A real verifier must fix `crs` as a public constant of which nobody knows a preimage. This one takes it from the statement, and the tests choose a value whose preimage they know.
