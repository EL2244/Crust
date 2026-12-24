# Code for the tower of hidden Keccak layers

This folder holds the code behind [the tower page](../../../notes/recursion/keccak-layer-tower.md): the tower's prover and verifier, the base layer's circuit, and scripts for the parameters, error bounds and byte counts. The Rust code runs only on x86-64 processors that support AVX-512 (VBMI2), GFNI, VPCLMULQDQ and the SHA instructions. It is not constant-time.

## Running the towers

    bash run.sh aggregate-d2 test-sorted   # any names in tower/params, or none for all
    bash run.sh tests
    bash run.sh rounds

Each name refers to a parameter file, `tower/params/NAME.txt`, whose format is described in `tower/params/FORMAT`. Results go to `runs/NAME.out`, which lists for each proof its size in bytes, both in total and per layer, the prover's time in core-seconds, and the verifier's time in seconds on one core. Sizes depend on the paths, and proving times on the nonce searches. The provers may require as much as 3 GB, and their memory grows with the number of threads.

| Names | Towers |
| --- | --- |
| `aggregate-c1`, `-c2`, `-d1`, `-d2` | The four aggregate towers of Section I. The letter says whether the upper layers follow Section C or use the deep pin, and the digit counts the hidden layers |
| `aggregate-d1-every` | Every Keccak round committed in the last layer |
| `aggregate-seeds` | Seeds in the hidden layers |
| `test-*`, `proxy-*` | The test case in its variants and the larger witnesses, over a BLAKE2s preimage |
| `paired-*` | A last layer alone, on 214 Keccak calls, with a plain tree and with a sorted one |

`tests` first runs the unit tests. It then runs small towers with flipped bits, altered messages and a false statement. Finally it runs a full-size aggregate with dropped transactions, a different list, flipped bits and a modified inner proof. `rounds` confirms that the rounds, seeds, grinding and Keccak calls in the program match the ones counted by `certify.py`, and gives the peak memory of one run.

## The tower

| Files in `tower/src` | What they hold |
| --- | --- |
| `relation.rs` | What a layer asks of its relation: a layered circuit (Section A), or any front end (Section K) |
| `rounds.rs` | Frobenius rounds, folds, tails and the change of field (Section B) |
| `commit.rs`, `packing.rs`, `pinfield.rs` | The two tests of the committed word: polynomial multipliers and the deep pin |
| `trace.rs`, `blake2s.rs` | The virtual Keccak trace (Section D), and the circuit for BLAKE2s |
| `layer.rs`, `link.rs`, `tower.rs` | One layer, the calls and equations that open it (Lemma 9), and the stack |
| `transcript.rs`, `seeds.rs` | The challenge hash, the nonce chain (Section H) and seeds (Section G) |
| `encode.rs`, `tree.rs`, `sorted.rs` | The encoder, by the additive FFT of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), and the trees |
| `field.rs`, `small.rs`, `weights.rs`, `keccak.rs`, `sha.rs`, `sha512.rs`, `sha2.rs` | Fields and hashes. `bin/kernels.rs` and `bin/relations.rs` time them |

The challenge hash is SHA-256 in every tower. The encodings that the page leaves open are these.

- A fold's claim is divided by a power of its challenge, so a challenge of zero is refused.
- The polynomials z' and h are written as their values at the points zeta_j and their quotient by the product of the minimal polynomials. The last layer leaves out the first value, the last coordinate of y', and the q lowest coefficients of each polynomial that is checked against columns.
- A hidden layer with digests sends a message of at most 256 bits in the clear.
- The chain's sets have 9 * 2^j values. For the largest j, its state is a digit below 9 and 2j + 46 bits.
- Seeded layers grind their last round with the challenge hash, and expand seeds under a 256-bit digest of the statement.
- The sorted tree hashes its leaves with SHA-512, but keeps the transcript of Section E. So Corollary 1 does not cover the towers that use it.
- The id is a digest of the parameter file and, for aggregates, of the base circuit and the registry's key. Only the base layer's transcript also absorbs its equations.

## Scripts

Run `python3 NAME.py`. The output is stored in `NAME.out`.

- `layer_checks.py` checks the inverse of chi and its left operands (Lemma 7). It runs Frobenius rounds over small fields, trying every challenge against sampled false claims (Lemma 2). For a two-layer tower with 128-bit rounds and 217 hidden calls, it computes the round errors, the rewinding bound (Theorem 5) and the byte counts.
- `round_errors.py` computes the first round's error, the bits that the last round must grind, and the rewinding bound, for layers with 132-bit rounds that follow Section C. It covers every layer of the towers over a BLAKE2s preimage (the "proxy"), and the layers above the base in the towers over an aggregate.
- `composition.py` finds the number of queries at which the layers' errors sum to 1/2. With hidden layers, these sums rest on the random-oracle heuristic (Section F). It repeats them for a challenge hash that iterates a compression function (Section J). It also sets the bytes saved per block against the added verification time, from the stored runs.
- For the hidden layer of the test case, `seeds.py` works out which seed lengths Lemma 11 allows, and also the length and constants of the nonce chain (Theorem 7).
- `summary.py` prints a line per tower in `runs/`. The stored runs were made on three cores of a Xeon Platinum 8375C.
- `certify.py` loads the parameter files in `tower/params` and prints, for every round, its bits after grinding, followed in parentheses by the bits ground. It works with exact binomials. It also tests the side conditions, the bounds on paths, the state of the chain, the seeds (Lemma 11) and the terms of the sorted tree.
- For each tower, `model.py` reports the mean length in the program's encoding, and a time worked out from the unit costs in `shape.py`, the library that these scripts share.
- `agree.py` is the comparison behind `run.sh rounds`.
- `search.py` writes the parameter files. It trades bytes against that time over a grid, and stops at a target length for each tower.

## The base layer

`base-layer/` aggregates transactions into an inner proof, which its output calls a "level-9 stamp": the proof with its statement, at level 9 of the tree of merges. It builds the circuit that checks this proof (`circuit.rs`), and has the block front end of Section K, which reduces the circuit to one linear claim on the witness bits (`front.rs`, with Lemma 13 in `low_rank.rs`). The first five modes below run its rounds interactively, on pseudorandom challenges of at most 64 bits, and evaluate the last claim directly on the witness. The test notes are placed directly in the ledger.

The program uses the crates in [`shared/blake3-proof`](../../shared/blake3-proof), and needs x86-64 with AVX-512. In `base-layer/`, run

    RUSTFLAGS="-C target-cpu=native" cargo run --release -- MODE [TRANSACTIONS] [TRIALS]

The output is stored in `MODE.out`.

- `size 128` prints the circuit's counts, the bytes of the accumulator and of the table rounds' challenges ("seeds"), and the sizes of the inner proof and of the ordinary wrap, before and after dropping transactions. The inner proof's size varies by about 1% between runs.
- `cheat` runs a prover of false public values against 8-bit challenges, and counts how often each round lets the false claim become true.
- `flip` flips witness bits, and compares whether the last claim holds with whether the result is still a witness. They agree in all 400 stored trials. In three of them, all in a block's 64-bit word 189, the result is still a witness.
- `reject` alters seeds, roots, witness bits outside that word, and the inner proof. The last claim fails in every stored case.
- `checks` shows what each of the circuit's checks is for. It switches them off in turn ("deleted"), and prints `true` when a false registry of circuits, or a false root, key or seed, then gets through. A false seed meets two checks.
- `front 3` runs the front end as the tower calls it, on hashed challenges, for four fields and grids. The packed claim holds with the messages known or hidden, and fails when a message or the witness changes.
- `wrap 128` times the merging and the ordinary wrap. The stored run is on one core of a Xeon Platinum 8375C.
- `inner TRANSACTIONS SEED FILE` stores an inner proof, which `src/bin/aggregate.rs` compresses with a tower.

The checks that can be switched off are these.

| Name | What it checks |
| --- | --- |
| `agg.acc` | The accumulation of the inner proof's deferred claims |
| `star.table` | Each table round's message against the running claim |
| `star.final` | The table rounds' last claim against the registry |
| `star.key`, `star.root`, `star.seed` | The registry's key, the statement and the seeds against their public values |
