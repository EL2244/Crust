# Code for generational nullifiers

These programs go with [Generational nullifiers](../../../notes/sets/generational-nullifiers.md). They compute its figures, prove its relation in a real proof system, and try to spend twice on a small model of its ledger. The model says *lane* for an account, and *aggregate* for a merged proof.

The scripts need Python 3, and those in `model/` need the `blake3` package. Each `NAME.out` is the output of `python3 NAME.py`, run in its folder.

| File | What it does |
|-|-|
| `params.py` | Computes validators' memory, the caps, the sizes of tables and covers, the odds factors against the lower bound, byte counts, the generic security bounds, the cores for merging and the ladder's costs. It also searches small ladders exhaustively for a double spend, and checks on random nested schedules that every active table slot lies in the cover. It reads call counts, the proof size and merging times from `circuit/counts.out`, `circuit/bench.out` and `circuit/merge.out`. |
| `scale.py` | Computes the cost of more claim slots, the depth of merging for a full block, a prover's queries, and the terms for extraction and for the hypertree signature at $2^{45}$ segments. It reads `circuit/counts.out`, `circuit/bench.out` and `circuit/merge.out`. |
| `lottery.py` | Computes what it costs to fill a class, with and without grinding, the tail bound of Theorem 4(5), how items 4 and 5 compare with item 1, and the factors after Theorem 6. |
| `signature_bits.py` | Computes the forgery bound of the limited-use signature by number of signatures, and for the weakest of many keys. |
| `model/prim.py`, `ledger.py`, `wallet.py`, `common.py` | Model the hashes, trees, tables and signatures, the relation, consensus, aggregates and the wallet. |
| `model/test_classes.py` | Searches for double spends, on abstract schedules and on the model ledger, and simulates random traffic. It also removes checks one at a time, to confirm that some invalid segment then passes. |
| `model/test_bindings.py` | Runs attacks on our relation with and without the binding that stops each, and submits invalid claims, balances, signatures and aggregates. It also mines five double spends that pass once the model stops checking the width of a hash input, the form of a witness, the length of a label or the index of a covered segment. |
| `model/counts.py` | Counts the relation's hash calls, with binary trees. |
| `table-build/` | Times sorting and building the tree for a table of $3\cdot 2^d$ keys, on one core: `cargo run --release -- 24` for $d=24$, as in the saved output. |
| `circuit/` | The relation R0 to R9 as a circuit, described below. |

## The circuit

The Rust crate in `circuit/` builds the relation on [the shared prover](../../shared/blake3-proof), with ternary trees at full depth. It needs AVX-512 and carry-less multiplication.

    cd circuit
    export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
    cargo run --release --bin counts
    cargo test --release -- --test-threads=1 --nocapture

| Program | What it does |
|-|-|
| `counts` | Counts hash calls by rule, class, claim slots, outputs and signature. |
| `bench` | Proves and verifies a segment in each class, under the hypertree signature and under the limited-use one (`few`). It also evaluates the hiding bound for each parameter set. |
| `merge` | Merges 16 proofs of class 0, then 8 copies of that merge, and wraps the result twice. |
| `tests/relation.rs` | Runs an account through the classes, recovers each new state from the public input alone, and gives for each named check an invalid segment that passes once this check is deleted. `tests.out` lists the checks. Some invalid segments also go through the prover, and the verifier refuses them. |

`ledger.rs` builds witnesses on sparse trees, at a chosen height of the page's schedule. It holds no consensus rules, which are in the Python model. There is one circuit for each class, number of claim slots and number of outputs. The proof's statement is a digest of the public input. The burns, keys, simulation target and prover's randomness are fixed test values.

## How the model differs from the page

The model uses real BLAKE3, but its proofs are ideal: proving checks the relation and returns a token for exactly that statement. Each hash tag fixes the widths of its arguments, apart from a memo, which comes last; the model refuses any other width.

It leaves out three rules that Theorems 1 and 2 do not use. Blocks have no class caps (C5), the wallet reads tables directly instead of querying a cover (W3), and the first claim of a genesis is not compared with its birth height (part of R3).

It also simplifies. Periods are regular and the top class is fixed. Tree nodes carry no level in their tag, and the draw has 24 bits. Any segment may issue value, and an account signs under one key.
