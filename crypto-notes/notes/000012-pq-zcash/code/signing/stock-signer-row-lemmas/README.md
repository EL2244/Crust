# The circuit that verifies one ML-DSA-87 signature

This crate builds the circuit `ml` of [the page on its constraints](../../../notes/signing/stock-signer-row-lemmas.md), in form Y and form X, and proves it alone. The region Q is variant 6 of [the signature circuit](../../shared/signature-rows), and the prover is that of [blake3-proof](../../shared/blake3-proof). It needs AVX-512 and carry-less multiplication, and is not constant-time.

| File | What it holds |
|-|-|
| `src/lib.rs` | The two regions, their witnesses, the glue, and the signature read back from a solution |
| `src/expand.rs` | Form X's bit constraints: Lemmas T, A, J and D |
| `src/column.rs` | Form X's product constraints: Lemma R |
| `src/hash.rs` | The ledger's hash, for a test network and a zero chain identifier, and the header |

    export RUSTFLAGS='-C target-cpu=native'
    cargo run --release --bin counts
    cargo test --release

`counts.out` has the sizes by part, for tables of 208 words per block. [The main page's code](../stock-mldsa-proof/) puts the circuit into the recursion and times it.

The tests take about a minute. They compare both forms with the `fips204` and `ml-dsa` crates on valid, altered and boundary signatures, and read each accepted signature back from its witness. They run Lemma J on streams with up to 40 rejections and Lemma D on boundary values, flip bits in a sample of all committed words, and force false witnesses through the prover. Three tests show what Section 5 of the page describes: the open seat, the alias and the damaged column. The range, hint, weight and sampler constraints of Q have tests of their own in `signature-rows`, the first two on all values.
