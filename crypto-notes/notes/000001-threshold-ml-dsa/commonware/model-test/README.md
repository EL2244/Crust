# chain-model-test

This crate holds test cases for those parts of Rust's library, of `bytes` and of Commonware's ordered maps that are modelled in Lean in the refinement proofs of these crates. Each case records the outcome of the Rust code on given inputs, panics among them, as a reference for checking the models. They are run together with the cases of [model-test](../../code/common/model-test).

## Running the cases

```
cargo run --release -p chain-model-test -- 200
```

The command, run from commonware/, prints only the Rust side, giving the result of every case on random inputs and on inputs formed from pairs of edge values. The check is done by [run.sh](../../lean/ties/test/run.sh), run as `bash test/run.sh 200` from lean/ties. It runs the cases in Rust and, after translation, in Lean on the same inputs, then compares every result, including panics.

## Limitations

- The models of maps, sets, queues, ranges, sorting, `collect`, `try_from`, prefixes, suffixes and orders on tuples do not always call the same comparison as Rust does. They are valid for types whose `cmp`, `partial_cmp` and all six operators agree and whose order is total (as Rust requires), and for stateless key functions.
- Some models fail on inputs for which Rust returns, namely `binary_search` over items that are not strictly increasing, a backwards range over an empty map or set, and the ends of an exhausted inclusive range. Apart from cases where Rust and the model both panic, the tests do not reach these inputs, so a proof has to establish that such inputs do not arise.
- The models take every allocation to succeed, so a proof has to bound the sizes passed to `with_capacity` and `resize_with` by other means.
- Maps, sets and queues are unbounded in length, and `len` is correct provided the length is representable as a `usize`.
- The models of `Bytes` leave out buffer sharing, which means a length does not bound the memory in use.
