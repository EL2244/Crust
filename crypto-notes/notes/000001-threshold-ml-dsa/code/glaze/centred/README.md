# glaze-centred

This crate produces the public file read by a centred row of Glaze. End-to-end runs and measurements of such rows come with it, all on dealt keys; complete runs without a dealer are kept in [glaze-keygen](../keygen). [glaze](../core) provides the rule, the test of a file, the list of rows and the integer key check (`centred`, `steer`, `list`, `check`). The design is set out in [the page](../../../ideas/test-hidden/glaze-centred.md), with its proof in [the proof](../../../proofs/glaze-centred.md) and its specification in [the specification](../../../specs/glaze-centred.md).

## Inputs and isolation

The maker reads nothing of the key but the public matrix. It is not normative, because signers test each file before they use it and bytes computed from public values are safe. That is why nothing the caller hands to the maker may carry a secret. This covers the workers, the test, both seeds, the list given to `remember` and the choice of further calls. `offered` returns a list computed from the matrix, so keep that list as a file is kept. Run the maker in isolation from the deal and from all signers.

## Running

```
cargo run --release -p glaze-centred --example demo   # 8 of 8: a key, its file, the test and a signature (two to five minutes)
cargo test -p glaze-centred                           # the demo's steps and stored outputs, on fixed seeds
cargo test -p glaze-centred --test made -- --ignored  # two starts under seeds, each run until a file passes (several minutes)
cargo run --release -p glaze-centred --example measure -- files FOLDER   # the files of 15 keys (about 40 minutes of one core)
cargo run --release -p glaze-centred --example measure -- grid FOLDER    # on these files; also spread, rate, whole and times
```

The reports of `measure`, for each mode but `times`, are in [runs](runs), and [its head](examples/measure/main.rs) says what each mode prints.

## Correspondence with the specification

The table maps the steps of Make (section 6) to the code.

| Step of Make (section 6) | Code |
|-|-|
| 1 to 4: the basis, sweeps, segments, Seysen's reduction | `Basis::make`, `Basis::begin` (under a seed), `reduce` |
| 5: the short vector | `short_vector` |
| (T1) to (T3), and (T4) by the caller's test | `Basis::make`, `Basis::serves`, `Basis::file` |
| After a miss: more sweeps, another start, other vectors | `Basis::more`, `Basis::begin`, `Basis::offered` and `Basis::remember` |
| Table 3: the bytes of the file | `head`, `encode`, `reduce::dual` |

## Tests and proofs

One test builds a file for a dealt key, installs it and signs, then checks that a file made for another matrix fails and that one more stage moves real rows. [Two tests](tests/stored.rs) fix outputs, namely the stored file of key 1 and the vector picked by the search on a sparse matrix. The unit tests in [src/lib.rs](src/lib.rs) show that a seed permutes the first rows; that a basis which fails (T1) carries on, both on steps that merely count stages and after one stage of real sweeps; and that a new basis handed the earlier offers arrives at a different vector.

No refinement proof of the maker has been written in Lean; none of the theorems relies on the maker. A bound in lean/Glaze/Centred applies to a variant of the game on centred rows but not to the code. That bound depends on a restriction in the model, whose sealed and faked provers are limited to 2^20 tries, after which they return a proof that shows no position (see [the bounds in Lean](../../../lean/BOUNDS.md#s5)). The paper proof demands that a file read only public values.

## Determinism and restarts

The maker works in floating point on public values, so two builds may produce different files, and no bound exists on when it reaches a basis that serves. `make` takes no coins: on a return of None, the caller restarts from `begin` under a seed and calls `more` until `serves` holds. If a file misses a bar or does not come, make another file: nobody deals again for want of a file, and nobody chooses the seed of the matrix to reuse a file (section 6). The crate does not enforce this. A basis remembers the vectors it has offered, but a new basis on the same rows at first offers much the same vectors, up to sign, unless the caller records the list from `offered` and feeds it to `remember`.

Neither (T1) nor (T3) is tested by `file`, so after `begin` or `more` the caller first asks whether they hold (`serves`, or the value that `more` returns). The maker's test of (T3) uses 400 fixed targets and does not look for wraps: on this point, Rate is the only judge of a file.

## Scope of the tests

Tests in Glaze's crates put a key under the matrix in the vectors' file, something no real key may do. Some of them take the file's test, Rate included, as passing without running it.
