# model-test

The Lean proofs operate on a translation of the Rust code, and in that translation calls into Rust's standard library, zeroize, subtle and ct are replaced by models. The test cases in this crate call the functions that have models in the translation. Each case runs on identical seeded inputs in Rust and, once translated, in Lean. The two outcomes are compared, and the comparison also looks at whether a panic occurs.

## Running the tests

    cargo run --release -p model-test -- 200

This command, run from code/, prints the results from Rust alone. The comparison with Lean is [run.sh](../../../lean/ties/test/run.sh), run as `bash test/run.sh 200` from lean/ties. The argument is the count of random inputs passed to each case, beyond pairs of edge values. For maps, times and strings the cases use random inputs only. Build in the release profile, because the models follow the release build wherever subtle has debug assertions.

## Checks

The comparison fails if:

- Rust and Lean disagree on a result;
- a deliberately changed model ([controls.txt](../../../lean/ties/test/controls.txt)) is not flagged as different;
- a case returns a value on fewer than a tenth of its inputs;
- a translation calls a Rust/Std model not named in any case.

Some crates define local models of library calls alongside their translation. For each such local model, the comparison looks up the model of the same name in Rust/Std or in [Rust/ModelTest/Models.lean](../../../lean/ties/Rust/ModelTest/Models.lean), and fails if no case names that model. A case that mentions a model only as a field of a trait's record counts as naming it for this purpose, regardless of whether it runs the model. If the crate's local model and the same-named model differ textually, the comparison reruns the cases with the crate's model substituted for the other one. This does not apply to a crate model that merely names the model of another crate. The comparison skips any local model that [kept.py](../../../lean/ties/test/kept.py) lists with a reason.

## Limitations

- The proofs are affected by three conventions of the models:
  - The proofs take allocation to succeed, at each length that a word can represent. Some claims about hashes and samplers set no upper limit on a length, and they speak of Rust only at lengths that it can allocate.
  - Models that copy or compare items agree with Rust if `clone` returns an equal value, `==` is a total equivalence and `!=` is its negation.
  - Sorting and the order on pairs match Rust in cases where `cmp`, `partial_cmp` and the six comparison operators are consistent with one another and the order is total.
- No case reads the values of some models. These are the models of Debug, of `clone` on the inner types of `NonZero` and of `MaybeUninit::zeroed` (which no translation calls). They also include the local models of `Vec::capacity`, which in the claim may be any function not below the length, and of `black_box` in forms that also end a borrow (pingo's calls on values also pass through such a form). Hand-written models of a crate's own functions, including its calls into other crates, get no tests here.
- The models hold no capacity, so `spare_capacity_mut` lends a value with no length or items, which only the model of `zeroize` takes.
- Two local models agree with Rust only as the cases use them. `select_nth_unstable` sorts the slice completely. Rust guarantees the item at the given position and which items are on each side of it, but not the order of those items. `OnceLock::get_or_init` never fills an empty cell. On that account it agrees with Rust in cases where all calls on a cell pass functions returning one common value.
- The tests exercise Aeneas's own library only to the extent that the cases call it. At the commit we use, its model of `Vec::insert` differs from Rust on calls or inputs that no translated crate reaches, as [issue 1288](https://github.com/AeneasVerif/aeneas/issues/1288) reports, and [pull request 1302](https://github.com/AeneasVerif/aeneas/pull/1302) fixes it. The cases leave these out. [library-run.sh](../../../lean/ties/test/library-run.sh) tests 55 further groups of library calls, takes this model as its control, and fails if a translation calls it. Beyond these tests the proofs take the library on trust.
