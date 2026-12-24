# lasting-without-lab

The tests in this crate exercise [glaze-lasting](../../glaze/lasting) and [glaze-lasting-levers](../../glaze/lasting-levers) in builds where the test feature `lab` is switched off. The files of [glaze-lasting-samples](../../glaze/lasting-samples) run as glaze-lasting-levers compiles them, and the build of that crate is tested only for hidden names. Inside those crates, every test turns `lab` on. The same tasks run here with `lab` off, and the messages, stores and signatures they produce are checked to be the same as with `lab` on. The design is laid out in [the page](../../../ideas/test-hidden/glaze-lasting-pool.md) and in the specifications ([lasting](../../../specs/glaze-lasting.md), [samples](../../../specs/glaze-lasting-samples.md), [levers](../../../specs/glaze-lasting-levers.md)).

## Running the tests

Run these commands inside `code`.

```
cargo test -p lasting-without-lab                                             # the default build, as for real keys
cargo test -p lasting-without-lab --features lab       # the features of their own tests
RUSTFLAGS='--cfg=lean -Cdebug-assertions=off -Coverflow-checks=on' cargo test -p lasting-without-lab --test lasting --test levers
python3 tools/test-mutants.py experiments/lasting-without-lab
```

The five parties run in parallel, and each of the first two builds finishes within a few minutes on several cores.

This crate needs a cargo invocation to itself: in any one invocation, cargo unifies the features of the crates it builds. The runs fail on a mismatch between the `lab` setting in the crate under test and the one the invocation names. Other features go undetected.

## Layout

There is one test file for glaze-lasting and one for glaze-lasting-levers, which compiles the files of glaze-lasting-samples. A test file builds against the unedited library and picks up the sample calling program and the drivers from the folder of the crate it tests. All builds are checked against one set of files in `vectors`, and writing them (`WRITE_VECTORS=1`) is reserved for the build with `lab`.

Below are the tasks run in the full form, at 5 of 5.

| Crate | Run in the full form, at 5 of 5 |
|-|-|
| lasting | for a plain and a tossed key: a set-up, and one pool with the tree and one without it |
| levers | a set-up, and a pool in each of the six classes, two of them with blocks that open on a word |

## What is checked

No part of this crate is checked in Lean. The tests make sure that stock verifiers accept the signatures the pools produce, and that messages, stores and signatures do not vary from build to build. The tasks run in the full form are the ones recorded in the vectors of these crates (in the case of levers, the vectors of the set-up in samples).

Small forms are read by builds with `lab` and by no other build. Elsewhere, a store that names a small form is refused on account of that form. An altered store does not pass its tag check. Re-tagged, it loads, and the one verifier it concerns flags its prover. Builds without `lab` give no way to name an inner module of the three crates or any of the test calls listed in [`src/lib.rs`](src/lib.rs).

For every change in `tests/mutants.tsv`, at least one test fails. Among these are changes to text that the tested builds compile out or that does nothing in them, and changes that switch features on. `tests/lean.tsv` changes text that the flag `lean` selects, and its first line gives the command.

## Limitations

The rest of the lines in the vectors of these crates exercise small forms, dealt stores or inner modules, and a build without `lab` gets to none of them. Outside the cases above, such a build encounters no refusal, cheater or altered message. Wiping and timing have no tests.

Signing keys are dealt on ML-DSA-87 under the matrix of [a fixed file](../../../specs/reference/glaze-centred-reduced.bin), installed without [Rate](../../../specs/glaze-centred.md#6-making-testing-and-installing-the-file). This way of dealing is not allowed for real keys. No run takes $`N \gt T`$, key generation, keys on groups or a folder on disk.

The proofs reason about a build that is none of these: the translators read edited copies of the sources, under the flags set by the command with `RUSTFLAGS`, which `check.sh` also runs.
