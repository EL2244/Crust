# joined-without-lab

The tests in this crate exercise [glaze-joined](../../glaze/joined) and [glaze-groups](../../glaze/groups) with no test features enabled, which is how a build for real keys is configured. The tests of glaze-joined and glaze-groups turn on `lab` and `insecure-engine` without exception. For the designs, see the pages on [the joined form](../../../ideas/test-hidden/glaze-joined.md) and [keys on groups](../../../ideas/test-hidden/glaze-group-keys.md). The specifications are [joined](../../../specs/glaze-joined.md) and [groups](../../../specs/glaze-groups.md).

## Running the tests

Run `cargo test -p joined-without-lab` from the `code` directory. On twelve cores it finishes in two minutes.

Test this crate with no other crate in the same invocation. Cargo unifies features across all the crates one invocation builds, and a crate built next to this one could turn features on. Unless `WRITE_VECTORS` is set, the tests fail when one of these features is enabled:

- `lab` in glaze-joined, glaze-groups, glaze or glaze-proof;
- `insecure-engine` in moulin-mpc;
- `testing` in glaze, moulin-mpc or moulin-core.

For regenerating or checking the stored digests in `vectors`, add `--features glaze-groups/lab,glaze-joined/insecure-engine,moulin-mpc/testing`. That run lasts three minutes on twelve cores. `WRITE_VECTORS=1` rewrites the digests, and `WRITE_VECTORS=0` compares against them.

## Layout

The library says which features are on. There are two tests in the crate:

- `vectors` generates lines of the glaze-joined and glaze-groups vector files using only public calls;
- `whole` deals keys and loads them, builds pools of eight blocks on the lattice engine, and signs.

## Coverage

Lean covers no part of this crate. The tests exercise the following.

- Vectors: every line of glaze-groups, with each of the two deals passing the check before any stores are made from it. In glaze-joined, the lines for rows, tosses, keys, entries, picks, trials of Rate, tasks, a bound pool's first round, the grid and strings of the tossed form, and a plain pool's sid and secrets; and, at both levels of the bound form, request 1, the gates on node 1 of a pool and the coin dealer's seed, all of them produced on the lattice engine.
- Signatures that stock verifiers accept. For 5 of 5: the plain form at both levels and on squares, the tossed form on squares with the tree, the bound form at both levels, and the late form at 228 bits. For 7 of 10: the late form on the grid and the plain form on ML-DSA-65. In these runs every party sends the same messages as a build with the features enabled, and that build wrote their digests. Two other runs write a file for their key and then test that file: the plain form at 5 of 5, and 7 of 10 under a key on groups that is checked on all sets.
- Refusals, each paired with a successful call: an altered proof at Answer in each run, zero bytes at Commit, an approval for another key, false gates at Score, a damaged, an unlisted and a faulty entry, a file below its bar, a deal on zero bytes in each crate, missing passes and passes from a different deal, an altered record or store, a record for another description, a store belonging to another party, a set without the party, an altered toss secret and an altered link in a pool.

## Limitations

- Runs checked against stored digests put the key under the matrix of the vectors' file and skip [Rate](../../../specs/glaze-joined.md#4-steering), the test of that file. No real key may be made this way. The other runs are not compared with stored bytes: their files come from [glaze-centred](../../glaze/centred), which works in floating point.
- In each run there are $`T`$ signers.
- Of the check on groups and its walk, the tests confirm only that both pass. No refusal outside the list above is reached.
- The rest of glaze-joined's lines rely on dealt coins, the insecure engine or internal modules.
- The crate reads `tests/common/keys.rs` of glaze-joined by path.
- Timing and wiping are not checked.
