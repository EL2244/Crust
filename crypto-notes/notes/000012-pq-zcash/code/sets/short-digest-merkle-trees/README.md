# Programs for short, sorted Merkle trees

These programs compute the figures in [Shorter Merkle paths by tolerating collisions and sorting](../../../notes/sets/short-digest-merkle-trees.md). Run a script with `python3 NAME.py` in this folder. Its output is stored in `NAME.out`. `shapes.py`, `params.py` and `barrier.py` need numpy.

The parameters are chosen in two steps.

- `shapes.py` chooses the code and the shape of the tree for each witness size and prover budget. It searches a grid with approximate digest widths, so its proof totals are estimates and may not be the best possible. It takes the round parameters of the underlying argument from `code_params.py`.
- `params.py` reads `shapes.out` and chooses each level's digest bits, calls and zero bits, which it prints as `bits/calls/zeros` from the cap down. It evaluates the terms of Theorem 1 in floating point, computes mean path bytes by Lemma 1, and simulates their percentiles. It also evaluates the bounds of Theorems 2, 3 and 4 and the quantum costs of Section I.

In both outputs, the budgets `S`, `M` and `L` are $2^{32}$, $2^{38}$ and $2^{44}$ calls. In `params.out`, a tree is `s` (sorted), `p` (positional) or `c` (positional, with no collision tolerated), followed by `1` for slow nodes or `0` for fast ones.

`build_tree.c` builds a tree at full size, opens it in the wire format, checks the openings and times each step. It needs AVX-512 and 3 GB of memory. `sh build_tree.sh` compiles it and runs it on the three parameter sets with budget `S`, in about two minutes, and prints `build_tree.out`. After that, `check_build.py` compares its caps on small trees with those from library hashes (the packages blake3 and pycryptodome), and runs three cheating provers, with and without the check that refuses each. The salt is a constant.

The other three scripts are experiments.

- `round_trip.py` builds a small sorted tree with SHAKE256, blocks included, encodes openings bit by bit, decodes them and recomputes the cap. It also shows that a header which drops the computed digests is refused.
- `mass_game.py` runs birthday attacks on one level of a toy tree, and compares the growth of the set with the bound of Lemma 2.
- `barrier.py` tests Theorem 3 on small graphs, and counts exactly the sets of leaves that a balanced tree opens with a given number of digests. It also sets the bounds of Theorems 3(iii) and 5 side by side.
