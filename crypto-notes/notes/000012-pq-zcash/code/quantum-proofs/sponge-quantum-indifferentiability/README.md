# Code for the quantum indifferentiability of the sponge

These scripts go with [the page on quantum indifferentiability](../../../notes/quantum-proofs/sponge-quantum-indifferentiability.md). One recomputes its constants, two test the steps of its proofs on small cases, and one tests the theorems' two worlds directly. They need NumPy and SciPy. Each runs as `python3 NAME.py`, and its output is stored beside it as `NAME.out`.

| Script | What it does | Time |
| --- | --- | --- |
| `constants.py` | Recomputes the constants of Theorems 1, 4 and 25 and of the lemmas under them, and the figures for SHAKE128 and SHAKE256 | seconds |
| `records.py` | Lemmas 8 and 9, as exact norms on permutations of 4 to 12 points | two minutes |
| `isometry.py` | Lemmas 14, 17 to 19 and 22(2) and Proposition 20, for sponges and for chains | a quarter of an hour |
| `whole_runs.py` | Whole distinguishers against a sponge or chain and against its simulator | ten minutes, 8 GB |
| `worlds.py` | The library behind `isometry.py`: databases, the intermediate oracle $\mathsf{H}$, the simulator $\mathsf{S}$ and the maps $T$ and $T_w$ | |

`worlds.py` implements $\mathsf{H}$ on databases by Definition 13, and files them under their strings only afterward, so the tests cover that filing too. It stops if $\mathsf{H}$ leaves the collision-free databases. The chains are Merkle–Damgård on one-bit blocks, with the inputs 1, 01, 000 and 001.

At these sizes the theorems' own bounds are vacuous. So a line for Proposition 20 gives the norms of Steps 1 and 2 over $\theta\sqrt{t}$, beside the page's constants, and the norm of $\mathsf{S}T-T\mathsf{H}$, as it is and *scaled* by $\theta\sqrt{t+1}$. The scaled norm should stay bounded as the capacity grows, and the proposition allows $13.4+3/\sqrt{t+1}$. Each norm is taken over the span of all collision-free databases of size at most $t$ (`all`), or of those with at most one pair off the tree, which the query touches (`near`). The three *defects* are zero if $\mathsf{H}$ and $T$ preserve length and $\mathsf{S}$ is an involution.

A *control* removes one clause of the construction, and is meant to fail. With $U'$ in place of $U$ at internal strings, the norm no longer falls with the capacity. With no left-out value, $\mathsf{S}$ is not an involution. Without $L(J)$, the oracle $\mathsf{H}$ makes collisions.

`whole_runs.py` shares nothing with `worlds.py`. It purifies the permutation or function exactly, implements the simulators of Sections 5 and 8 at rate 1 or with one-bit blocks, and prints the least distance between purifications of the two final states, which is what Theorems 1 and 25 bound. The distinguishers follow a string, erase an inner value, invert, guess an inner part, or make a construction query that the simulator does not see. The distance should fall like $2^{-c/2}$. In the two controls the simulator skips a search, and the distance rises.
