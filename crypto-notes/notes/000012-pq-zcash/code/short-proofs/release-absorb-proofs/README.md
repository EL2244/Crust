# Release, then absorb: further tools for merging proofs

These scripts reproduce numbers of [the page](../../../notes/short-proofs/release-absorb-proofs.md). Run each with `python3`; the output is in the `.out` file of the same name.

- `part_c.py` computes the constants and the error of Theorem V, and solves for a layout of the four-challenge merge with that test. It needs NumPy, and uses `../../shared/lattice_size.py`.
- `parts_d_e.py` computes the bound on $\Phi$ and both tables of Part D, and for Part E the constants of Theorem Dg, the digest widths that it asks for, and the size at which HQ′ can merge its own outputs. It needs NumPy.
- `parts_g_h.py` evaluates the constants and bounds of Part G, and the radii and sizes of Part H. It estimates the success rate of a masking attempt by a seeded simulation, and needs NumPy.
