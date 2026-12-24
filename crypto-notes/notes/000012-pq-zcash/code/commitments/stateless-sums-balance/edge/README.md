# The lattice edge

A prototype of Construction 1 of [the page on stateless sums](../../../../notes/commitments/stateless-sums-balance.md), at the eight parameter sets of its Section C.5. It needs numpy, scipy and a C compiler, and `sh run.sh` writes the outputs. That takes about an hour on one core, and 5 GB of memory.

- `params.py` holds the sets. It derives the widths, counts bytes, predicts the noise and the failure rate, and evaluates the loss and the statistical terms of Theorem 1.
- `blocks.py` prints the BKZ block sizes, and compares the loss times the reduction's time with the core-SVP cost.
- `samples.py` prints the cost of biased hash values, the number of halves at which failures add up to 1, the size of the setup, and the algorithms that use many samples of the session instance.
- `codes.py` searches for the two digit codes and computes their distances.
- `edge.py` and `kernels.c` implement the keys, the gadget sampler with rejection, Edge, Rec and the byte encoding.
- `runs.py` runs 200 honest edges for each set, and estimates the mass under the two norm bounds. After `run.sh` has compiled `kernels.so`, `python3 runs.py time` prints timings, which `runs_times.out` holds for one machine. Names of sets as arguments select those sets.
- `rejection.py` compares the bound of Lemma C3(3) on the sampler's rejection constant with its value for sampled keys.
- `rules.py` leaves out, in turn, four inputs of the parameter digest and the session hash, and attacks our edge with and without each. It also tests the refusals.

A set is named by its size and ring degree, and `long` marks a payload of digits in place of a 64-bit word. Ranks, moduli, key widths, rounding steps, $L$, $B_G$, $B_x$ and $\gamma$ are inputs.

Keys and setup matrices come from fixed seeds. The samplers and the acceptance test use double precision, so they are not bit-exact across machines. Gaussians wider than 1,000 are rounded normals, and uniform residues are 64-bit words reduced modulo $q$. The decoder for digits tries only the codewords in a window around the received word, and the failure rate counts the chance of leaving it. The window holds $21^3$ codewords for `smaller-2048-long` and far fewer for the other sets, so Rec is slowest there. The code is not constant-time.
