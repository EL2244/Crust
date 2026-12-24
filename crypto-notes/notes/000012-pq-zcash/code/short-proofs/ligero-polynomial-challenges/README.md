# Ligero with polynomial challenges and rational openings

These programs compute the sizes and errors of [the argument](../../../notes/short-proofs/ligero-polynomial-challenges.md), and run it at toy size. Run a script from its folder with `python3 NAME.py`. Its output is stored in `NAME.out`. The cost model, the search for parameters and the model of multi-round folding are in [`shared/polynomial-test`](../../shared/polynomial-test). The prover and verifier at full size are in [`deep-pin/prover`](../deep-pin/prover).

- `sizes.py` computes the bytes, round errors and hash counts of each parameter set. A line of output starts with log2 of the prover's budget (twice: for the tree, and for grinding) and the bits of soundness per round. In it, `w` is log2 of the witness size, `tot` and `worst` are the expected and largest proof sizes in bytes, `eps` is log2 of the bound of Theorem 1, `gq` is the last round's grinding bits, and `gap` is the slack of Remark 2.
- `large_rows.py` checks the first- and last-round errors of the two largest parameter sets of [profile P2](../../../conventions.md#security-bounds), for 2^27 and 2^28 witness bits, with exact binomials.
- `baselines.py` sizes two one-round baselines in the same cost model: this protocol with scalar challenges, and an optimistic size model of Ligero at the Johnson bound.
- `fold.py` evaluates a size model of multi-round folding at the Johnson bound.
- `estimates.py` reads `sizes.out` and `fold.out`, and gives the crossovers, the sizes of wraps, the verifiers' hash counts and the points where the security bounds reach 1. It also counts the matrix entries of BLAKE3 calls written out as binary R1CS.
- `toy.py` runs the protocol and its proof format on honest, false and altered proofs, and against a prover whose z′ is too long, which succeeds if the verifier does not check lengths. Its fields have 2^8 and 2^24 elements, far too few for security.
- `checks/exact.py` computes the exact probability of a bad challenge over F_7, as a ratio to the bound of Theorem 1. For eleven small parameter sets and two seeds, it hill-climbs toward words that make the probability large. It needs NumPy.
