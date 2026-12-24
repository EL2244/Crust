# The depth-tolerant merge

A prototype of [the depth-tolerant merge](../../../notes/recursion/depth-tolerant-merge.md) in C++, and scripts for its bounds. The prototype has the leaf, the node with its fixed-point program, objects with Verify, Merge, Seal and Cut, the encodings, and the final proof.

## Running the prototype

It needs AVX-512 with IFMA, VNNI, VBMI and VPCLMULQDQ, the BLAKE3 C sources in the folder that `BLAKE3` names, and the kernels of [the forgetting merge](../module-sis-forgetting-merge/). `sh run.sh` builds it, writes 4,096 leaves (580 MB) into `leaves/`, and rewrites the `.out` files but `mutants.out`. It stops if a test fails. It takes about 30 minutes, of which the leaves take 3 on eight cores.

| Program | Output | What it shows |
|-|-|-|
| `graphs.sh` | `graphs.out`, `graphs_times.out` | six graphs, from encoded leaves to the final proof: bytes, norms, retries and times |
| `leaf_test` | `leaf_test.out` | the leaf's widths and acceptance rates, faults, false witnesses, the simulator, and replayed randomness |
| `node_test` | `node_test.out` | the parsers, cuts, repeats, altered bytes, and cheating provers, followed two folds up and into the final proof |
| `program_test` | `program_test.out` | the program's counts, and tests of (P1) to (P4), (S1) and (S2) |
| `seal_test` | `seal_test.out` | steps 0 to 7 of Section G on random tables, with a fault for each check |
| `seal_params.py` | `seal_params.out` | the final proof's parameters and the round errors of Theorem 4 |
| `python3 mutants.py 8` | `mutants.out` | which test fails when a check, a claim or a hash input is removed; about 45 minutes on eight cores |

The graphs add one leaf at a time (`chain`) or seven (`blocks`), merge as a balanced tree (`tree`), or merge random pairs from a pool (`random`). In `overlap` one merge in eight leaves an input in the pool, and `cuts` also cuts a leaf after one merge in eight. These two run on 2,560 leaves, to stay under the cap of 1,024 nodes. A node that occurs both with and without a cut below it is written twice, so `cuts` has more nodes than folds.

`graphs` keeps the records between merges, and times each merge from the encoded bodies to the encoded object. It writes some objects into `objects/`, where `objects` runs Verify, a stranger's Merge and Seal from the bytes alone. `phases` splits a validator's time. More than half of it goes to a node's own values, the weights of some 3,500 wiring equations and of the other claims at $r$. A stranger's merge is this work for both inputs and a fold.

In the tests 0 means accepted, and other values name the checks that failed. Many tests change one message and give the record the new digests with the old challenges, so that a single check fails. For (P1) and (S1), `program_test` alters cells, evaluates the sum of the claims at many values of $\tau$, and reads off the exponents at which the change shows. The bit test, at exponent 6, is not part of that sum. For (P4) it takes degrees by repeated differences, on random pages.

Of the 262 mutants, five pass the tests: four need a degenerate answer of an oracle, and one drops a test of Merge that another implies.

## Files

[`layout.md`](layout.md) records the positions of messages, tables and bit rows.

- `base.h`, `vector_k.h`, `transforms.h`, `matrices.h`: oracles, arithmetic, matrices, tables and digests.
- `leaf.h`, `leaf_check.h`, `leaf_prover.h`, `leaf_code.h`, `gauss.h`: the leaf's relation and equations, its decider, prover, simulator and encoding.
- `program.h`, `slots.h`, `weights.h`, `hash_lanes.h`: the claims. They are written once and read by three interpreters: `closure.h` writes gates and wiring and finds the fixed point, `poly.h` gives the polynomial $f$ and the terms of the final proof, and `own.h` evaluates the own weights.
- `node.h`, `node_check.h`, `decide.h`, `fill.h`, `fold.h`, `node_code.h`: the node's record, decider, prover and encoding.
- `seal.h`, `seal_field.h`, `sealed.h`: the final proof and the sealed claims.
- `object.h`, `coder.h`: objects and their bytes.
- `faults.h`, `test_util.h`: helpers for the tests.

## Choices that the page leaves open

- All oracles are BLAKE3 in keyed mode, with fixed keys and a domain byte, while $h$ uses the unkeyed hash mode. The identifiers hash the parameters, the matrices' seed, the samplers' tables, the gates, sites and wiring, and the own values at one fixed point.
- A vertex that occurs again is written as a 2-byte number, with one mask byte for its parent. Merge drops a top that the other object has absorbed, and writes a vertex that both objects hold once.
- Under a trace, the equations of (L3) are tested at $\xi$ alone, with free cells for an element $y=-y^{*}$.
- A parent reads the $\mathsf{x}_{e+4i}$ with the weight $\sum_{e<24}\sigma^e\,\mathrm{ker}_{m,1}(\omega^er,r^m)$ in the copied bases, which takes 24 quotients.
- Encoded leaves omit $t_0$, the $u_{0,e}$, $\mathsf{h}_{00}$ and $G'$. The parser solves (L3) and (L4) for them, so that a fault shows in the digests. Encoded nodes give the copies of $\psi$, $c$ and the $\mathsf{x}_I$ as seeds.
- The deciders and Verify's parser multiply ring elements with a transform modulo a 50-bit prime; within their bounds this is exact. The deciders accept a leaf only within a quarter of the slot's shared bounds, and a node only if $Z_0$ and its pages have a total squared norm of at most $3\cdot 10^8$.
- The leaf's decider also refuses $\kappa^{324}=1$, and Verify refuses a node whose point $a$ lies in $\mathbb{H}$.
- $\psi$ is sampled from a table of 128-bit thresholds, truncated at size 63.

The provers use floating-point transforms, and the leaf's sampler and rejection step use double precision. The code is not constant-time, and the tests' seeds are fixed.

## Bounds

`bounds.py` evaluates the formulas of Section E of [the depth-tolerant merge](../../../notes/recursion/depth-tolerant-merge.md). Run it with `python3 bounds.py`; it takes ten seconds, and `bounds.out` is its output.

It prints:

- the BKZ block sizes of the three commitment matrices and, by a cruder measure, of $B_2$ and $B_3$, with module structure ignored;
- the bits that the bound of Theorem 3 gives, with the best K, for both models of the hash (`chained` and `capped`) and four lattice work factors, of which 2^157.7 stands for five problems at 2^160 each;
- the extractor's time, and the bits for a witness of hardness 2^128 and for several objects;
- the bits when decoding is slower than the estimate, when the honest provers' work is counted in T and Q (with times from `graphs_times.out`), and at Grover's work factor for the hash.

The text quotes the lines at error 0.5. The lines at error 1.0 are for comparison with [the forgetting merge](../../../notes/recursion/module-sis-forgetting-merge.md), which reads its bound there.

`margins.py` computes the probabilities of Lemma 8, the margins after it and the distance of the table for $\psi$, and `hiding.py` estimates the Module-LWE instance behind the hiding assumption, with the factors for many leaves. Each runs in a second and has its `.out` file.
