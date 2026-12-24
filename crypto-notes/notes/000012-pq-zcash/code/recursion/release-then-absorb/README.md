# Release, then absorb: sizes, constants and times

These programs compute figures for Appendices B and C of [Release, then absorb](../../../notes/recursion/release-then-absorb.md). Run a script as `python3 NAME.py`; its output is in `NAME.out`.

| Program | What it computes |
| --- | --- |
| [`pad_bound.py`](pad_bound.py) | The constants in the proof of the lemma that a pad is found, in the section on the padded node |
| [`symbol_bits.py`](symbol_bits.py) | The work factors of the multicollision level, the guessing probabilities after Lemma 7, and the bits under Theorems 8 and 16 |
| [`list_symbols.py`](list_symbols.py) | The bits under Theorem 9, and what the time of list decoding does to them |
| [`merge_sizes.py`](merge_sizes.py) | The norms and sizes under Theorem 16 and Lemma 19 |
| [`sum_field.py`](sum_field.py) | The size of a field element under Theorem 24, and the costs of its quantum form |
| [`term_sizes.py`](term_sizes.py) | Single terms of the bounds at named sizes: the solvers of the plain and hiding nodes, Theorems 8, 22, K3 and 27, and the counts for the locator |
| [`locator_size.py`](locator_size.py) | The size of the ciphertext under Theorem 27 |
| [`supply_bits.py`](supply_bits.py) | The bits under Theorems 27 and 28 and the proposition on independent reruns, and the size of the counters' ciphertext |
| [`wiring_costs.py`](wiring_costs.py) | The counts of products under Lemma 36, and the lifetime of the rank counter |
| [`joint_tails.py`](joint_tails.py) | The table of losses after Lemma 31 |
| [`few_challenges.py`](few_challenges.py) | The layouts, round errors, bytes, hash calls and bits under Theorem 33. It takes the shapes of the cross-prover batcher's row proof from [`row_proof.py`](row_proof.py) |
| [`few_challenges_times.py`](few_challenges_times.py) | Estimated times under Theorem 33, from counts of operations and `kernels_times.out`. [`kernels.sh`](kernels.sh) writes that file: `sh kernels.sh DIR` times the kernels of [`wallet_kernels.c`](wallet_kernels.c) and the batcher, and needs AVX-512, GFNI and VPCLMULQDQ |
| [`rerun_bits.py`](rerun_bits.py) | The bytes and bits under Theorems 41, 43 and 44 and Proposition 42 |
| [`kernel_vectors.py`](kernel_vectors.py) | The constants of parts (b) and (d) of Lemma 45 |
| [`dual_route.py`](dual_route.py) | The constants of parts (c) and (e) of Lemma 45, the fit of both routes to the published instances, and their bounds for strict time |
| [`key_switches.py`](key_switches.py) | The roundings of the two modulus switches under Lemma 45, at full size, and their errors. It needs NumPy and mpmath |
| [`hash_recursion_times.sh`](hash_recursion_times.sh) | Times for both forms of hash recursion, from [the BLAKE3 prover](../../shared/blake3-proof) |

[`advice.cpp`](advice.cpp) runs Theorem 35 and the relay check on a random table of 1.47 million entries modulo a 36-bit prime, with challenges in the extension of degree 4 and batches of 1,024 proofs. It has the wallet's advice, the relay, the absorber and the verifier, for no advice, 576 bytes and 4.6 kB. Advice and batch proofs travel as bytes, and the verifier derives every challenge from the records. The tests plant false claims, features, advice and messages, two absorbers that lie at the end of step 2, two false proofs whose defects cancel, and claims and features of $q$ or more. It departs from the page in three ways. Each claim is a value $v_i$ in the record, so no terms are left to join after step 1. A hash of the features stands for the digests that bind them. And the one value that a fold would open is compared with the features directly. The absorber's times leave out deriving the challenges and laying out the features, which every form needs. It needs AVX-512 IFMA and OpenSSL, and its output is `advice.out`. With a number of runs as its argument it also prints median times, which are in `advice_times.out`.

    g++ -std=c++17 -O3 -march=native advice.cpp -lcrypto -o advice && ./advice

The sizes and hash calls of hash recursion are counted in [the BLAKE3 proof's folder](../../short-proofs/blake3-leaf-proof), by `counts.sh` and `shapes.py`.
