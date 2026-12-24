# Code for the batch Keccak prover

This code goes with [A batch prover for Keccak that commits only to the inputs](../../../notes/short-proofs/batch-keccak-prover.md). It has fast programs for the layers and for the commitment with its opening, a slow run of the protocol from the top to the switch, and checks of the constants and error bounds. The code calls the verifier's challenges *coins*.

`sh build.sh` compiles the C programs, drawing on the code in `../../shared/keccak-batch` and `../../shared/binary-kernels`. They run only on x86-64 processors that support AVX-512, GFNI and VPCLMULQDQ. `sh run.sh` builds them and then produces the `.out` files of the tests and checks. `sh times.sh` prints `times.out`, while `sh times.sh 12` prints `times-parallel.out`.

## The layer prover

`prover/layers n rounds split full reps [k]` proves and verifies the layers for $512\cdot 2^n$ calls. Without `k` it prints the best and the mean time over `reps` runs, so `prover/layers 9 12 3 0 10` times $2^{18}$ calls of 12 rounds. With `k` above 0 it tests corrupted proofs, corrupted statements and faulty provers instead. Set `full` to 0 to prove the first four output lanes, as the page does, or to 1 for all 25. The tuning option `split`, at most 3, is the number of sumcheck rounds that reuse sums from the prover's first pass.

This program is meant for speed measurements, and its proofs are not sound on their own. Its transcript is a duplex over 12-round Keccak that does not bind the statement, whereas Section E of the page specifies a separate hash that does. Its verifier accesses the inputs directly, not a commitment to them, and disregards any trailing proof elements. The top claim gives bit $\beta$ of an output lane the weight $t^{\beta}$ for a random challenge $t$, and in the page's protocol that role falls to the generator $X$ of the 64-bit field. Challenges come from the field $`\mathbb{F}_2[x]/(x^{128}+x^7+x^2+x+1)`$. No part of the program is constant-time.

`prover/replay` saves a proof to files, or, with hashed or forced challenges, checks one stored in files. `prover/plain rounds` measures the time of bare Keccak calls, in groups of eight.

## The rest of the protocol

`opening/opening rows reps` measures the time taken by the commitment and the opening of Section C, using the BLAKE3 tree and transcript from Section E, on a random table having that many live rows and a random claim. A `reps` of 0 switches it to its tests: tampered proofs, false claims, columns off the code, and the strongest cheat on the last round, with 364 positions reduced to four.

`reference/protocol.py seed n` runs the top, links, layers, join and both switches interactively, on two Keccak rounds, with honest and cheating provers. It sums the final claim directly in place of the opening. It needs numpy.

## Checks

- `counts.py` verifies the field's polynomial and the constants of Lemma 2. It computes the round errors, the size and the memory of the opening, the query bounds and the number of messages, hash calls and multiplications. It also runs a small-scale simulation of Proposition 3.
- `checks/verifier.py n rounds full seed [layer]` evaluates the layer verifier's formulas in plain Python. It compares the results with the C verifier, on honest proofs and on cheating provers whose errors have planted roots.
- `checks/embeddings` counts the embeddings of four bits in GF(256) whose basis elements sum to 1.
- `checks/switch_toy.py` runs the switch over small fields and counts roots.
- `checks/two_coin_switch.py` shows why the switch has eight challenges. With only two in $\mathrm{GF}(2^{128})$, a false claim passes on a 31-dimensional space of values of one challenge.
