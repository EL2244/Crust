# Walk signatures

Scripts and a test circuit for [walk signatures](../../../notes/signing/walk-signatures.md). The signer itself is the crate [`shared/blake3-proof/walk`](../../shared/blake3-proof/walk/). Each script's output is in the file of the same name ending in `.out`. A "row" is one hash call of the verifier.

**The cover bound.** `cover_bound.py` evaluates it in exact rationals, counts nodes and compressions, and finds the shortest walks that reach 128 bits. It also compares the bound with the exact probability in 432 small cases. `estimates.py` computes the figures of Section I for large budgets, the hypertree sketch, many keys, device cycles and wider labels, and the work of the reductions in Sections A and F.

**Other schemes.** `row_search.py` searches for the fewest rows with FORS, chained FORS, cuts of a tree, the top layer of a hypercube and the walk. `baselines.py`, which needs numpy and scipy, does so for FORS, PORS with forced pruning, the hypercube and tree cuts. They report the best parameters found, which need not be optimal. The target of 116 bits in `row_search.out` is 128 less 12 bits of grinding.

**Why the digest is randomized.** The last line of `row_search.out` is a toy game, and gives the cover bound beside three mean covered fractions. With fixed messages (`non`) and adaptively chosen ones (`adapt`), the fraction stays below the bound. The third run (`pub`) is a control with a constant, public randomizer. The adversary can then steer the paths, so that run is expected to exceed the bound, and does.

**Simulations.** Two programs count covered paths exactly on sampled keys, so their means carry sampling error. `layer_sim.cpp` opens one or several nodes per layer, and `many_keys_sim.cpp` finds the weakest of many keys. `sh simulate.sh` builds and runs both.

**The circuit.** `spend` holds the firmware rules and the authorization circuit for two spends and two outputs. `sh spend.sh` proves it in two sizes of wallet proof. It prints times to stderr, and `spend_times.out` holds those of one core of an Intel Xeon Platinum 8488C. The circuit has no membership, nullifier, balance or fee part. There is no display logic, and the code is not constant-time.

In `spend.out`, the lengths of proofs vary by a few hundred bytes between runs. The lists after "allowed" and "refused" say whether the firmware accepted each test call, so the first should be all true and the second all false. Key generation costs the device 7,734,360 compressions. `spend.out` counts 85 more, for the host's own pass over the selector nodes, and `cover_bound.out` two fewer, leaving out the subkeys.

Three things matter to anyone reusing the code.

- The crate's `Device` accepts any key index and any parameter set in range, and not every wrapper in the crate restricts them. `Fw` in `spend/src/main.rs` enforces the firmware's bounds.
- The signature needs the tweak tags 8 and 9 to itself. The proof system's demonstration circuits use tag 8 for their own hashes. A circuit that combines them with this signature must move those hashes to another tag.
- The tweaks of the list commitment in `spend/src/main.rs` are injective only for fewer than 1,024 outputs and at most 1,024 blocks, and the code checks no range.
