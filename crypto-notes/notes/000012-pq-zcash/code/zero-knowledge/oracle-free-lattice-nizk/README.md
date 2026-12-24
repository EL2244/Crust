# Prototype of the lattice NIZK with no random oracle

This code runs a close variant of the scheme in [A concrete lattice NIZK with no random oracle](../../../notes/zero-knowledge/oracle-free-lattice-nizk.md). It proves and verifies a synthetic relation, and it exercises the soundness reduction and the simulator.

`sh build.sh` builds the programs, which need AVX-512 and the AES instructions. The default relation has 155,648 cells. For the larger sizes, pass `-DNBIT=40 -DNK=21`, `-DNBIT=60 -DNK=24` or `-DNBIT=383 -DNK=19`. The arithmetic is in `arith.h`, the reference string and the statement in `ring.h`, and the hash, prover and verifier in `proof.h`. The code calls product rows `star` and linear rows `link`.

## Programs

`G` is the number of responses, 256 at full size.

- `honest G [runs]` proves the relation and verifies the proof from its bytes. It prints sizes, norms and times on one core. `sh honest.sh` makes three proofs at each of the four sizes, in about ten minutes, and writes `honest.out`.
- `estimates strings attempts g2 g3` counts the random strings that pass the setup check (S1), with Γ₂ = 2^g2 and Γ₃ = 2^g3, and the attempts whose summaries are short enough. `sh estimates.sh` runs the four sizes and writes `estimates.out`.
- `negative G` tries altered proofs, altered statements, false witnesses, other encodings of a valid proof, and for each check of the verifier a proof that fails only that one. `negative.out` is the run with G = 8. An entry such as `0/32/8` gives the verdict, 0 for rejected, and the bit masks `why` and `tw` of the checks that failed, as listed in `proof.h`.
- `planted 0 G draws` runs a simplified extractor on valid and invalid ciphertexts, and counts how often the probe's phase lands in a nonzero window. The windows are widened to a = 1/32 for this. The extractor reads only the wires, and prints the denominator that it found, or a negative code for the test that failed.
- `planted 1 G case` follows a forgery through the planted hash keys to an SIS solution. Cases 5 to 10 are false statements. The run is helped in three ways. The cheater may set the offset k0 after seeing the hash. The probe is shifted until its phase lands in a nonzero window, which otherwise happens with probability of the order of 2^-14. And in both modes the probe is 37 times narrower than the theorem's, on every class but that of the responses. `sh planted.sh` runs both modes and writes `extractor.out` and `planted.out`.
- `simulate mode G seed` tests the salt's preimage sampler (mode 0), prints moments of an honest proof (1), prints the same moments for a proof simulated with the salt's trapdoor (2), or recovers the prover's secret from two of our proofs that reuse randomness (3). `sh simulate.sh` runs all four and writes `simulate.out`.
- `python3 conditions.py` checks the conditions of Theorems 1 and 2 at the four sizes, and at the size of a payment's hash calls with its signature checks. It prints the statistical terms, the norms of the slot matrix, the size of the reference string, and an estimate of the proof at that fifth size. Its output is `conditions.out`.
- `python3 blake3_cells.py` expresses BLAKE3 compressions as wires, triples and linear equations, tests them against the hash, and counts the cells of a payment. Its output is `blake3_cells.out`.
- `python3 block_sizes.py` prints the core-SVP block size of each lattice instance, using [the shared estimator](../../shared/lattice_size.py). Its output is `block_sizes.out`.

## Departures from the scheme

Neither theorem covers this code as it stands. The samplers are rounded floating point, the setup checks are omitted, proofs are not padded, and one restart tests the norm of the secret noise. The reference string and the prover's randomness both come from a fast test generator with fixed seeds. The code is not constant-time.
