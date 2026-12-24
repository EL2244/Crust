# The AES proof signature on plain BLAKE3

This is the code for [the page on plain BLAKE3](../../../notes/signing/aes-proof-signature-blake3.md). Suite P makes whole calls of unkeyed BLAKE3; suite C uses single keyed compressions. `LS-AES`, or `LS`, is the signature's name in tags and identifiers.

The reference signer, which also writes the test vectors, is in [`shared/aes-signer`](../../shared/aes-signer), with a list of the tools that it needs. Set `BLAKE3` to the folder of the BLAKE3 C sources. Each `.out` file is the stored output of the script beside it.

## second-implementation

A signer and verifier in Python, on NumPy and the `blake3` package. We wrote `suite_c.py` from the text of the byte format; `suite_p.py` replaces its hash calls. It covers the signature, without the outer bytes that commit to a hidden key.

Run `python3 suite_p.py DIR`, where `DIR` holds the vectors from `shared/aes-signer/build.sh p`, and do the same for suite C. Each script compares its signatures, six for P and ten for C, with the reference's byte for byte.

## circuit-p

Suite P's verifier, expressed as constraints for one step of the recursive prover. `generator.py` writes the circuit, and `expander.cpp` expands a signature into the form that the circuit reads. `bash run.sh` lays out the constraints, counts them, and evaluates them on honest signatures and on the test vectors.

It also runs the following.

- `link.py` builds the link, the circuit that ties a hidden key to its commitment.
- `appendix_vectors.py` checks the hash calls of the rounds that a step's signatures share against the `blake3` package.
- [`census.cpp`](../../shared/row-layout/census.cpp), from `shared/row-layout`, changes every variable and every byte of a signature once. Its `PASS` lines are changes that the circuit accepts by design: the padding after the last node, which it does not read, and other good nonces in the shared rounds.
- `forger.py` builds a cheating signer, and `false_rows.py` checks that the circuit refuses each false signature. As a control, it then removes checks and confirms that the signatures aimed at them pass. The names of the checks that fail go to standard error.

## device

The signer of suite P for a Cortex-M4, run in an emulator alone, in the minimal frame of `shared/aes-signer/device` or in [the wallet shell](../../shared/device-shell/). Cycle counts depend on the compiler.

- `python3 run.py` compares its bytes with the reference's, and prints cycles and sizes. The fast set has no first search, so a try of it shows 0 cycles.
- `bash faults.sh` injects a sample of faults, and `bash faults.sh all` sweeps all instructions. A run is marked `KEY` if linear algebra on the opened columns recovers at least two of the witness's 64-bit words. The counts depend on the frame, the inputs and the sample.
- `python3 whole.py` gives cycles, flash and RAM of the whole wallet firmware, and `bash wallet_faults.sh` injects faults into it. There `KEY` marks a run whose recovered bytes fix the AES key.
- `bash checked_skips.sh` tries lasting skips on [the build that checks the verifier's equations](../aes-signature-residue-tail/device/column_check.c), in the frame and in the wallet.

This signer is not safe against faults. Its refusals, two equal faults, or one instruction skipped at every execution can give its key (Part 6 of the page).

## quantum

`oracle_terms.py` evaluates the quantum bounds, Theorems 5W and 6W, which cover the whole calls of suite P, and the estimated key term (Part 3 of the page). It takes the cost of the inverter from [`inverter_cost.py`](../aes-proof-signature-hiding/quantum/inverter_cost.py), and gives the whole bound on forgery for two adversaries, one of depth $2^{64}$ and one whose queries are sequential. It also prints the inverter's memory, the two bounds under the rule for the hash signer's constant (Part 4), and the oracle terms for hidden keys (Part 5).
