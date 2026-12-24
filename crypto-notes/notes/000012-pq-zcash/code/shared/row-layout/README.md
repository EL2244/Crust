# Laying out operations as constraints

These tools turn a text of field operations, BLAKE3 calls, 64-bit integer additions and checks into constraints (*rows*) over $\mathrm{GF}(2^{64})$, in blocks of one BLAKE3 call each. These are the constraints of a *recursive step*, a proof of fixed size that can also verify other proofs, and the file format is the one at the top of [`sample_circuit.py`](../flat-proof/sample_circuit.py). The tools count and evaluate constraints without making a proof. We use them to measure the verifier of our AES proof signature, as in [Section S4 of its supplement](../../../notes/signing/aes-proof-signature-faults.md#s4-the-verifier-inside-a-recursive-step).

    sh build.sh OUT
    TOOLS=OUT sh lay.sh TEXT DIR [MCAP]

The build needs g++ and carry-less multiplication. `TEXT` has one operation on a line, which names its inputs by their line numbers. Generators such as [this one](../../signing/aes-proof-signature-faults/circuit/generator.py) write it, and [`run.sh`](../../signing/aes-proof-signature-faults/circuit/run.sh) beside it shows the whole sequence. `lay.sh` drops the lines that only the prover runs (`split.py`), lays out the rest in `DIR` (`layout.cpp`), and prints the circuit's size. Its first line describes `MCAP` and the other options.

- `layout_check.cpp` checks that the result contains every constraint that an operation needs.
- `witness.cpp` computes a witness and counts the checks that it fails.
- `census.cpp` changes each variable and each byte of a signature, message and key in turn, tries false witnesses, and lists the checks that catch each change.
- `ops.h` defines the operations and evaluates them.
