# A Security Proof for FAEST v3

[The paper](paper.pdf) proves that FAEST v3.0 is existentially and strongly unforgeable in the classical and quantum random oracle models, relying on explicitly stated assumptions about AES and Rijndael. The theorems are for one key pair and classical signing queries, and strong unforgeability needs a verifier that rejects strings of the wrong length.

Version 3 shortens its signatures with small garbled gates. For each gate the signer hashes both labels. The verifier can compute only one of them; the other, the hidden label, is the signing key plus public values. From a forger's hash queries a classical reduction can extract the key. Forgery therefore reduces tightly to inverting the public key, under assumptions on the ciphers, among them security under many keys. The quantum proof exploits the same relation differently: it relies on more assumptions and its bounds are weaker. Both proofs also assume for FAEST-EM, the Even–Mansour variant, as the specification does, that it is hard to name a leaf commitment with two seeds, an assumption that is not efficiently falsifiable.

## Results and their basis

| Result | Basis |
| --- | --- |
| Existential and strong unforgeability, classical and quantum, for all twelve parameter sets | Proofs on paper, and Lean counterparts in [`../lean`](../lean/README.md), whose constants differ |
| The AES and Rijndael constraints accept the valid keys and no others | Proofs on paper and in Lean (`ConstraintsExact`), there for the AES of [note 000014](../../000014-standards/README.md) and a model of Rijndael |
| Bounds on the advantages in the [assumptions on AES](../SOUNDNESS.md#assumptions) for an ideal cipher, and a limit on what one class of classical black-box proofs can obtain from single-key security of AES | Proofs on paper and, apart from the bound for the quantum second-preimage assumption (A4′), in Lean, where the limit is stated in oracle queries, without running times |
| Classical levels at $2^{64}$ signatures, from security under many keys: for the 128-bit sets the bound stays below 1 up to about $2^{122}$ queries to each hash function and to the cipher | Scripts, with ideal-cipher or heuristic values for the assumptions. Under such values Lean proves the figure for a bound of 0.99 (`Concrete`) |
| Quantum levels in the same setting, which lie below their target: for FAEST-128s the bound stays below $1/2$ up to $2^{53}$ queries for randomised signing of distinct messages and $2^{32}$ for deterministic signing, against $2^{64}$ for key search | The same scripts. Under such values Lean proves levels for its own bounds, $2^{29}$ to $2^{50}$ at the 128-bit level (`QConcrete`) |
| Four steps of the specification's proofs that, on our reading, do not hold as written, with repairs. None is an attack or refutes a theorem | Arguments on paper, and an experiment that shows the gap in the step on hidden labels (`python/first/gate_label_test.py`) |
| The first three [rules for a signer](../README.md#recommendations-for-signers), each closing a misuse that leaks the key or much of it | [`python/misuse`](python/misuse/README.md) runs the three misuses, the first two also on the FAEST team's reference code, and tests the first rule; the other rules are argued on paper |
| The scheme of the paper is FAEST v3.0 | Tests: the constant tables, and the signatures on test vectors for all twelve sets, equal those of the reference code, version 3.0.3 (`python/check_reference.py`) |

The quantum levels suppose that the reductions have quantum-accessible memory and random oracles of their own for free, and that the signer's work counts as classical. Without the memory, or with that work counted as quantum, no bound is left for the 128-bit sets at $2^{64}$ signatures. [SOUNDNESS.md](../SOUNDNESS.md) lists the claims of all three papers of [the note](../README.md), each with its assumptions.

## Building and checking

Sources for the paper live in `tex/`. Building them needs TeX Live and `latexmk` ([build-pdfs.sh](../build-pdfs.sh) names the packages). The implementations, checks and scripts live in [`python/`](python/README.md), whose README lists what they need. The implementations are slow and not constant-time.

```
(cd tex && latexmk -pdf main.tex)    # rebuilds the paper, as tex/main.pdf
sh python/check.sh                   # the Python checks, in about 20 minutes
```
