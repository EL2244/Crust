# Potluck: threshold signatures from FAEST

The $n$ holders of a FAEST key shared with threshold $t$ can produce an ordinary signature with no dealer involved, by running the signer in honest-majority multiparty computation (MPC) among at least $2t-1$ parties. Signing ends with a step that only selects which nodes of a secret tree to reveal. In FAEST′, the variant we propose, the message is hashed at that step, which lets the MPC run before the message is known. Its output is a presignature; later, $t$ of the holders who took part in it sign in two rounds. We name this protocol Potluck.

For a 2-of-3 key with EM-128f, run with all parties on one machine over an emulated network with a 50 ms round-trip time, Potluck needs 0.10 s from message to signature. Running the unmodified signer in MPC requires 5.2 s, or 3.9 s in a setting that uses fewer rounds and close to twice the traffic. The MPC itself costs about the same ahead of the message: 13 MB from each of the three parties and 200 rounds for one presignature. The MPC covers the 128-bit parameter sets.

Security holds for one sharing of the key against fewer than $t$ corrupt parties, fixed in advance, any of which can abort a run without being identified. A helper that joins the MPC without a share counts as a party. The MPC needs private, authenticated channels; with these, the protocol uses no public-key cryptography. The proofs reduce forgery to the pseudorandomness of AES in counter mode and of SHAKE under many keys, to the collision resistance of SHAKE, and to forging against a single signer that reveals part of each signature before the message is chosen. The bound on that last term models SHAKE as a random oracle and relies on [further assumptions about AES](../SOUNDNESS.md#assumptions).

The change has drawbacks. FAEST′ needs a new verifier, tolerates faults less well than FAEST does, and gives up part of a precaution: version 3 hashes the message into the IV against multi-target attacks on the leaf commitments. The tree behaves like a Schnorr nonce; a presignature used for two messages reveals the key, and the signers must jointly enforce single use. Anyone who decrypts the traffic of a presigning run, even later, also learns the key.

| Folder | Contents |
| --- | --- |
| `tex/` | The source of [paper.pdf](paper.pdf). The main text takes about 25 pages, and the appendices hold the proofs and details. Versions of the main theorems, including those on the MPC protocols for three parties and for larger committees, are proved in [Lean](../lean/README.md). |
| `rust/` | [The implementation](rust/README.md): key generation, presigning, signing and resharing, with tests and measurements. The single signer and verifier are [proved equal to their models](../lean/ties/README.md); for the rest, the proofs cover the protocols and tests link the code to them. The [deployment requirements](rust/README.md#deployment-requirements) list the ways in which a deployment can lose the key. |
| `scripts/` | Programs that recompute the paper's tables of security levels and its derived figures for related work, and run its attacks on weakened protocols (on a model with an ideal functionality in place of the MPC) and on faulty signers. The security levels take generic attacks on the ciphers to be the best ones, and the quantum levels fall short of Grover key search. |

[SOUNDNESS.md](../SOUNDNESS.md) pairs each claim with its assumptions.

## Building and checking

The paper needs TeX Live and `latexmk` ([build-pdfs.sh](../build-pdfs.sh) names the packages). Run from this folder, the command below writes `tex/main.pdf`; `paper.pdf` is a copy of it.

```
(cd tex && latexmk -pdf main.tex)
```

The scripts require at least Python 3.10.

```
python3 scripts/classical_bounds.py    # the classical security levels and the worked example for 2-of-3; reads ../faest-v3-security/tex/rom.tex
python3 scripts/quantum_bounds.py      # the two tables of quantum levels; reads ../lean/tables
python3 scripts/comparison.py          # the figures of related work that we derive from published ones, and two estimates of cost
scripts/check.sh                       # these three and scripts/values.py (the formulas at a few points), against the output stored in scripts/out
python3 scripts/attacks.py             # attacks with one rule of the protocol removed or one fault injected, and the costs of birthday searches
```

The first three scripts need no other packages and finish within a few seconds. Each fails if its tables differ from those in the LaTeX sources. They also print the figures quoted in the text and assert the numerical side conditions of the proofs, naming tables and theorems by their labels in `tex/`. On 4 cores with the `cryptography` package of [requirements.txt](../requirements.txt), `attacks.py` runs in approximately 3 minutes, and in twice that without it. Seeded randomness makes its output reproducible, and each result is asserted.

[rust/README.md](rust/README.md) has instructions for the implementation's demonstration, tests and benchmarks.
