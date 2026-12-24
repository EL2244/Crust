# Runs of the masked seal

These scripts run [the prover and verifier](../../../shared/masked-seal/) on wallet proofs, for Sections 1 and 7 of [the page](../../../../notes/recursion/masked-wallet-aggregation.md). `sh run.sh IMAGE RECORDS TABLE WORK` makes all the outputs from the circuit files, wallet proofs and anchors that [`../circuit/`](../circuit/) builds. It calls `tests.sh`, `formats.sh`, `times.sh`, `summary.py` and `admission.py`. Lean's verdicts are added if `SEALCHECK` names a compiled [SealCheck.lean](../../../../lean/shared/recursive-ledger/SealCheck.lean). The largest format needs 35 GB of memory.

| Output | What it shows |
|-|-|
| `tests.out` | Altered records, seals, lists and witnesses are refused, and so are the seals of provers that send one false message or nonce. One forged seal of each kind also goes to the other two verifiers. A seal is a function of the prover's arguments and keys, for any number of threads |
| `loading.out` | Circuit files with one fault each, which this verifier and the second refuse to load (`loading.py`) |
| `formats.out` | A seal in each of the 19 formats, and a copy with one bit changed, under three verifiers: this one, [a second](../second-verifier/), and Lean's `chkSeal`. It also gives the widest tag fields of Section S2 |
| `times.out`, `summary.out` | Sizes, times and memory on one and on eight cores of an Intel Xeon Platinum 8488C, for distinct wallet proofs |
| `admission.out` | Core-seconds of the seal and of [the graded tower](../../../short-proofs/graded-tower-seal/proofs/), without and with admission |

No test reaches the check that $\varpi\ne 0$, which needs a challenge of 0.

The prover's times leave out admission, the checking of wallet proofs as they arrive, and include computing the witness, grinding and the prover's check of its own seal. `times.out` gives admission apart, in core-ms per group.
