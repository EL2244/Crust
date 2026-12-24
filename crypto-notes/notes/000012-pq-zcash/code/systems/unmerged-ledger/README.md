# The unmerged ledger: prototype and figures

A small chain for [the unmerged ledger](../../../notes/systems/unmerged-ledger.md) lives in this folder. Its nullifiers are static, and a payment has 2, 4, 8 or 16 inputs. For the wallet proof it draws on [the lean payment proof's library](../../short-proofs/lean-payment-proof/lib/), both the dense variant and [the structured one](../../../notes/systems/unmerged-ledger-stages.md). Signatures use instance P5 of [the AES signer](../../shared/aes-signer/), suite C with the fast set.

| File | What it holds |
|-|-|
| `ledger_relation.h` | The payment relation as a circuit of SHAKE128 calls |
| `link.h`, `link.cpp` | The link and the signature |
| `chain.h` | The note tree, the validator, the device and the host |
| `main.cpp`, `tests.h` | The program `ledger`, with the modes `counts`, `test`, `hiding`, `sizes` and `times` |
| `params.py` | The shortest shape of the opening for each circuit, with the error of every round. It writes `shapes.inc` |
| `epochs.py` | Computed shapes and sizes of payments whose nullifiers change with the epoch, with a check that each shape meets the conditions of [the stop bound](../../../notes/systems/unmerged-ledger-hiding.md) |
| `figures.py` | Payments per block, times per block, the growth of the chain and the bounds of Sections 2 and 3, with Tachyon's sizes from [`shared/tachyon-sizes`](../../shared/tachyon-sizes/) |

`sh build.sh` produces `bin/ledger`. Clang is needed, as is AVX-512 with VBMI, GFNI and VPCLMULQDQ. `sh run.sh` builds it too, writes all the saved outputs in about 15 minutes, and fails if a test gives an unexpected result. `params.py` and `epochs.py` depend on numpy.

Seeds are test seeds, and the code does not run in constant time. Memos are opaque byte strings, and the transparent pool consists of named coins that carry no signatures, at the values that a payment states. Each block holds one payment, so there is no rule on room or on the size of fees. A plan's randomness, with the change's and a deposit's throwaway key, comes from a counter in `main.cpp`. The host has a single build, so the key from which it expands a proof's randomness carries no build identifier.

## Reading the outputs

Each cheating prover in `test.out` is run on a false witness. `violated` is the number of equations and meets that fail. For each group of equations in the relation there is a witness that fails that group alone. The final word is the rule that rejects the payment, and `body` denotes a proof or signature. The theft in which $\mu$ comes from the prover is a control: it shows what the oracle's $\mu$ prevents. Flipping a witness bit need not make the witness false, because some bits are padding, and some words matter only for a dummy input.

The challenges in `hiding.out` are held fixed. The first test varies each mask separately and identifies the message that mask covers. The second computes the rank of the map taking the rows' randomness to the pin, the opening's three messages, the opened columns and the top coefficients of the row tails.

For `ledger_times.out`, proving and signing times are means because they include nonce searches. Checking times are medians. They include building the circuit for the statement, which the lines on junk proofs time separately. The checks that the host runs before it releases a payment (`prove_with_checks`) test the witness, verify the proof and redo its nonce searches.
