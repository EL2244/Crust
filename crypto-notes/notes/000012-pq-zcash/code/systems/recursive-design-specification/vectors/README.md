# The recursive design: test vectors for keys and cc words

These vectors go with Appendix A of [the recursive design in full](../../../../notes/systems/recursive-design-specification.md). They are for network 1 and the parameters of §16, with $\mathsf{pid} = 0$ and $\mathsf{MAX} = 2.1 \cdot 10^{15}$.

`python3 vectors.py` prints `vectors.out`, one name and one hexadecimal value per line. It needs the packages blake3 and pycryptodome.

| Lines | Value |
|-|-|
| `seedN.core`, `.se` | The children $\mathsf{seed}'$ (§7) and $\mathsf{se}$ of two seeds |
| `seedN.transparent` | The three 16-byte secrets of the transparent key with key label 7 |
| `seedN.ACCOUNT.sk`, `.ask`, `.tk` | The account's seed, the secret behind its token key, and the token key, for single accounts 0 and 7 and one shared account |
| `ccN.field.sha256` | SHA-256 of the memo field of §17, with its count, for a bundle of $N$ groups with cc words |
| `ccN.txid`, `.txid.without` | The txid with the cc words, and without them |
| `ccN.pairJ` | The pair for group $J$ that goes to the proof's check |

[`KeyVectors.lean`](../../../../lean/shared/recursive-ledger/KeyVectors.lean) recomputes every line but the seeds, labels and `.ask` from the ledger's Lean definitions, and compares. In [the Lean folder](../../../../lean/), `python3 runs.py KeyVectors` runs it, and [all 29 values agree](../../../../lean/runs/KeyVectors.out). KMAC256 is not defined there, so `vectors.py` tests its KMAC on a sample of NIST's for SP 800-185.
