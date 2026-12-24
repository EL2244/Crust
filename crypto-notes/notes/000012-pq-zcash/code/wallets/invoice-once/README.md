# Models of paying an invoice once

These programs go with [the page on paying an invoice once](../../../notes/wallets/invoice-once.md). They need Python 3 and no packages. `sh run.sh` writes every `.out` file, in under an hour on four cores.

In these models the hash, signatures, proofs, masks and KEM are ideal, and each transaction contains a single group. Rules keep their names from the page, and most can be disabled. Disabling a rule produces a *mutant*. For mutants, each line of output reports the first alarm that the mutant raised, or `-` if none was raised.

| File | What it does |
|-|-|
| `ledger.py` | The value statement with claims, refunds and lending slots, and the validator. |
| `search.py` | Visits every state of a small ledger: five blocks, epochs of two blocks, up to four transactions, five classes, and all witnesses that an attacker with every viewing key can form from them. It checks Theorem 1, theft, and that honest claims and refunds pass. |
| `wallet.py` | Keys, requests, memos, the paying device, the reader (rules P3 to P5 and R1 to R4) and a chain with forks. |
| `hostile.py` | Random plays in which hosts lie to the device in sixteen ways, plant leaves and entries, hold back payments and fork the chain. At the end every honest party scans and spends what it counts, and the totals are checked against Theorems 2 and 3 and Proposition 4. |
| `honest.py` | Random plays of a host that follows rules H1 to H6, with plain payments, retries and corrected requests. The host either loses its files or sees forks above the final depth. The user declines whenever the host asks. |
| `aimed.py` | Plays aimed at rules on which the searches raise no alarm: a longer search on one class, a fork that swaps two tries, and hosts that tell one lie. [`mutants_kept.txt`](mutants_kept.txt) has reasons for the rules that still stand. |
| `costs.py` | The hash calls, sizes and waits of Section 5, and the age caps of Section 3. |

In the two wallet models an epoch has four blocks, a block is final when it is four deep, and an approval lives for five blocks.
