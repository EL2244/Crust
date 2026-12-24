# The ledger of the sealed-cell design

These runs exercise [the ledger crate](../../../shared/sealed-cells/ledger/) on the rules of [the page](../../../../notes/systems/sealed-cell-design.md), A.4 and A.6 to A.9. `sh run.sh` rewrites the outputs, and `sh run.sh bench` the times. They need x86-64 with AVX-512.

| File | What it shows |
|-|-|
| `flows.out` | Honest histories on real proofs under each of the four KEMs, with the byte counts of G.6, and a new branch that deepens the note tree |
| `attacks.out` | Each attack against the intact rules and with its checks deleted, on relations that run directly |
| `forced.out` | The same attacks with real provers, which run on whatever witness an attack supplies. The attack that fills a small note tree runs on ideal proofs only. The last line of both files lists the checks that no attack deletes |
| `fuzz.out` | Random histories, and which deleted checks they notice |
| `second.out` | `second.py`, a second implementation of the keys, notes, identifiers and facts of A.11, against the crate |
| `start.out` | Faults planted before start-up, and the test that stops each |
| `bench.out` | Times of the wallet, the device model, a relay, a block prover and a validator |

The attacks and the random histories use a toy KEM. A Build hashes the program's file, so the tallies in `fuzz.out` change a little with each compilation.
