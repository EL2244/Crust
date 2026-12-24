# The key proof's format in Lean

This goes with Section 1 of [the page on twins whose signers answer with proofs](../../../notes/recursion/proof-cycle-twins-signers.md). [The recursive design's library](../../shared/recursive-ledger/) proves the key proof sound as an interactive protocol, for any parameters and word program that pass three tests (`row_safe`). `KeyProofFormat.lean` removes these hypotheses for the format `pin`, which opens 28 of 1,792 columns. Its program has the rows of [`prog/blind.json`](../../../code/keys/hash-key-blinding/row/prog/blind.json), with the constants of a test chain.

| Theorem | What it says |
|-|-|
| `program_ok` | The word program passes the test that it computes the two tagged BLAKE3 hashes. The kernel evaluates the test, in under a minute and with about 10 GB of memory. The library does the same for the parameters (`pin_ok`, `pin_lay`). |
| `format_arrays` | The hypothesis of Lemma E0. Fix any seven rows whose words do not open the blinded key. Then the sumcheck rounds end in a false linear claim about them, outside bad sets of density $2^{-132}$. |
| `format_safe` | For any committed columns, some of them missing, each challenge of a key proof and of its share of the joint run errs with density at most $2^{-132}$, and an accepted run decodes to an opening of the blinded key. |

Each challenge is read from a uniform cell of four 512-bit answers, with grinding. The decoder in `format_safe` is defined by choice, as some rows of low degree that fit 79 columns, and has no running time. The page's decoder and its time are on paper.
