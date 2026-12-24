# Code for memos bound to their payment, and hash calls counted by tag

These scripts go with [the supplement on memos](../../../notes/quantum-proofs/quantum-ledger-reductions-memos.md). Each NAME.out is the output of NAME.py.

## The ledger with bound memos (S17)

`models/memo-ledger/ledger.py` is a small executable ledger, with SHAKE256 as its hash and ideal proofs, signatures and KEM. `bash run.sh` runs it with the seeded memo (`seed`) and the flat ledger's plain memo (`plain`). The attacks are functions of `ledger.py`, named at the start of each line of output. Of these, `copyout`, `tracer` and `swapj` replay an entry, and `twin` makes a twin of a deposit. For these four, `True` means that the payee credited the note. Each of the others runs twice, with every check in place and then with the checks named after it on its line deleted; `idle` means that it fails even then. The function `lost` takes random walks to test that a malicious host cannot make Scan miss an output, and `fuzz` looks for repeats and deficits.

The symbolic test of Theorem B3 is [memos.sh](../quantum-ledger-privacy/models/symbolic/memos.sh).

## Figures (S18)

Run a script in `readings/` with `python3 NAME.py`. They use [the shared modules](../../shared/ledger-readings/), which put ideal values in for the hash, and the comment at the top of each explains its output.

| Script | What it computes |
| --- | --- |
| `tag_counts.py` | The calls of the hash that a transaction and an approval make, part by part, beside what the bound allows. It takes the signer and the block proofs from [the count of honest work](../quantum-ledger-reductions-set/honest-work/) |
| `calls_by_tag.py` | Theorem E for set W, with all calls of the hash counted or only those under each program's tags. It takes about three minutes of core time |
| `device_by_tag.py` | The same count for a device that approves with a proof, on the middle set at W's widths, for two sizes of the approval proof |

## Numerical checks

`bash run.sh` in `toys/` tests the lemmas on small random instances, and needs NumPy. `tag_compile.py` tests Lemma S18.1, `tag_sponge_counts.py` the counts behind Lemma S18.2(b), and `tag_compile_twice.py` its part (c).
