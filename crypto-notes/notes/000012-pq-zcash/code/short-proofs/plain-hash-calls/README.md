# Counts for plain hash calls

These programs go with [Hash-based proofs on plain hash calls](../../../notes/short-proofs/plain-hash-calls.md). `sh run.sh` writes the outputs of the scripts. They need Python 3 and NumPy.

| File | What it computes |
|-|-|
| `figures.py` | The table of Section 2 |
| `schedule.py` | The rounds of each proof, and the hash calls of its verifier on keyed and on plain calls. On plain calls it takes the cheapest way to cut the transcript into steps under rules F1 to F3 |
| `circuits.py`, `calls.py` | The blocks that the sixteen circuits fill on plain calls, and the reach of cache and service steps. A *lift* moves a cache by one epoch |
| `nullifier.py` | The round errors, size and verifier's calls of a history proof that computes each nullifier by a whole call (Section 8) |
| `shapes.py` | The shortest shapes at the modeled time of the original ones. The search and the model are those of [`proof-codecs-split-merge`](../proof-codecs-split-merge), whose README explains the notation for shapes |
| `sizes.py` | The long form, mean and padded length of each shape in `shapes.out`. The page quotes the padded length. `rounds.out` gives the bits of the weakest rounds |
| `front_share.sh` | The share of proving time that goes to rounds N1 and N2, measured on one core with [the recursive design's prover](../../shared/recursive-proof) |
| [`prover/`](prover) | The calls of the prover's own verifiers, one more than `schedule.py` counts on plain calls, its times on keyed and on plain calls, and tests of the format |

In the names of shapes, `plain` has Lemmas L1 to L4 alone, `switch` adds the short switch, and `cubic-1.25` adds cubic constraints with the cost of a block multiplied by 1.25. The suffix `reach65` marks tables that keep a reach of 65 epochs. Pool, Seal, Big and Mid are the mergeable, block and two wide shapes.

The [recursive design's prover](../../shared/recursive-proof) proves and verifies on plain calls when its program `cycle` is run with `PLAIN` set.
