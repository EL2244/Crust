# Scripts for shorter recursive proofs

These scripts compute the sizes and bounds in [the page on tighter encodings and the split merge](../../../notes/short-proofs/proof-codecs-split-merge.md). They need Python 3 and NumPy, and `sh run.sh` writes every `.out` file in about two minutes. They count bytes, hash calls and error probabilities. [`proofs/`](proofs) makes and verifies proofs of these shapes, lays out their circuits and times them.

| Script | What it computes |
|-|-|
| `model.py` | Where the bytes and hash calls of the original proofs go |
| `../../shared/row-tails/wire.py` | In `wire.out`, each shape's decoded length, the exact distribution of its encoded length, and the probability of overflowing the padded length, which is the size that the page quotes |
| `limits.py` | Overflows over many proofs and more tries, and the counters, tree heights, salt keys and hash keys of the shapes, here and in [`folded-row-per-level`](../folded-row-per-level) |
| `rounds.py` | The bits of the weakest rounds at each level, in exact arithmetic |
| `pairs.py` | A search for mergeable and block shapes at a given proving time. Lemma L4 takes a further 7 bytes off its lengths for each of the accumulator's 54 coordinates, or 378 bytes |
| `merge_shape.py` | The fastest unmasked shapes that a parent can verify in a given number of calls. The first of each list is an `.inner` shape of `shapes.txt` |
| `release_times.py` | The thin registry's proving times in the linear model, and its lead at equal time, from the two searches above |
| `search.py` | The search routines. Run alone, it shows what each option saves on a block proof |

The searches use a linear model of proving time, whose four unit costs are inputs at the top of `search.py`, within a quarter of [the measured ones](../../shared/row-tails). The circuit sizes in `run.sh` and `pairs.py` are inputs too. They count the blocks that a circuit needs besides those for its children. `ONE` is that count for bd, the fullest masked circuit of the split merge (the page's section 2 names them): its 4,973 calls in [`circuits.out`](proofs/circuits.out) and the 65 blocks that hold no call, less the 2,866 calls of [its child](proofs/child_costs.out). The limits given to `merge_shape.py` are the calls of the `.inner` shapes. The page's table of sizes depends only on `shapes.txt`, and not on these inputs.

## Reading shapes.txt

A name gives the variant of the recursive design (`cube` for the 128 kB variant, `multipliers` for the 81 kB variant) and the set of circuits (`same`, `split` for the split merge, or `thin` for the thin registry). The suffix is `.upload` for the mergeable proof, `.block` for the block proof, `.inner` for shape M, and `.big` or `.mid` for the wide shapes.

A shape has these parts, in order, some of them optional.

| Part | Meaning |
|-|-|
| `122950=` | The padded length |
| `3:` | Folds are counted by the cube-root bound |
| Seven numbers | The base-2 logarithm of the blocks in the table; its rows; 1; whether it is masked; salt words; 1 plus 256 times the grinding bits of a fold; the dimension of the last level |
| Four numbers for each level | Bits folded, height of a stratum, opened positions, grinding bits |
| After `/` | For the polynomial-multiplier test: seed pairs, agreement threshold, and bits of the last fold |
| After `~` | Strata at each level |
| After `!` | The base-2 logarithm of the strata in a group, at each level. A shape with `~` and no `!` has one tree at each level |
| `^256` | Leaves hash no index word (Lemma L3), and nodes have 256 bits |
