# Closing a log of merged proofs

These scripts evaluate the bounds of [Closing a log of merged proofs with one succinct proof](../../../notes/systems/closing-merged-logs.md). The bounds are for classical attackers and ideal oracles. The round errors of the wallet proofs and of the block proof are inputs, from Section 5 of the page.

The scripts need Python with numpy, and import the extraction bound from [shared/merge-bound](../../shared/merge-bound). Run each as `python3 NAME.py`. Its output is stored in `NAME.out`.

| Script | What it computes |
|-|-|
| `joint_bound.py` | The bits of the main theorem's bound, at error 1/2 and $2^{-20}$; the bits for supply integrity and for theft alone; the bytes of log per payment |
| `joint_parameters.py` | The extractor's parameters and the largest terms of the bound at $T=2^{115.9}$; the nodes that remain per live payment after random cuts |
| `supply_theft_bits.py` | The bits for supply integrity and for theft under other lengths and caps |
| `relation_sizes.py` | The calls of $h$ in the spend relation, with and without the encrypted witness of [the supplement](../../../notes/systems/closing-merged-logs-bytes.md) |

In `supply_theft_bits.out`, `words` is the length in bytes of commitments and the other hashes inside relations. `sizes only` drops the cap on heights. `Delta` drops both declared sizes and heights, and gives the page's $\Delta$, a bound on the live slots of merge proofs at or below any slot. The values in parentheses are the best extractor parameters that the search found.

## What closing costs

`closing_counts.py` counts the BLAKE3 calls and field operations by which a circuit would derive the challenges of one payment and one merge proof, and fold them into native values. The spend proof is the one that Section 5 of the page prices: the group proof of [the logged design](../../../notes/systems/logged-design.md), with 128 lookups in pruned nullifier sets, tested by polynomial multipliers or by a random modulus. The counts follow the formats, and assume an order of evaluation for each sum.

`load/` proves circuits of that size with the wide prover of [the cell prototype](../../shared/cell-prototype), on one core (`bash run.sh`; Rust, AVX-512 and GFNI). The saved run, `load/run.out`, is from a Xeon Platinum 8488C. The circuits have the counted calls and operations, over a field of 192 bits, but not the wiring of a block prover for logs. That prover has 18 words of further witness beside each call, and the field operations need about 430,000 words per payment. So its shape for 98,304 calls holds four payments, where the 6,354 calls of each payment alone would allow fifteen. The first line of the output fills the shape with calls, 6,100 to a payment, to time a call.
