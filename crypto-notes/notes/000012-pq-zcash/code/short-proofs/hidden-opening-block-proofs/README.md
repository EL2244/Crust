# A shorter block proof with hidden openings

These programs choose parameters for [protocol K and its chain](../../../notes/short-proofs/hidden-opening-block-proofs.md), check Condition (layout), and compute sizes and error bounds.

First run `sh image.sh`, which requires GCC and an AVX2-capable processor. Then run `sh table.sh`, which runs for about ten minutes on a single core. Each remaining script is run as `python3 NAME.py`, and its stored output is in `NAME.out`. The folder depends on [`../flat-block-proof`](../flat-block-proof/), [`../../shared/flat-counts`](../../shared/flat-counts/) and [the prototype of set W](../../quantum-proofs/quantum-ledger-reductions-set/).

## Choosing parameters

The search balances bytes and proving time. The timings it uses are modeled, with an assumed cost for each operation. The main costs are 33 ns for an oracle query, 35 ns for a Keccak-p call and 0.097 ns for a butterfly. The model of the block proof R reuses the query and butterfly costs. The modeled times guide the choice of parameters and enter no size and no error bound.

| File | What it does |
|-|-|
| `keel.cpp` | Searches for the levels of the keel, the page's sequence of tagged codes, and for those of layer 0's opening |
| `top.py` | Gives the bytes and modeled time of the last layer, which the code calls the top |
| `search.py` | Combines the parts into the shortest proof that it finds within a time budget. `CHAIN=m` does so for a proof of the chain that lists m others |
| `table.sh` | Builds `keel`, and writes `top.out`, `search.out` and `chain.out` |

A line of the outputs starts with the parameter set, W, and the number of slots. The sumchecks of layer 0 make up the *front*. K0 sends them in the clear. K1 uses grids instead, and the long messages of a grid also carry the caps of the trees in the keel. In `search.out`, the bytes of the last layer are interpolated, while `shape_bits.py` counts them exactly.

## Counting and checking

| File | What it does |
|-|-|
| `image.sh`, `image.py` | Read set W's constraints, count the lanes of the image (the part of the table that the reader must find) and the products at each depth, and run Reb, the program of hypothesis (G) that rebuilds the wallet proofs from the image |
| `shape.py` | Lists the rounds, strings and calls of one set of parameters, places the calls in the grids, and evaluates Theorem K. The scripts below use it |
| `layout.py` | Prints every clause of Condition (layout) with its value, and the counts n_d. Five altered sets must fail |
| `shape_bits.py` | Bytes, calls, round errors and the longest proof. The page's table is for 912 and 80 slots, which hold 910 and 75 payments |
| `chain_bytes.py` | The size of a body in the chain, and the bytes kept and relayed per block |
| `digits.py` | Theorems K and K′ and the flat ledger's bound on set W, for classical attackers and ideal oracles |
| `reader.py` | An estimate of the reader's work on an honest log |

## Small tests

- `identities.py` checks, over GF(2^16), the identities that an honest prover relies on: the keel's folded weights, links, grids and closings.
- `listing_rule.py` runs random histories with reorganizations under the listing rule. It counts how often an open body is missing, first when every block arrives with all its open bodies, and then when each of them is withheld with probability 0.3.
