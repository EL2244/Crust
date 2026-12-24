# Pages: prototype and cost scripts

This folder holds the code for [the construction of pages](../../../notes/short-proofs/stored-polynomial-oracle.md); a page carries a vector from one hash-based proof to another. `sh run.sh` builds the prototype and regenerates the `.out` files other than `times.out`, and `sh run.sh time` also redoes the measurements in `times.out`. The prototype runs only on a processor with AVX-512, VPCLMULQDQ and GFNI.

## The prototype

`page.c` runs pages with the parameters of profile P1 over 8,192 elements of GF(2^256), hashing with keyed BLAKE3. `page.out` records the verifier's hash calls, products and bytes, broken down by kind of slot, along with the outcomes of the tests.

| File | What it has |
|-|-|
| `gf256.h` | The field, eight products at a time, and the additive NTT |
| `tree.h` | The oracles $H$ and $G$, and the page tree with its tags and cap |
| `claims.h` | The prover's values at the pin points, and the weights of a batch of claims |
| `page.h` | The prover and verifier of Section D, and export |

Of the base IOP, the prototype keeps only what pages use. The claims go into one batch, which a sumcheck proves, and an ideal commitment supplies the verifier with the value of each committed vector's multilinear extension at the last point. No hash calls from that part enter the counts. The tests draw their vectors from a fixed seed. For each check of the verifier and each message that it absorbs to bind a vector or a value, they include a forgery that passes without that step and fails with it; among them are cases 1 to 4 and 10 of Proposition 1.

We built with GCC 13 and recorded `times.out` on one core of an Intel Xeon Platinum 8375C at 2.9 GHz. Its figures are medians, over three runs (`median.py`), of the median inside a run, with all allocation done before timing begins. Lines marked `tree` time the encoding and hashing of $2^{lK}$ elements at width $2^{lm}$. Prover times count the prover's own tree but not the sumcheck.

## Scripts

| Script | What it does |
|-|-|
| `toys.py` | At toy sizes over prime fields, compares error rates with Lemmas 3 and 4 and Proposition 2(b), and runs cases 1 to 6, 8 and 9 of Proposition 1. The observed rates carry sampling error. |
| `base_iop.py` | Evaluates the errors of Lemma 7 at $q=2^{256}$. Counts that IOP's verifier calls, and the factors that a load gains over rehashing once they are charged to it (Section I). Also prints the calls inside the price from `verify_cost.py`. |
| `costs.py` | Computes the cost tables of Section I, with the figures for grinding, bit gates and verification in a circuit. For Section G it computes the least number of pins, and the cost of a load under published list bounds. |
| `floors.py` | Computes the lower bounds of Section G on the hash calls of any checker, and the subfield thresholds of Proposition 2 in exact arithmetic. It also finds where the Johnson variant takes the lead, and the factors gained over rehashing. |
| `subfield_list.py` | Evaluates Proposition 2(a) at full size, and checks its list and pin failures exhaustively for the points of GF(16) in GF(256). It also gives the cost of a page with and without a product gate. |

The scripts rely on three common modules. `hashing.py` provides keyed BLAKE2b and Merkle trees for the toy instances. `model.py` works out what a store and a load cost, drawing its timings from `times.out`. `verify_cost.py` is a coarse model of verifying a WHIR-style proof inside a circuit, and it is the source of the verifier costs that Section I assumes.

The outputs use four letters: E denotes an exact load, L a load of a stored page, C a canonical load and J the Johnson variant. The word "floor" there means a lower bound, while "leaf verification" means the cost of verifying a separate proof.
