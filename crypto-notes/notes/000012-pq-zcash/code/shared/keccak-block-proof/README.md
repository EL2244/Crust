# The block proof of the flat design

This is the prover and verifier of the block proof in [the flat design](../../../notes/systems/flat-design.md). One proof shows that every record in a list has a body that passes Check and Tie. The code follows Section S2 of [the ledger's supplement](../../../notes/systems/flat-ledger-theorems-details.md), and can end in any of five openings.

| Protocol | Where it is specified | Entries |
|-|-|-|
| Unique decoding | Section S2 | `base-*`, `w-half-*`, `middle-*` |
| The cube-root bound, with values | Section S2 | `cube-*` |
| Values, slopes and polynomial multipliers | Section S2, on the levels of [the masked proof](../../../notes/recursion/masked-wallet-aggregation.md) | `mult-*` |
| J, on lists | Section S16 of [the supplement on set W](../../../notes/quantum-proofs/quantum-ledger-reductions-set.md) | `w-*`, `pins-*` |
| R, one row a level | [The shorter block proof](../../../notes/short-proofs/flat-block-proof.md) | `R-places-slots`, which holds any type that needs no more units |

It needs g++ and a processor with AVX-512, VBMI, GFNI and VPCLMULQDQ, and what [the wallet provers](../flat-releases/) need. A block of 910 payments takes about 4 GB of memory. The code is not constant-time.

## Running it

    bash run.sh DIR test
    bash run.sh DIR tables
    bash run.sh DIR cheats
    bash run.sh DIR sizes

Each builds in `DIR` and makes 32 wallet proofs, from fixed seeds, for each parameter set and each $K$ that it needs.

- `test` flips bits of proofs, changes lists, and runs the prover on false bodies and records (`test.out`).
- `tables` tests the first half of Lemma S2.1: given a record, the constraints fix every committed bit that is not a bit of the body (`tables.out`).
- `cheats` runs provers that change one message, nonce or table and go on honestly, and malformed lists. For each check of the verifier, `cheats.out` counts the cheats that pass without it. The checks with no such cheat guard lengths and indices, the record's type, or an event of probability $2^{-64}$.
- `sizes` runs the lines of `runs.txt` (`sizes.out`, `times.out`). Longer lists repeat the 32 payments, and every slot is proved and verified in full.

A proof's length moves with its query points, by up to about 2 kB. So `collect.py` adds the computed mean of the opening to the measured bytes of steps 1 to 6 (`means.out`), and writes [the table that other scripts read](../flat-oracles/block_proof_sizes.json). The files `*-chain.out` come from `BLAKE2B_CHAIN=1`. In `times.out`, *records* is the validator's Derive for all payments, without parsing, and the fields after *together* split the prover's seconds by step. A prover's time includes the grinding of that one proof, which moves it by a few percent, and by up to a fifth on the middle set.

With `AVX2=1` the commands build for processors that have only AVX2 and PCLMULQDQ. The proofs are the same, which `test_avx2.sh` checks, and `times_avx2.sh` times both builds on one machine (`times-avx2.out`).

`test_opening.sh` and `test_one_row.sh` run the openings alone, on random tables, at every entry. A number of slots without an entry takes the next larger one. Their outputs have the same names, and `test_opening_times.out` has times. The first also tests the encoder (`test_code.cpp`).

## Files

| File | What it holds |
|-|-|
| `main.cpp` | The program `block`, which proves, verifies, measures and tests |
| `library.cpp`, `block_proof.py` | The same as a library, and its Python wrapper for the test chains |
| `type.h` | A payment type, compiled from a set's constraint program: places, groups of products, weights and the layout of sites |
| `witness.h`, `prove.cpp`, `rounds.h` | The prover of steps 1 to 6 |
| `keccak_rounds.h`, `slices.h` | Step 5 on bit-sliced states |
| `portable.h`, `second_pass_portable.h` | What stands in for AVX-512 and GFNI |
| `verify.cpp` | The verifier of steps 1 to 6 |
| `opening.h` | What step 6 hands to an opening |
| `transform.h`, `code.h` | The encoder over $\mathrm{GF}(2^{32})$, and Merkle trees |
| `lists.cpp`, `rows.h`, `wide.h` | The first four openings |
| `one_row_prover.cpp`, `one_row_verifier.cpp`, `row_*.h` | Protocol R |
| `cheats.h`, `test_cheats.h`, `test_tables.cpp` | The cheating provers, and the test of the committed bits |
| `entries.py`, `entries.txt` | The level lists of the first four. `entries.py check` computes every round's error exactly (`entries.out`), and `search` finds lists for a given coding time |
| `make_row_entries.py` | Writes R's lists, `row_entries.h`, from [the scripts of its page](../../short-proofs/flat-block-proof/) |

The field, the oracle $G'$ and the transcript are those of [the logged design's block proof](../../systems/logged-design/chain/seal/). Programs, records and public words come from each set's folder, which `build.sh` names.

## Choices that the specification leaves open

- The prover never divides by a challenge, so quadratic rounds have degree 2 and a proof fails only if a round runs out of nonces.
- A unit has $2^a$ slots and $2^b$ places, as its entry says. Slots are a multiple of 16, filled by repeating the last record. A unit may reach past the last slot. The honest bits there are 0, and any others describe calls that no record reads.
- The bits of a site run in the order given in `type.h`. Constants that views read from In are moved out at step 3.
- Under R, the closing at depth 1 runs to one term, so that the weights on column and message words stay tensors. Its other closings stop at four terms, while the other protocols run all closings to one.
- A record enters step 0 as its item, one long query to $G'$ made by the set's `derive.c`. All other queries are single BLAKE2b calls, under a personalization string of their own (`calls.h`).
- The nonces come first in a proof, after a length of two bytes.
