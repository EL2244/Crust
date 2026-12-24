# Payments merged with no random oracle in any circuit

This is the prototype in Section 6 of [merging and cutting proofs](../../../notes/recursion/merging-cutting-proofs.md#the-prototype). It implements the proofs and formats of that page and of [the instance page](../../../notes/recursion/merging-cutting-proofs-instance.md), whose Parts are cited below. With `-DUNSIZED` it is the variant of [merging with no declared size or depth](../../../notes/recursion/uncapped-merge-ladder.md).

## Running it

The programs are in C++17 for GCC, and need AVX-512 with VBMI2, GFNI and the SHA instructions. The field arithmetic is in `../../shared/tower-kernels`. Each command builds into `build/` and writes the `.out` files in `tests/`.

    sh run.sh tests        # about eight minutes
    sh run.sh mutants      # about 90 minutes of processor time; J sets the number of jobs
    sh run.sh bench        # blocks of 910 and 75 payments, and the variant at 910; or give a number
    sh run.sh deep         # the variant, to depth 16,383
    sh run.sh reference    # needs Python with numpy, blake3 and pycryptodome

`reads.py` stands apart from the prototype. It computes how long a note stays spendable, and the size of a spend with 128 reads (the page's lookups). Run it with `python3 reads.py`; its output is in `reads.out`.

## Files

| File in `src/` | What it holds |
|-|-|
| `base.h`, `gates.h` | The fields, the hash $h$, keyed BLAKE3, and the 196 gates (Part 1) |
| `slot.h`, `sinks.h` | What a slot asks of its content. The weights of its equations, as a table for provers or folded into the native value, and the predicate on anchors (Part 3) |
| `node.h`, `node_prover.h` | The merge proofs of six and eight rounds, their queries, Check, and the slot of a node (Parts 2, 5 and 6) |
| `row_system.h`, `row_check.h`, `row_prover.h`, `leaf_kernels.h` | The row proof, for any relation, in the format of Part 8. [The batching prototype](../cross-prover-batching/row/) has another, with the same checks, for one statement and in the formats of its page |
| `relation.h`, `circuit.h`, `spend.h`, `spend_proof.h` | The spend as gates and glue equations, at the sizes of Assumption P, with a direct checker |
| `key_proof.h`, `payment.h` | The approval proof, and the slot of a payment (Part 8) |
| `final_*.h` | The final proof (Part 9) |
| `ledger.h` | Notes, trees, anchors, transactions, the rules outside the proofs, a wallet and a device |
| `log.h`, `block.h` | Logs and their bytes, the verifier, Merge, Cut, Seal, and the validator of a block |

## Tests

- `spend_test` compares the spend's constraints with the direct checker in both directions, on altered witnesses and on every single flipped bit. It also spoils the bits in one place, fits the rest, and counts the equations that alone refuse bits that spell no witness, taking the turns of a loop as one: 238 of 246. Of the other eight, three guard against a cycle of hashes, two define a product that can only tighten a test, and three fix the two spare bytes of a free word. `ledger_test` tries second spends and finds the age at which notes freeze.
- `payment_test` and `merge_test` compare the equations of each kind of slot with Check, on altered calls, wide rows and messages, with the digests made to fit. They also flip bits in logs and bodies, run the honest provers on false inputs, try all cuts of a merge of eight payments, validate blocks, and run into the caps. `payment_test` also alters one symbol of a hashed string and lets links and digests follow, writes out a leaf's query and (V0) in plain form, and tries provers that do not grind. `key_test` runs the approval prover on false inputs.
- `final_test` makes proofs with every parameter set of Part 9, and alters proofs, bodies and statements.
- `forgery_test` builds forgeries that break one test each. A lying merger carries a false slot past the checks before each of (1) to (6), and the result must fail that check alone. It must fail again in a parent's slot and under a final proof, also when a wide row or a selector is solved for. Other forgeries alter one capacity, tag, tail, link, row or step between anchors and make the rest fit, break one native rule, or lie in one message of a final proof.
- `mutants.py` switches off the tests and equations listed in `mutants.txt`, one at a time, and names the test that notices. Of 245, four go unnoticed: the refusals of $\theta$, of $\zeta$ and of a zero product, which chance alone can reach, and the bound on a prover's search for a nonce. Three are noticed only because honest proofs then fail.
- `reference.py` is a second verifier, in plain formulas and without the shortcuts of the first. It repeats the queries and native rules of Part 6, the native values of slots over nodes and of void slots, and Check for all five types of merge. It takes the native values of slots over payments from the first verifier.

`bench.out` and `bench_unsized.out` give sizes and times on one core of a Xeon Platinum 8488C. Grinding is timed as it falls, and means are over all proofs made.

## Choices within the specification

- A payment's entry in a log is a type byte, the transaction and twelve digests. A log starts with the 4-byte height of its top's anchor, and a block with the number of tops.
- A body leaves out the subroots that its paths reach.
- The verifier refuses a leaf whose challenges are not valid, so equation P7 is not laid.
- In the final proof, a long message goes into a round of its own before a round that grinds, so that a try costs one compression. Step 3 refuses if a product of challenges is 0.
- A block has at most eight tops, and their slots, declared or in the variant shown, number at most $2^{14}$.
- The two seats of a shared account must take different places in its list of keys. The device takes the account from the request: there is no enrolment and no tag.

## Limits

The tests are on random and planted inputs, and prove nothing about the equations. Issuance, the transparent pool and delivery of notes are placeholders, a payment has one group of at most three actions, and there are no chain reorganizations or rules for relays. A final proof over the one-slot type fails with probability $2^{-64}$, as its set has no nonce at $\zeta$. Logs are walked by recursion, so `run.sh` raises the stack limit. The tests and benchmarks draw keys and provers' seeds from a Mersenne Twister with a fixed seed; merges and final proofs take no randomness and hide nothing. Nothing runs in constant time.
