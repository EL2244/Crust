# Counts and toys for the twins of a proof cycle

These programs produce the figures in [Measuring, testing and extending the twins of a hash-based proof cycle](../../../notes/recursion/proof-cycle-twins-census.md). They need Python 3 with numpy. Run each from its own folder; its saved output is the `.out` file of the same name.

## Counts

| Program | What it computes |
|---|---|
| `sizes.py` | Round errors, the queries needed to check one proof, the constants of the extraction bound, with fixed circuits and with circuits chosen late, and the sizes of twin proofs. It reads the counts in `census.out`. |
| `light_gates.py` | The pairs, bytes and blocks of the proof hashes in each of the sixteen circuits, from the hash format alone |
| `census.py DIR` | The census of the sixteen circuits, from the matrices in the files `DIR/c.ID` that `sh circuits.sh seeded DIR` in [the recursive prover's folder](../../shared/recursive-proof/) writes. It finds the blocks that compute a hash, solves short equations for their control words, counters, padding and chaining values, and follows each hash from its first block to its last. It counts pairs, bytes, spare words and free rows, and compares the light gates with `light_gates.py`. It runs for about two minutes. |
| `sh twin_files.sh DIR` | Makes twins of the circuit files, and runs on them the mechanical checks that [the Lean theorems on circuit files](../../../lean/recursion/proof-cycle-twins/) assume, as compiled code. It then plants seven faults in the twins, and lists the parts of the checks that fail. It needs Rust and Lean, about an hour and 22 GB of memory. |
| `call_lengths.py` | The input lengths of leaves, caps, headers and fold steps, and the blocks that the signed branch takes |
| `checks/counts.py` | Steps, queries and look-ups for each shape, the maximum in Lemma 2, and the bad challenges of Lemma 1 over a field of 16 elements |

## Toys

A *failure* is a proof that is not rejected and yet is false, cannot be extracted, or has beneath it a child or a pair that entered the log too late. The toys look for one that comes without any of the four events B1 to B4. They use an ideal oracle with classical queries, and test the order of hashing and the list of events. The constant `TAU` or `tau` is the public target of the simulation trapdoor, and hitting it is event B4.

| Toy | What it models | Commands |
|---|---|---|
| `abstract/` | "Short digests" on the page: hashed and committed twins, the game on the log, light gates and simulated proofs, on an abstract proof with up to two tables under a cap. B3 is taken at records. | `sh run.sh` |
| `checks/programmed-oracle/` | All four twins with two history formats, against an attacker who programs the oracle | `python3 plans.py 10`, `python3 last_step.py` |
| `checks/call-orders/` | "Query orders" on the page: the game and hashed and committed twins, over many orders of the queries | `python3 walks.py 12000 1500`, `python3 all_orders.py`, `python3 cases.py` |
| `recursion/` | A full hashed twin whose circuits really verify one another: honest chains and doublings, caps of random digests, and a fold that omits its children's last states | `python3 tests.py`, then `TP=524287 python3 tests.py st` for the last four lines of `tests.out` |
| `checks/blank_digests.py` | Whether filling in a simulator's blank leaves changes what the extractor reads for other proofs | `python3 blank_digests.py` |
| `checks/matrices_after_coins.py` | A false table that passes when the matrices are chosen after the challenges, unless the key hashes them and is passed to the child | `python3 matrices_after_coins.py` |

`TP` sets the prime in `recursion/`, and `TA` sets the number of leaves that fix a table in `abstract/`. In `abstract/run.sh`, the flag `com` selects the game in place of the hashed twin, and `nofold` has circuits check their children's claims directly. The flags `nocol` and `free` are controls, which stop counting collisions of the hashes left in the circuits, and B1 at blank leaves. Both leave some failures unexplained, as they should.

In `abstract/`, an attacker whose own program cannot finish a proof submits nothing. `stops.out` shows where this ends runs of the game with simulated proofs. Three attacks on records do not apply to the game on the log, so their rows in `hostile_game.out` are zero.

## Mutants

A mutant weakens the scheme in one place, or drops one case from the events. Our attackers break all but four:

- `fnoacc` in `abstract/`, where the fold does not absorb a child's accumulator. It does absorb the child's evaluation point, which depends on the accumulator's digest.
- `freekey` in `abstract/`, where a child may use another registry key. The toy has one set of matrices for all keys. In `checks/matrices_after_coins.py`, with circuits arriving late, such a child passes with a false table.
- `skipfit` in `checks/programmed-oracle/`, which does not test the record of a proof that was already visited; the first visit has shown that proof to be good.
- `B3b` in `checks/call-orders/`, which drops the second case of B3, a new query by the verifier that passes its test. That case bounds the verifier's new queries (Lemma 4 of [the main page](../../../notes/recursion/proof-cycle-twins.md)), which this toy does not score. Dropping both cases leaves more failures uncounted than dropping only the first (`all_orders.out`).

In `checks/call-orders/`, two more mutants survive the random search of `walks.py`, and are broken by cases built for them in `cases.py`. In `hdname`, B1 overlooks the header that a proof's first step names. In `markstate`, the verifier's mark is the last state alone, without the id and rank.
