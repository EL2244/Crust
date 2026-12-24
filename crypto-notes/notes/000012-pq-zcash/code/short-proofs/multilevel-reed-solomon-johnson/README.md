# Beyond the Johnson radius by naming the response

These programs test the protocol and lemmas of [the page of this name](../../../notes/short-proofs/multilevel-reed-solomon-johnson.md) at toy size. Its prices come from [the main page's cost model](../multilevel-reed-solomon-rows/prices).

They need g++ and Python 3. `bash run.sh [NAME ...]` builds and runs them, and writes each output to `NAME.out`.

| Program | What it does |
| --- | --- |
| `named_tower.cpp` | Runs an interactive tower of named levels (Theorem 6) over small binary fields, with honest and cheating provers and an extractor. It also tests deferred products and, by comparing ranks, the masks that hide the response (Propositions 1(iii) and 2 of the main page). |
| `side_oracle.cpp` | Runs the same tower with a long name in an oracle of its own (Proposition 3), and tests the hash that works column by column. Forms `ov4` and `ov5` hash the name, and `ov1` hashes the response again. In `ov2` and `ov3` the oracle holds the response itself. |
| `naming_lemmas.cpp` | Tests Lemmas 2, 5, 6 and 7 over small prime fields, and shows that a name must come before the claim's challenge. |
| `binary_fields.py` | Tests Lemmas 5 and 7 over GF(8). Its last line tests uniqueness of the fractions over GF(16), on $k+e+r$ points, which here is one fewer than the $k+2r$ that make it automatic. Sets with `l` = 0 have one solution up to scalars, as Fact 4 needs. Those with `l` = 1 can have more, and multipliers that make such a set consistent are counted as bad in Fact 4. |
| `live_responses.cpp` | Evaluates Lemma 2's bound on the expected number of live responses, beside the list bounds, at twelve priced levels. It uses floating point, and sums the terms of type $\nu\le400$. For larger types it estimates the largest term on a grid, and prints it apart from the sum. |
| `hash_weights.py` | Runs the verifier's step for the hash (Section 5) over GF(2^16), compares it with the definition, and counts products. |

## Reading the outputs

The towers print sampled rates, each followed by its bound in parentheses. `acc` is the rate of acceptance, whose bound concerns false claims. `valid0` is the rate at which level 0 hands down a valid table that yields no witness. `fail` is the rate at which the last table is valid and extraction fails, and `clean-fail` leaves out the runs in which a lucky query or claim explains that. Each line has 300 or 500 runs, so a single event can put it above a small bound.

The page's figure of 71 to 79% is `valid0` in the lines `CONTROL names removed` of `named_tower.out` and `CONTROL second name and points removed` of `side_oracle.out`. The lines `name tau` of `naming_lemmas.out` are a different experiment, in which each of six planted tables meets a random claim with probability 1/31.

Some runs break a hypothesis on purpose. These are the lines marked `CONTROL`, `control` or `forced`, and those with part of the name removed or with the name sent after the challenge.
