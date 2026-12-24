# Code for blind logs

These programs go with [Blind logs: extraction at any depth without seeing the tree](../../../notes/recursion/blind-log-rewinding.md). They evaluate its bounds, test the layout of its merge proof, model the ledger's rules, run the extractor on toy proofs, and time a prototype.

Run a script in `bits/` or `models/` with `python3 NAME.py` in its folder (the models need numpy). Run `python3 edits.py` in `frame/`, and each of the other folders with `sh run.sh`. The stored output is in `NAME.out`.

## Bounds and sizes

The bits are for classical attackers and ideal oracles, with the final proof's error as in Section 2 of the page.

| Script | What it computes |
|-|-|
| `bits/unit_directions.py` | The bits that Theorem 1 gives, by grinding bits, labels, cap per block and width of hash values |
| `bits/uniform_directions.py` | The same for Proposition 1 and Theorem 2 |
| `bits/ledger_settings.py` | The same for supply integrity, a registrar with 2^16 places, blocks as ticks and cohorts of one |
| `bits/node_sizes.py` | Hash calls, bytes and round errors of each type of merge proof, by grid width J, and the final proof of Proposition 3 |
| `bits/side_terms.py` | Challenges reduced from short strings or expanded from seeds, the reach of lists that admit cohorts of one, the room in the types of Section 9, and the collision bound behind the work factor |
| `bits/ledger_bytes.py` | The estimates of Section 9: a block's final proof, with its parameter sets and their errors, bytes per payment, facts and the growth of the log (two minutes) |
| `bits/ladder_comparison.py` | The bound for merging with no cap on depth, at 62- and 64-byte digests, by [`ladder_bits.py`](../uncapped-merge-ladder/ladder_bits.py) |

In `unit_directions.out` and `uniform_directions.out`, the lines for b = 26 and 2^14 steps a block give our side of the comparison with merging that has no cap on depth. The last lines of `uniform_directions.out` vary L and delta in Theorem 2.

At J = 22, `node_sizes.py` counts 1,381 hash calls for Check. The prototype makes 1,403: it counts the predicate's 16 calls and one for the pointers, and its messages take five more.

## The frame

`frame/` builds one slot of Section 5 at full size, with J = 27. `rows.py` has the fields, Keccak and the gates. In `frame.py`, `fixed` evaluates the part of the equations that the parent's type fixes, and `forms` computes the weights on gates from a child's log row alone. `invalid` parses the matrix and runs Check and the predicate directly. The coefficients that a child's challenges fix are drawn at random, and a passing body is solved for.

`edits.py` puts three entries in the same frame: a two-slot child, a one-slot child with longer rows, salted posts and trees of other depths, and the empty entry. It runs the 3 honest slots, 232 edits and 6 controls, in about 35 core-minutes. Each line lists the equations that fail and why the matrix is invalid, if it is. Only the controls, which leave out one equation, are marked UNSOUND.

## Models

The models use idealized proofs.

| Script | What it models |
|-|-|
| `models/log_rules.py`, `labels.py`, `facts.py` | The rules for logs, blocks and registered facts, under floods, clones, withheld ticks, pruning and reorganizations |
| `models/traffic.py` | The clock's load, log bytes and waits, by payment rate, mergers and facts. The common clock ticks once per second, while a merger with its own ticks is assumed to finish a whole tree in one second, every 15 seconds |
| `models/blocks_as_ticks.py`, `blocks_capped.py` | Minutes per step when blocks are the ticks, without and with a cap on successor classes |
| `models/line_read.py`, `erasure_constant.py` | A read at one site under false votes, and the probability that false votes swamp one line. Both cap the total number of votes |

## Toy extractors

`extractor/` runs the extractor and the collision finder on the cases of `cases.txt`, to depth 128 for the extractor and 64 for the finder. Its proofs have two rounds, prime fields and ideal binding. It caps a line's voting draws rather than its values, so it compares its failures with the bound in Lemma 4 of [merging and cutting proofs](../../../notes/recursion/merging-cutting-proofs.md).

`construction/` is a toy of the construction with real Merkle trees and an extractor, but no finder. It has four rounds, and its columns, gates and final proof are ideal. It has five modes.

- `honest` and `shared` extract from honest chains of merges, the second from two chains that share ticks.
- `rules` attacks our own format, with each rule first deleted and then in force. The exception is `free`, which tests completeness: without the rule, a rival successor gets an honest proof refused.
- `fuzz` and `walk` run random combinations of a fixed set of cheats, such as false ports, altered rows and late pointers. They find no forgery with all rules in force. As controls, both find forgeries when `export` is deleted, and `walk` finds a few when `pad` is. It finds none when `ptr` or `adm` is deleted, since those forgeries need a lucky challenge.

| Rule | What it says |
|-|-|
| `pad` | A child list is padded by repeats (Definition 2) |
| `adm` | The child list stands in the class of round 1 (Definition 2) |
| `ptr`, `range` | The pointer is sent in round 1, and has the width of its table (Definition 1) |
| `tie` | All paths of a body are at one place (Definition 3) |
| `export` | A step passes up the roots used beneath it (Corollary 2) |
| `seal` | A sealed list is unsealed by the block that logs it (Section 4.3) |
| `free` | A class may have any number of successors (rule 4 of Section 9) |

Two tests use tiny fields, so that lucky challenges show up. A false slot passes with probability about 3/|K|. Over 2^7 elements that predicts 281 acceptances in 12,000 runs, and `shared` has 277. Over 2^10 elements it predicts 4.4 in 1,500, and with their rules in force `ptr` and `adm` have 5 each. Without those rules the counts are 76 and 75.

## The prototype

`node/` has a clock, a validator and a two-slot merge proof, which checks two proofs of its own type without naming their places in the log. It needs AVX-512 with GFNI and VBMI2, and uses `code/shared/tower-kernels`. Counts go to stdout and times to stderr, and `times.out` holds the times of one run at each width. `run.sh` runs J = 22 with 24 grinding bits, and J = 27 with 16.

It is a plain merge proof as in Section 5, with a layout of its own: linear gates switch families of fixed weights, the predicate and local data are inside Check, there is one chain of ticks, and challenges are expanded from seeds. It has no final proof, caps, rule on when a class may be logged, forks or extractor. It hides nothing, since its mask comes from a test generator, and it is not constant time. Its leaf relation is a placeholder, which shares a pad with the predicate and states nothing.

The first run also tests the validator on flipped bits in a body and in the log, on other cohorts, on bodies of other lengths and on cohorts outside the log. Provers take the log rows and tables from the clock, without recomputing them, and the 4-byte nonce can run out at 30 grinding bits.
