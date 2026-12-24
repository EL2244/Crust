# A lattice merge that forgets its inputs

A prototype of [the forgetting merge](../../../notes/recursion/module-sis-forgetting-merge.md), in C++20 with AVX-512 kernels (IFMA, VNNI and VBMI), and the scripts for its bounds. The prototype finds the program that checks itself, merges to a given depth and tries a list of cheats.

## Running

`sh build.sh` builds everything into `bin/`. `sh run.sh` then writes the stored `.out` files, in about ten minutes on four cores, and stops if a test has another result than the one expected. `sh run.sh times` writes `merge_times.out`. Each program comes in the hashed variant (`-hashed`), where a parent proves its children's digests, and the riding variant (`-riding`), where the digests' preimages stay on chain. Times go to stderr.

| Command | What it does | Stored output |
| --- | --- | --- |
| `bin/tuned-* 61` | Honest merges with repeats, each encoded and decoded; sizes; cheats and cuts | `tuned/hashed.out`, `riding.out` |
| `bin/tuned-late-* 61` | The same with the late column of Proposition 15 | `tuned/late-*.out` |
| `bin/tuned-* 4095 many` | 4,096 honest merges, with norms, retries and encoded sizes | `tuned/many.out` |
| `bin/control-RULE-* 5 rule` | A build without one rule, and the test that breaks it | `tuned/controls.out` |
| `bin/control-ONE_CLAIM-* 5 rule` | For each claim, a cheat with the claim in place and with the claim dropped | `tuned/claims.out` |
| `bin/kernels-test` | The vector kernels against the portable ones | `kernels_test.out` |
| `python3 NAME.py` | The three scripts below | `NAME.out` |

## Files

- `tuned/` is the construction of Section C. `-DLATE` adds the late column. The headers build on one another in this order:

| File | Contents |
| --- | --- |
| `vector.h` | Vector arithmetic over K, and eight Keccak permutations at once |
| `params.h` | Parameters, switches and the layout of the columns |
| `oracle.h`, `hash_lanes.h` | SHAKE256 and BLAKE3; the lanes, triples and word equations |
| `node.h` | Bodies, records, queries, pages, digests and range bits |
| `program.h` | The gates, the sites, the closure of Lemma 7 and the numbering of the wiring |
| `weights.h` | The weights of the claims, the entry and fingerprint by their definitions, and the identifier |
| `validator.h` | The compiled validator, which computes the same entry and fingerprint |
| `verify.h`, `prover.h` | Verify and the decider; Merge, with its cheating variants |
| `codec.h` | The wire formats of a body and of the nodes |
| `merge.cpp`, `tests.h` | The runs and the tests |

- `arith.h` has the field arithmetic. `portable.h` defines the kernels on columns, and `kernels.h` has their vector forms.
- `block_sizes.py` prints the BKZ block sizes of the four Module-SIS instances and the lists of Wagner's algorithm for the two ternary ones, `bounds.py` evaluates the bound of Theorem 2 for Section F, and `completeness.py` computes the probabilities of Lemma 9, with and without the late column, and the margins after it.

## The wire formats

Except for column 0, a body transmits all commitments, y and v, and the receiver solves for the missing ones from z. A field element occupies 6 bytes. The response z, the v and the g go through rANS under a discrete Gaussian, and the Gaussian's width accompanies each vector. An active slot's copy is taken from the child's record, while an empty slot's copy has a fixed value. For a slot that was cut after the merge, the copy is not available anywhere else and must be transmitted, at 7.6 kB (riding: 7.8). Encodings of a body are not unique, and the encoding is not hashed anywhere.

The nodes are listed children first. Each has a byte that marks its active slots, its statements and its digests or preimages. An active slot has the index of its child in 4 bytes and the symbol in 18, and a cut slot has its 32 bytes.

## The controls

| Control | What is dropped | What the test obtains |
| --- | --- | --- |
| `NO_CLAIM_62` | Claim 62 | A statement without its witness, beside an all-zero child in a cut slot |
| `NO_CLAIMS_61_63` | Claims 61 and 63 | A parent of a child whose digests come from noncanonical bits. In the riding variant Verify sees the bytes of e, and still refuses e + 251 |
| `NO_PUBLIC_RANGES` | Verify's ranges | A statement with bytes above 250 |
| `SYMBOL_OUTSIDE_LINK` | The symbol in the link query | A false node as the active child of a slot that holds the dummy |
| `SYMBOL_READS_PLANES` | A symbol that depends on z alone | Two symbols for one body |
| `FREE_IDLE_ROWS` | Zeros on idle wire rows | A parent of a false node |
| `NO_PLANE_CAP` | The decider's bounds on the planes of z | An accepted node that an honest merger cannot merge |

The same cheats end each run of `tuned/`, where the full build rejects them.

`ONE_CLAIM` sets the weight of one exponent at a time to zero, covering those of claims 1 to 63 that the variant has, the wiring equations for (V2) to (V4) and one word equation. Each line of `claims.out` records the exponent and two verdicts on a cheat that breaks only that claim. The cheat is rejected while the claim is in place and accepted once it is dropped.

## Reading the output

After `verify`, `decide` and `prover`, 0 means accepted, and any other value is a mask of failed checks, listed as `Failure` in `tuned/program.h`. A test prints one such value for the altered node, and one for each of up to two merges made on top of it. Every test has an expected mask, and a line with another one ends in `UNEXPECTED`. The tests marked "must accept" are legitimate. A test reads the nodes from their encoding and derives all records again. Bodies that the wire format can express are also encoded, decoded and verified once more.

A *cut* replaces a child by its tag and fingerprint, and leaves a *cut slot*. A slot's *copy* is the parent's version of the child's challenges and own values.

## Departures from the text

With or without the late column:

- The denominator test is drawn from a 31-bit table. This raises the probability of any event in ψ by a factor of at most 1 + 2^-10.6.
- The decider uses floating-point transforms with unproved margins. The first stage of ψz runs in single precision, and again in double precision if a value is not within 1/8 of an integer.
- A round is tried at most 64 times.
- An object (a graph of nodes, as the page defines it) has one top node.
- Twelve outputs of XOR triples are also tested as bits, which gives them a row for their weights.

The identifier hashes the parameters, the matrices' seed, the sampler's table, the hash lanes, the sites and the wiring, and the entry at one fixed record, which binds the weights of claims 1 to 63. The matrices are expanded from their dimensions by SHAKE256. Long answers of the oracle are cut into streams, each a SHAKE256 of the whole query and an index, and each block of the last challenge has a stream of its own.

The payload is a toy with a 256-byte witness, which the prover draws from a fixed seed, and nothing is hidden. The code is not constant-time.
