# Rewinding by segments, parallel queries, and the numbers

Scripts for [the supplement of the same name](../../../notes/quantum-proofs/quantum-ledger-reductions-segments.md). Each NAME.out is the output of NAME.py.

## The figures

The scripts in `readings/` evaluate the ledger's bounds, and print the page's tables. The quantum ones put in ideal values for the hash, by the hash bounds Y and R of Section S3, on that section's allowances for honest work. As on the page, R's value follows Y's in parentheses. A dash means that the bound is above the target at every number of queries down to about 2^30. Run one with `python3 NAME.py`. The first and last take their formulas from [a shared library](../../shared/ledger-readings/), and [other programs](../quantum-ledger-reductions-set/honest-work/) count the honest work behind the loads.

| Script | Section | What it computes |
| --- | --- | --- |
| six_round_tables.py | S1, S3, S6 | The numbers of queries at which the bounds reach 1/2 and 2^-10, the widths needed at the fixed choices, and the figures for other loads, parallel attackers and many sessions |
| key_finders.py | S3 | The terms, times and least widths for the finders that search for a key |
| classical_dial.py | S9 | The bounds against classical attackers, from the security claim of TurboSHAKE (ePrint 2023/342), and the bytes of the three parameter sets |

## The six-round prototype

`six-round/` puts the circuits with the key and with pins under the flat ledger's six-round wallet proof, with the secret word laid out as in Section S7. `assemble.py` takes the commitment, the rounds and the records from [the flat ledger's prototype](../../systems/flat-ledger-theorems/), and the circuits and Tie from [the prototype of set W](../quantum-ledger-reductions-set/). `config.sh` sets the parameters of a type. `bash run.sh` builds and tests eight types, and `run.out` is its output, which `BLAKE2B_CHAIN=1` leaves the same: the base and the middle set, each with the key or with pins, and each with digests of 52 bytes and commitments of 57, or with digests of 59 and commitments of 60. The 32 flips of the statement that pass are in $zid$, which the proof binds only through the digest $nx$; the tests on records refuse them. It needs what those prototypes need, and takes about half an hour on four cores. [`releases.sh`](../../shared/flat-releases/) makes records of these types for the block prover, under names such as `middle-key-wide`.

## Small models

The scripts in `toys/` need NumPy and SciPy, and `bash run.sh` runs them all. Most check a lemma with explicit matrices, on random provers with a few steps. A *control* breaks the construction or a hypothesis on purpose, and prints "FAILS (wanted)" if the check notices.

| Script | What it checks or computes |
| --- | --- |
| clock_forks.py | Lemmas S1.1 to S1.3 |
| clock_detector.py | The inequality for valid words in Lemma S1.4 |
| clock_min_form.py | The operator convexity behind the first inequality of Lemma S1.4 |
| clock_circuit.py | The circuit of Lemma S1.5, against the filter that it should measure |
| layers_commutator.py | How far one layer of name queries can move a reading (Section S2) |
| layers_identity.py | The decomposition of Lemma S2.2(b) |
| layers_table.py | The table of name terms in Section S2, for names of 32, 33 and 34 bytes |
| random_function.py | The norms on one cell in Lemma Y, and the gaps of a few small programs, at sizes too small to test the lemma's bound |
| random_function_layer.py | The norms for one layer in Lemma Y |
| pins_price.py | The hash calls and bytes that pins and the key add (Section S7) |
| wide_absence.py | The absence proof of Lemma S9.1, at full width, with and without the equation that ties its two selectors |
