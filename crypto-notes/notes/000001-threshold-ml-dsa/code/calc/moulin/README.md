# Calculations for Moulin

Every script in this folder works out one group of Moulin's figures. Run them from this folder with `python3 NAME.py`; the expected output of each is in `NAME.out`. Most of the scripts also run a control or a planted fault that must fail.

| Script | Output |
|-|-|
| params.py | the 46 conditions on the parameter sets, the thresholds of $`E`$, the widths and windows, and the pass rate of the test alone |
| proof_bounds.py | the constants and sums in the proofs of the signing layer and of unaided Moulin |
| hermite.py | the variance of the nonce and the Hermite coefficients of an entry, before and after the mix |
| keys.py | the probabilities that a key passes the key test and the range test |
| key_sets.py | the conditions on all six parameter sets, and the sums in the proof for key sets 0 to 3 |
| key_test_prices.py | the cost of making failures of the tests on the key rarer (runs for a few minutes) |
| least_squares.py | the number of cloned runs under fresh dithers from which least squares recovers the key (runs for a few minutes) |
| solver_draws.py | the bits drawn in Lean by the solvers in the theorem on the preprocessing mechanism |
| rates.py | the probability that an attempt produces a signature, and hint counts with and without offsets, checked by an unmodified verifier (runs for a few minutes) |
| rates_long.py | the same probabilities over 512 keys per cell (run with --long; output in _rates_long.txt) |
| params_lopsided.py | the six conditions on the two parameter sets of the lopsided key |
| counts.py | the signs, multiplications and openings per attempt, per batch and per key |
| costs.py | bytes and rounds of unaided Moulin at six sizes, for short-lived signer sets, parallel attempts, the lopsided key and narrower dithers |
| engine_figures.py, engine_layouts.py, engine_layout_rules.py | the conditions and layouts of the preprocessing mechanism, and the rules L1 to L5 on these layouts |
| engine_draws.py | the constants of the finite sampler and of the lanes' hints in the proof of the preprocessing mechanism |
| engines.py | estimates, from cited figures, of the cost of an attempt on other preprocessing mechanisms |
| engine_modules.py | the conditions, identities and byte counts of the preprocessing mechanism over modules of degree 256 |
| modules_bytes.py | the fields, orders and byte counts of the preprocessing mechanism over modules |
| secrecy.py | the norms of preimages that produce signatures or that a uniform key lacks, and a small example on stored shares |
| majority-*.py | the figures for majority Moulin and helped Moulin |
| batch_waits.py | the fraction of signatures that wait for the next batch, with one batch at a time or with a spare batch |
| failed-sets.py | the bounds on failed signer sets of majority Moulin, also with honest silences, beside plays that reach or approach them |
| lighter-layer.py | signs, widths, tables, pass rates and factors of the lighter layer |
| quorum-sizes.py | traffic and memory of the coordinator of Moulin on a quorum among 128 parties, and wraps in key generation; it reads the reference programs under machine/ |
| quorum-terms.py, quorum-adaptive-terms.py, sponge-terms.py | the error terms of the bounds for Moulin on a quorum and chained Moulin, besides the advantages, and counts of the solvers' work |
| engine_floods.py, engine_wrap.py | what floods in place of narrow masks would ask of the preprocessing mechanism, and what a batch shows once the numbers of its samples wrap |
| block.py | the layout, conditions and bytes of one block per session on the ring of 164 bits |
| rejection_numbers.py, false_value.py | the numbers of the rejection theorem on the nonce, and the figures of the proof on a false value |
| restarts.py | failed key generations and refused words of unaided Moulin |
| three_rounds.py | the sets, pass rates, layouts, bytes and terms of unaided Moulin in three rounds |
| sealed-rates.py | the chance that a sealed attempt with one number signs |
| sealed-helpers.py | the bytes of sealed attempts with one number on outside helpers |
| lines_profiles.py | the weights, signs, variances and bounds of the two profiles of signs on lines |
| lines_rates.py | the probability that an attempt on a block of lines produces a signature |
