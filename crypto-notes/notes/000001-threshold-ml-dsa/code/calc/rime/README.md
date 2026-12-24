# Rime's calculations

The scripts here fit Rime's parameter sets and price them. Each [piece](../../../terms.md#piece), a short summand of the key, is sampled as FIPS 204 specifies. For a given ML-DSA parameter set and a given T of N, the fit selects four quantities:

- V, the width of the nonce;
- M = exp(L/Z), the rejection constant;
- the constants of the key check (nom, nu, off);
- K, the count of parallel attempts, where an attempt means one nonce used with one challenge.

The fit caps Lambda, the cost of rejection measured in Renyi divergence, at its budget, and holds down the probability that an honest session fails. A second set of scripts runs honest attempts end to end and verifies the resulting signatures with an ML-DSA verifier that has not been modified. The parameter sets are the ones defined in [the specification](../../../specs/rime.md), and [the proofs](../../../proofs/rime.md) present the argument.

## Fitting a parameter set

1. The starting value of nom is tau times the mean Gram energy of a share. From there nom is raised until almost no keys fail the second test of the key check. The budget for a given nu is the 98.7th percentile, taken over fresh keys, of the maximum that the statistic reaches among the shares of one key.
2. At a given hidden width, c, the rate at which an accepted attempt combines, is looked up on the measured curve and lowered by 0.005. L is the least value for which Lambda, at order 4,096 and with Q_s = 2^64, does not exceed 1,640. This gives exp(Lambda/a) < 2^0.58.
3. The output of the fit is whichever parameter set needs the fewest attempts per signature (M^T / c). In the masked form, K is set to the smallest number of parallel attempts at which a session fails with probability 2^-8 or less. When accept bits come first, K is twice the mean number of attempts. K is no smaller than T + 1; the proof is conditional on that.
4. A second measurement of the pass rate is taken on fresh keys.

## Scripts

| Script | What it prints |
|-|-|
| rows.py | each parameter set priced again from its line: M, Lambda, b0, b_max, the costs of Lemma 8, the worst cost of a release over its mean, and the bytes and rounds of both forms |
| fit.py | one parameter set fitted from scratch (--all: every one, as _rows.json and _rows_large.json were made from _jobs.json and _jobs_large.json) |
| keys.py | for each parameter set, how many fresh keys pass the key check |
| runs.py | honest attempts end to end, checked with the ML-DSA verifier of the cryptography package (--all: _runs.json) |
| curves.py | the chance that hints fit, against the hidden width, after the coordinator's steering (--write: _curves.json) |
| smoothing.py | the bound of Lemma 3 on the mean smoothing sum, at the widths of each parameter set |
| controls.py | controls: Lambda of three parameter sets with Gaussian pieces against their stated values, the smoothing sum, float and exact key checks |
| control_stops.py | for the controls and honest runs in Lean: the key check on one draw for all pieces and on independent draws, and the expected failures of the identity signer and of decapsulation on the values of a run and on all inputs |
| long_keys.py | on keys with a long t0, the rate of combining and the bound on Spread, for the open and the clear form (--all: _long_keys.txt, which _long.py reads) |
| option_keys.py | failures of the key check on the parameter sets for renewal and for one matrix (--all: _option_keys.txt) |
| bytes.py, sizes.py | the bytes and rounds of a signature at each parameter set of the crate; the bytes of key generation, recovery data and repair |
| shares.py | the squared length of a share: whole pieces, an even split, share estimates, the best linear sharing |
| hints.py, release_cost.py | at 3 of 5, hints with and without steering, and the cost of released responses (the data of two figures) |
| spoilers.py, signatures.py | sessions with spoilers, and the signatures that a session can give |
| schedules.py | the bytes and rounds of smaller sessions, and of a local signer that answers first |
| cells.py | parameter sets 1 and 2 with fewer attempts: the least bytes within a number of rounds, the two sets at equal rounds, and what lowers these figures |
| excuses.py | the rule for excuses beside its bound |
| unmasked.py | what responses without masks show of the hidden piece at 3 of 5, and the level that is left |
| batched_widths.py | the bound on stacked digits, the widths of the hinted instance and the bytes of a batched token |
| private_choice.py | attempts for one response when a signer chooses in secret among 256 challenges |
| variants.py, partial.py | more signers than the threshold, published estimates, and rejecting part of the shift, in first-order models |
| continuous_errors.py | MLWE with continuous errors from integer errors: the factor, the prices and a Renyi step at narrow widths |
| uniform_smoothing.py | the bits that a reduction from stock pieces by added noise loses, against the width of a Gaussian piece |
| stretching.py | attempts at N = T past five signers, under local tests and under one joint coin, and the pad on an opened sum (data of a figure) |
| constants.py | the figures that the proof and the specification mark as computed |
| sampler.py, sampler_tail.py | the divergence of one coefficient of Sample from the exact discrete Gaussian, and the largest pointwise ratio of the two |
| larger_groups.py | the conditions of Lemma 10, Lambda and the sampler's divergence above five parties |
| release_worst_case.py | the attempts of a masked session at 3 of 5 if each release were paid at the worst challenge |
| variant_constants.py, variant_figures.py, variant_rates.py, variant_sampler.py, options.py, grid_map.py | the constants, figures, rates and divergences of the variants, the three options on paper, and a test of the map from grid MLWE |
| open_names.py, open_rates.py | the open form: the cost of rejection, and the rates on which its names rest |
| one_round.py, shaped_rows.py, fractions_rows.py | the parameter sets, conditions and costs of the one-round, shaped and clear forms |
| aimed_check.py | published estimates: the step and mass of the aimed check, the range that false posts need, and a toy run |

## Shared modules and data

The shared modules are _mldsa.py, with the parts of FIPS 204 that steering and combining need; _steer.py, for steering done by the coordinator and the exact probability that hints fit; _keycheck.py, for shares and the key check, in both a floating-point and an exact version; _renyi.py, for Lambda and the smoothing bound; _fit.py, which performs the search; _simulate.py, which runs attempts from start to finish; _long.py, which parses _long_keys.txt; and _table.py, _sharing.py and _lattice.py. The scripts bytes.py through partial.py use these last three; _table.py loads the parameter sets from the crate, and _lattice.py gets them from it. Every other module with a leading underscore supports one form or one group of scripts.

The data files are _rows.json and _rows_large.json, listing fitted parameter sets and the rates measured for them; _rows.txt, with the same lines, one per form; _rows_halves.json and _rows_shaped.json, with the rows of the clear form on half pieces and of the shaped form; and _runs.json, _curves.json, _jobs*.json, _open_rates.json, _variant_rates.txt, _long_keys.txt and _option_keys.txt.

## Limits

Pass rates and combining rates are measured. Costs are the only thing they affect, and none of the bounds involves them. Nonces in runs.py are rounded normal variables. For N greater than 5, parameter sets are fitted with fewer keys and only for the form with accept bits first. The setting 7 of 10 violates the conditions of Lemma 10. Parameter sets for ML-DSA-44 are estimates, because an integer form of them would scale the share to the point where Z >= 2^30.
