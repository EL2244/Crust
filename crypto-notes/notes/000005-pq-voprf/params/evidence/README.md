# Estimation scripts

The scripts in this directory produce the estimated costs and sizes that the paper quotes in its section on assumptions and parameters and in its appendix. ../check.py prints the table of Module-LWE costs (../check.out) from mlwe/levels.out. writeup/facts.py reads the paper's figures from the outputs, which are stored next to their scripts. Costs are expressed in log2.

| File | Output | Requirements |
|---|---|---|
| mlwe/run_estimator.py | Costs from the lattice estimator in 22 cost models, for the suites, ML-KEM and ML-DSA (estimator.out) | Sage, [the estimator](https://github.com/malb/lattice-estimator) at commit 53da598 |
| mlwe/levels.py | The estimator's costs for the table of Module-LWE costs | the same |
| mlwe/sieve.py | The estimator's lines for the cost of a sieve, which the scripts of the published attacks read | the same |
| mlwe/quasipoly.py | Hypotheses and bounds of the quasi-polynomial quantum algorithm for Module-LWE that the paper discusses | Python |
| mlwe/dual_*.py, provable_dual.py, module_bkz.py | Published dual and module-lattice attacks on the four suites ([mlwe/README.md](mlwe/README.md)) | NumPy, SciPy, mpmath |
| prf/published.py | Costs of the published attacks on the PRF, for the primes in prf/field.json | SymPy |
| prf/costs.py | Costs of key recovery for the power-residue PRF, and the least of them at a number of queries | Python |
| prf/divisor_toy.py | The gain from the small factors of g, measured on an 81-bit prime | SymPy |
| prf/involution_toy.c | Key recovery from triples of points (involutions), measured on primes near 2^52 and 2^59; the command is in its first comment | C compiler |
| prf/consts.py | A check of p, l, g and t as printed in SPEC.md; run from the root of the note | SymPy |
| sizes/short_t.py | A prime of no special form and a short t above it, found by BKZ (t64.json, t256.json) | fpylll, gmpy2, cypari2 |
| sizes/ranks.py | The estimator's core-SVP costs by rank for the moduli of unstructured.py | Sage, the estimator |
| sizes/unstructured.py | Request sizes with that prime; checks that each t lies above it | SciPy, SymPy |
| sizes/slots.py | Request sizes with 80 slots | as ../check.py |
