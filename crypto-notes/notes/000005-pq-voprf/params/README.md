# Parameters

suites.json records the constants of the four suites, the parameter sets P192T, V192, V192T and B192 of [SPEC.md](../writeup/SPEC.md) (section 1) for the OPRF of [this note](../README.md). Everything else in this folder generates that file, checks it, or estimates the cost of attacks on it. The search for the constants is not trusted. check.py verifies each inequality afresh, taking only suites.json as input. For the constants of the translated Rust code, the inequalities that the security theorems use are proved in Lean.

| Files | Purpose |
|---|---|
| choice.py, search.py, model.py, gen.py | The chosen dimensions, the search over moduli and numbers of projection rows, and the derivation of integer constants |
| check.py (check.out), jl.py, sampler.py, live*.py, sim.py | The inequalities and derived bounds; the rates at which key generation, tags and requests succeed without a retry, by simulation |
| [bounds.md](bounds.md) | Error terms and estimates for each suite |
| [evidence/](evidence/README.md), recorded.json, recorded.py | Attack costs, and the figures taken from the literature with their sources |
| [primes/](primes/README.md), primes.json, prime.py | The search for the prime p of the PRF, and its certificates |
| emit_*.py, spec_tables.py, security_table.py | Generation of the constants in the Rust, the Lean, SPEC.md and bounds.md |

`./verify.sh` fails if suites.json does not pass check.py or if a generated file is out of date, namely check.out, the constants and sampler tables in code/ and in lean/Sylvanite/Spec (Par.lean, SampleTable.lean), code/core/tests/fp_vectors.in, the tables of SPEC.md and bounds.md, and the outputs of prf/costs.py, prf/published.py and mlwe/quasipoly.py in evidence/.

`./regen.sh` writes all of these again after a change to choice.py. It needs the tools of tools/setup.sh. The comment at its head names the files that it leaves to other commands. These include the outputs of the lattice estimator, which need Sage; check.py reads mlwe/levels.out, so after a change of the Module-LWE instances run gen.py, then mlwe/levels.py, then `./regen.sh keep` ([evidence/](evidence/README.md)). The suites of choice.py come from `python3 search.py P192T=9:15:31 V192=7:3:48 V192T=7:3:48 B192=7:3:48`. Each argument gives the module rank, the largest loss factor allowed in the reductions and the bits of the modulus. The Python packages are those of [requirements.txt](../requirements.txt), shared with the reference implementation in ref/.
