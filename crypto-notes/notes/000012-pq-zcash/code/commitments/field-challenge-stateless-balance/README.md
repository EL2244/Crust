# Code for the field-challenge lattice proof

These programs support [the page on stateless balance with a lattice proof](../../../notes/commitments/field-challenge-stateless-balance.md). The output of each program that prints results is stored beside it, in a file ending in `.out`. They need gcc, NumPy, SciPy, SymPy and python-flint. Run `sh build.sh` first, to compile `integer_core.c`, and then run a program by its name, as in `python3 certify.py`.

## Parameters (Section F)

- `sets.py` lists the seven parameter sets.
- `certify.py` evaluates the constants of the lemmas and theorems, and their side conditions, in ball arithmetic, and rounds each figure to the safe side.
- `limits.py` finds the numbers of queries and adverts at which the bounds reach 1/2, evaluates the terms for the KEM and for a setup whose seed the attacker picks, and adds up the bytes that the finisher reads.
- `parameters.py` computes the same constants in floating point. It also computes sizes as entropies, counts the hash calls of a verifier, simulates pass rates, and prints the BKZ block size of the Module-LWE instance and of its neighbors, by the core-SVP estimate in `../../shared/lattice_size.py`.
- `search.py` searches locally for a set with the fewest bytes. `sh search.sh` finds the two sets with hidden assets and three sets with a binomial secret. Its starting points, norm margins and targets are fitted to the sets without hidden assets. They only steer the search, since each set found is then evaluated by the formulas of `parameters.py`.
- `primes.py` checks, by Lucas certificates, that the modulus and the characteristics of the fields are prime.

## The prototype (Sections B, C and D)

The prototype runs all seven sets, with ties, digits and hidden assets where the set has them.

- `integer_core.c` has a ChaCha20 stream, the exact discrete Gaussian sampler of [Canonne, Kamath and Steinke](https://arxiv.org/abs/2004.00010), ring products, and the Klein kernel with 256-bit weights. `core.py` binds it and defines the hashing.
- `kernel.py` computes the kernel's tables in ball arithmetic and makes the exact rejection test. `kernel_error.py` bounds the kernel's error, and `check_core.py` tests the core, the fields and the kernel's masses.
- `field.py` has the field of words, `proof.py` the rows, the prover and the verifier, and `coder.py` the encodings.
- `scheme.py` has the public algorithms and the verifier of a close, and `party.py` the advert, the first flow, the answer and the finisher. Each rule that we test has a switch.
- `closes.py` runs honest and altered closes, and reports passes and bytes. `python3 closes.py time` times an answer and a verification, and `closes_times.out` holds three such runs on the machine named there.

The KEM and the early proof are ideal tables. Seeds and values come from fixed labels, so that runs repeat. SHAKE with distinct tags serves as the oracle, the PRF and the generator, the setup is expanded from a seed, and ChaCha20 expands the keys of randomness. Bodies and proofs are byte strings, while adverts, posts and closes are passed as parsed objects. The code is not constant-time.

## Attacks on our scheme with a rule left out (Section E)

- `rules.py` prints how often each attack of `attacks_on_hiding.py` and `attacks_on_balance.py` wins without its rule and with it. Tests that read no proof leave the proof field empty. Attacks with a zero key hand the verifier parsed proofs, so that the range checks are tested apart from the encoding. The attack on a digest that is not recomputed needs $d=128$, so it runs class 3 with the list rows of class 8.
- `checks.py` cuts the checks of the verifier and of the ideal early proof, and the refusals of a party, from the source, one at a time. For each it builds a forgery or a bad request, which must be accepted without the check and refused with it. Malformed closes are judged by the shape checks alone.
- `leaks.py` measures the rejection constant on an oversized roster. It also estimates the secret by regression when the prover computes $h(y)$ with the posted $u/D$ in place of $\hat{t}/q$ and takes $h(z)=h(y)+m\kappa'\psi$.
