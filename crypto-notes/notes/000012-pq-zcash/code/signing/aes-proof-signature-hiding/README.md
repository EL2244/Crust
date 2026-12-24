# The AES-256 proof signature: a second implementation and quantum bounds

This code goes with [the supplement on hidden keys and quantum proofs](../../../notes/signing/aes-proof-signature-hiding.md). Run each script in its own folder. Its output is stored beside it as `NAME.out`.

## second-implementation/

`signer.cpp` is a second signer and verifier for suite C, written from the byte specification in section S1. It covers all eight formats, including the hidden-key relations P5 and P4. It leaves out the device rules (part 7) and the outer bytes (part 9). It is not constant time, and is for test keys only.

`run.sh` compares its bytes and verdicts with those of [the reference code](../../shared/aes-signer/), using `compare.py`, and then tries altered signatures and false witnesses. It needs g++, x86 carry-less multiplication, OpenSSL and the Python package blake3.

```
bash ../../../shared/aes-signer/build.sh c
bash run.sh
```

In `run.out`, a line that starts with `vec` describes one test vector, and `calls A B` gives the hash calls to sign and verify that one signature. The first count varies widely with the luck of the nonce searches. The means are on the lines that start with `honest`. This code recomputes `gid` for every signature, so it verifies with one call more than the reference, whose means are the ones in the supplement's table.

`errors.py` computes each set's round errors, expected tries and probability of refusal, by exact counting. Its figures in bits are for an ideal hash. `calls.py` counts the hash calls of a verifier with a separate path for each column, and evaluates the oracle terms of Theorem 7(a) and the terms of Theorem 7(b). `times.sh` times the reference code in each format.

## quantum/

- `oracle_terms.py` evaluates the oracle terms and constants of Theorems 5 and 6, for an ideal hash, and the key term, from the counts of `inverter_cost.py`. It also prints the inverter's memory, and the key term at a finer price for key search and with a random polynomial for the inverter's oracle.
- `inverter_cost.py` builds the two circuits by which the inverter of Theorem 5 answers a query, runs them on basis states, and counts their gates and depth, for suites C and P. It takes about half a minute.
- `cell_bounds.py` checks numerically the bounds on one cell of the compressed oracle that Lemma S2.2 uses. It needs numpy.
- `wide_profile.py` estimates the size of a signature with round error 2^-256.
