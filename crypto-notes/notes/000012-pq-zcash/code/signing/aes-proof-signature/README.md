# Code for the AES-256 proof signature

These programs go with [the page on the signature](../../../notes/signing/aes-proof-signature.md). The reference signer and verifier are in [shared/aes-signer](../../shared/aes-signer), and the quantum bounds are computed in [aes-proof-signature-hiding/quantum](../aes-proof-signature-hiding/quantum).

| Program | What it does |
|-|-|
| `bounds/classical.py` | Evaluates the classical bounds, for an ideal hash. |
| `bounds/quantum.py` | Evaluates the quantum figures of Section 6, and the key term of Section 8 with the wait for signatures added. It uses [the bounds for suite P](../aes-proof-signature-blake3/quantum). |
| `bounds/toy.py` | Checks Lemma 1 on all bytes, and small cases of Lemma 3(a), Lemma 4 and the rank in the proof of Theorem 2. |
| `counts/nonces.py` | Counts the nonce searches exactly: tries, the bound $n_S$, the probability of a refusal, and the expected hash calls. |
| `counts/calls.cpp` | Counts the hash calls of suite P, with first blocks cached and on a plain library, and times signing and verifying. |
| `wires/wires.cpp` | Prints the public key and the wires that the reference code computes for one key, which [Lean](../../../lean/signing/aes-proof-signature) checks against its circuit. |
| `simulator/simulator.cpp` | Runs the simulator and the extractor on the reference code of suite C (Section 5), 20 times for each parameter set. |

The simulator signs for a random public key, without a secret key, by programming the hash at the opened leaves. The verifier should accept with that programming and reject without it. The extractor is given an honest commitment with about 90% of its columns erased and half of the rest altered, and should recover the key.

The scripts run with `python3 NAME.py`. In each of `simulator`, `wires` and `counts`, use `sh run.sh`, which requires g++ and support for x86 carry-less multiplication. For `counts`, point `BLAKE3` at the directory that holds the BLAKE3 C sources. There, `sh run.sh times` prints `times.out`, whose timings come from a single core of a 2.9 GHz Ice Lake server. Every program's output is saved next to it in `NAME.out`. The keys are test keys, drawn from a generator with a fixed seed.
