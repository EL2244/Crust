# Lemmas on sampling, folding, dithering and encodings: numbers and tests

These scripts go with [Lemmas on sampling, folding, dithering and randomized encodings](../../../notes/recursion/sampling-folding-encoding-lemmas.md). Run each with `python3 NAME.py` in this folder; its output is in `NAME.out`. They need numpy, mpmath and blake3, and stop with an error if a test fails.

| Script | What it does | Time |
|-|-|-|
| `ranges.py` | Tests Lemma A1: parts (a) and (b) on all inputs and bounds for $n\le 8$, and parts (c) and (d) on all values at ML-DSA's sizes, with UseHint as in FIPS 204 | Seconds |
| `sampler.py` | Tests Lemma A2 against SampleInBall, on every stream and every vector of marks for small versions, and at full size on SHAKE256 streams and on streams with many skips. Computes the probability that the sampler reads past its first block | 3 minutes |
| `packing.py` | Prints the products and linear forms in the proof of Lemma B5(b), and checks its 1,024 cases | Seconds |
| `planes.py` | Builds BLAKE3's compression function in four planes, checks Lemma B7(a) and (b) on every wire, and tests (c) | Seconds |
| `bad_keys.py` | Computes the shares of bad keys in Part C, and tests Lemma C1(a) over all keys of small rings | Seconds |
| `gadgets.py` | Runs the gadgets of Theorems D2 and D3 on all inputs and random bits at small parameters, for degree, correctness and exact distance to the simulator. Tests the steps of Corollary D4 and Lemma D5(b), and computes the sizes in Part D | 2 minutes |

For the first gadget, `gadgets.py` also prints half the largest distance between the encodings of two inputs with the same output. No simulator can do better than that.
