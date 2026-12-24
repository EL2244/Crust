# Code for ML-DSA inside the recursive proof

These programs go with [the page on ML-DSA-87 inside the proof](../../../notes/signing/stock-mldsa-proof.md) and [its companion](../../../notes/signing/stock-signer-row-lemmas.md).

## `figures.py`

It computes, with the standard library alone:

- the size of a reply and the number of Keccak-f permutations in the circuit, for the three sets of FIPS 204;
- the probability that a signature or a key passes the circuit's caps on sampling, in exact arithmetic, with SHAKE's output taken as uniform;
- the device's time and the time from approval to proof, at the device's mean work and in its tail. Form X's cycles are read from `device/run.out` and the proving times from `cycle/times.out`. The hash signer's cycles are those of [its own run](../recursive-hash-signer/).

## `device/`: the firmware of forms X and Y

`form.c` derives the keys, the salt and the leaf word as in Section 1 of the page, and signs with [our small ML-DSA](../../shared/mldsa-signer/). It links into [the wallet shell](../../shared/device-shell/), in 16 kB of RAM, or into `frame.c` alone. `host.py` is the host's side: the same derivations, the expected reply and the check of a reply against a leaf word.

The page leaves some constants open. Here the tags kx, ky and kz are 1090, 1091 and 1092, the alg that these derivations read is 2 in form X and 3 in form Y, and KMAC256 has the customization `pq ml` for $\xi$ and ck and `pq ml r` for rnd.

There are three levels of checks. The first verifies the signature, repeats the accepted attempt and compares. The second makes the hash signer's checks: two whole passes from the seed and a known-answer test. The third adds verification to those. A key that is made with no record of its enrollment is derived twice, and signs and verifies the word 0.

- `python3 run.py` compares replies byte for byte with `host.py`, verifies them with OpenSSL, and prints cycles and memory (`run.out`).
- `python3 faults_run.py` plants bugs in key derivation, skips instructions outside IT blocks once or at every execution, and flips or fixes bits (`faults_run.out`; about an hour on four cores).
- `python3 circuit_run.py` hands the firmware's replies to the circuit `ml` below, which computes the key digest with its own code (`circuit_run.out`).

## `cycle/`: the recursion with ML-DSA-87

`cycle/` builds the registry ST on [the recursive design's prover](../../shared/recursive-proof/), in forms Y and X, for the 81 kB and the 128 kB variant. The region's constraints are those of [the companion page's code](../stock-signer-row-lemmas/) and of `shared/signature-rows/mldsa`, compiled against this prover through the small crates `rows` and `mldsa`. The signer is the `fips204` crate. The test ledger's device has a fixed seed, reads alg as 1 and the firmware digest as zero, and does not check its signature. The code that fills the witness of `ml` needs AVX-512.

The relations of `null`, `sgx` and `rl` are the base's, as exported from Lean, with three changes made by `lay` in `src/lib.rs`. The signature rows are dropped. The word that they opened is tied to the output of a child `ml`. And the two words of a seat change places, so that the check reads the leaf word. A seat's first word is 0. The scheme's number inside the account key stays the base's 1, here and in the wallet shell. Lean's mechanical checks do not cover ST.

Run `sh run.sh chain` first, and then the other two modes.

| Mode | What it does | Output |
|-|-|-|
| `chain` | Lays out the 17 circuits, counts their blocks, and runs the base's test chain with real proofs: single and shared accounts, merges, cuts, caches and a wide merge | `chain.out` |
| `faults` | Tries proofs of `ml` for other statements, proofs forced on tables that fail the region, the standard's bounds or the glue, and a prover that moves an error between the two folded values | `faults.out` |
| `times` | Times the host's steps with the hash signer and with both forms, on one core | `times.out` |

`python3 shapes.py` prints the bits of each round for the four shapes of `ml`. The times in `times.out` are the fastest runs on one core of a Xeon Platinum 8488C, with AVX-512 and GFNI.
