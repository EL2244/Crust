# Published vectors for ML-KEM, ML-DSA and SLH-DSA

Our prototypes include their own ML-KEM, ML-DSA and SLH-DSA code, and the Lean models take their definitions from [note 000014](../../../../000014-standards/). This folder runs NIST's ACVP vectors and Wycheproof's through 21 builds of those programs and five sets of Lean definitions. All of them agree on every case their interfaces can take.

| Command | Output | What it runs |
|-|-|-|
| `python3 run.py` | [`run.out`](run.out) | The programs, on the selection of vectors in this repository |
| `python3 run.py --lean` | [`lean.out`](lean.out) | [The Lean definitions](../../../lean/shared/standard-vectors/), compiled, on the same selection |
| `python3 run.py FOLDER` | [`complete.txt`](complete.txt) | The programs, on the complete sets |
| `python3 run.py --lean FOLDER` | [`lean_complete.txt`](lean_complete.txt) | The Lean definitions, on the complete sets |

Each output line gives a program, an operation and the number of cases from each source. Key generation is judged by the public key, and also by the private key where a program writes one out. Every signature a signer must produce doubles as one a verifier must accept. The last line is a control, in which one case per program and operation is rerun with an input changed and must disagree.

## The vectors

For ML-KEM and ML-DSA we read [the files of note 000003](../../../../000003-fast-mlkem-mldsa/vectors/), which include constructed cases (`edge`, `rare`). For SLH-DSA, `acvp_slh.txt` has 77 of the 1,248 cases in NIST's [ACVP-Server](https://github.com/usnistgov/ACVP-Server), in the same form:

    slh-keygen SET seeds pk               seeds = SK.seed ‖ SK.prf ‖ PK.seed
    slh-sign SET OK sk FORM message context rnd signature
    slh-verify SET OK pk FORM message context signature

[`convert.py`](convert.py) writes it from the folder `gen-val/json-files` of that repository, at the commit named in the script, which differs from that of note 000003. For the complete sets, make a folder as described in note 000003, then add `python3 convert.py JSON_FILES > FOLDER/acvp_slh.txt`.

## What is run

An adapter in `adapters/` or `rust/` includes a program's source unchanged and answers requests. Firmware runs on [the emulator](../cortex-emulator/). The number in brackets counts the cases that an interface cannot take:

- inputs of the wrong length, when a program works on fixed-size buffers and leaves the test to its caller;
- malformed keys of the right length, when a program has no test for them (none tests an expanded decapsulation or signing key);
- for the three SLH-DSA verifiers and the signer that offer only pure mode, messages in other forms;
- for the device's SLH-DSA signer, an M′ of fewer than 32 bytes.

For a program with an entry at M′ or μ, `run.py` computes that value and the program receives the other forms at that entry. Three adapters decode an ML-DSA signing key themselves, since their programs never read one. Two assemble Verify from a program's parts. Because the Python ML-DSA has no entry at μ, the adapter replaces its hash for those cases. The lattice node fixes the context, the length of the message and the matrix seed, so its adapter supplies μ and each key's seed.

Because the device of [the prime design](../../systems/prime-device-spec/) gets ML-KEM from a crate, we run the device's own parts, namely the test of a key and a decapsulation that returns nothing when the standard would return the rejection key.

Since [the SLH-DSA signer for our recursion](../../systems/recursive-design-exchanged-parts/slh-recursion/) fixes the context and the length of the message, only its key generation is run here. Circuits that check signatures, the batched scanner of [trial decapsulation](../../delivery/trial-decapsulation/) and the encapsulation in [the logged design's device](../../systems/logged-design/chain/device/) are compared with other code in their respective folders.

The programs need what [the emulator](../cortex-emulator/) needs, GCC, Rust, numpy, blake3, GMP, OpenSSL 3.5 and Valgrind's headers.
