# Test vectors for ML-DSA and its hash functions

The file cases.txt holds a small set of test vectors that both the crate's tests and the Lean definitions in lean/Fips204/Run read. The script make.py generates both this file and the full set from these public sources:

- NIST's ACVP vectors for ML-DSA in its internal, pure, pre-hash and external-mu forms: ACVP-Server 1.1.0.40 for cases.txt, and commit c719d09 for the full set, which also includes the signing cases of revision tr1 and cases for SHA-3, SHAKE and cSHAKE256;
- C2SP Wycheproof, as distributed in the crate wycheproof 0.7.0. The standard specifies no result for a secret key that has a different length or is out of range, so cases with such keys are skipped;
- the Keccak team's known-answer tests for SHA-3, SHAKE and cSHAKE, and NIST's sample 3 for SP 800-185, both as packaged in the crate sha3 0.10.9;
- cases we added: signatures with omega and omega + 1 hints and, in the full set, signatures with a coefficient of z on each side of both ends of its range and SHAKE outputs that stop around the end of a block.

Run `python3 make.py ACVP WYCHEPROOF SHA3 small > cases.txt`, with `full` for the full set. The script names the three folders at its top; cases.txt begins with the hashes of its source files. As the two revisions of ACVP hold different cases, cases.txt is not part of the full set. The script sponge.py calculates the values of Keccak's functions that tests embed as literals, apart from the crates (`bash check.sh reference sponge sponge-majority`, from code/).

## The full set

The full set holds 5,818 cases: 2,363 from ACVP, 1,631 from Wycheproof, 1,792 from the files in sha3 and 32 of ours. All pass on this crate and on the definitions in lean/Fips204. [aggregate-list](../../../aggregate/list) passes the 261 cases of verification on a message at ML-DSA-65, and accepts 114 signatures that this crate makes for signing cases. On x86-64 it does so in three builds, one with no flag, one for x86-64-v3 and one for the processor at hand. [The programs in machine](../../../../machine/kit/README.md#vectors-for-ml-dsa) pass the cases for the hashes and for their parameter set. The stored runs [on x86-64](../../../../results/vectors-x86_64.txt) and [on AArch64](../../../../results/vectors-aarch64.txt) record the hashes of the source files and the counts by kind.

The set leaves out 21 Wycheproof cases with secret keys that the standard does not decide. Of ACVP's cases for the hashes it leaves out messages that end inside a byte, Monte Carlo and large-data tests, cSHAKE with a function name, and cSHAKE128. An output that ends inside a byte (200 cases) is compared on its whole bytes. [vectors.sh](../../../vectors.sh) repeats a run in about two core-hours, the bulk of them in Lean. From code/:

    git clone https://github.com/usnistgov/ACVP-Server ~/acvp && git -C ~/acvp checkout c719d09ba78c58c8a2083f0967c23fafb2e088bc
    for c in wycheproof/0.7.0 sha3/0.10.9; do curl -sSfL https://static.crates.io/crates/$c/download | tar xz -C ~; done
    bash vectors.sh ~/acvp/gen-val/json-files ~/wycheproof-0.7.0/src/data ~/sha3-0.10.9/tests/data

## Format

A line is made up of a kind, a parameter set or size, a name and then the fields, separated by single spaces. Lines beginning with # are comments.

| Kind | Fields after the name |
|-|-|
| keygen SET | seed, pk, sk |
| sign SET | sk, ctx, message, rnd, signature (Algorithm 2) |
| hashsign SET | sk, ctx, n, digest, rnd, signature (Algorithm 4) |
| signint SET, signmu SET | sk, M' or mu, rnd, signature (Algorithm 7) |
| verify SET | pk, ctx, message, signature, verdict (Algorithm 3) |
| hashverify SET | pk, ctx, n, digest, signature, verdict (Algorithm 5) |
| verifyint SET, verifymu SET | pk, M' or mu, signature, verdict (Algorithm 8) |
| sha3 BYTES | message, digest |
| shake 128 or 256 | message, length, output |
| cshake 256 | customization string, message, length, output |

Fields are in lower-case hex, with some abbreviations:

- The empty string is written `-`.
- A line "key NAME HEX" defines a value that later fields reference as @NAME.
- A secret key given as s:SEED is the key that KeyGen produces from the seed.
- Leaving rnd empty selects 32 zero bytes (the deterministic variant).
- For an expected output written #HEX, HEX is the output's SHA3-256 digest.
- `!` represents the standard's error value, and `*` marks a field that is not checked.
- The byte n is the last arc of 2.16.840.1.101.3.4.2.n, the object identifier of the pre-hash function, and make.py computes the digest of the message.
- A signature that must be accepted has verdict 1, and one whose expected result is false or the error value has verdict 0.
