# Test vectors for FIPS 202

SHAKE256, as the claims use it, is evaluated on the published known answers in these files. The script tools/gen/fips202.py reads them and records the SHA-256 of each file in the Lean files it generates.

SHAKE256ShortMsg.rsp, SHAKE256LongMsg.rsp and SHAKE256VariableOut.rsp hold the NIST CAVP byte-oriented vectors ShortMsg, LongMsg and VariableOut from shakebytetestvectors.zip at csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing. The copy used here is the one redistributed by the PyPI package cryptography_vectors 50.0.2. Lean's kernel evaluates every vector that needs at most 40 calls of Keccak-f, which is all of ShortMsg and VariableOut and the shorter messages of LongMsg. The test code/core/tests/cavp.rs runs the Rust code on all of them, at each level of vector instructions.
