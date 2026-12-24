# Code for shorter proofs in the flat and recursive designs

This folder goes with [What shorter proofs save in the flat and recursive designs](../../../notes/short-proofs/shorter-proofs-priced.md). It holds a prototype of the flat design's wallet proof, and scripts that count sizes and evaluate bounds.

In the code, a wallet proof is a *payment proof*, an epoch an *era* and an epoch tree a *file*. A *name* is a nullifier, *kept* bytes are on-chain bytes, and a circuit's constraints are its *rows*. `stock` and `128f` are the standard signer, SLH-DSA-128f, and `S0` is our signer. `R13`, `A18` and `P0` are other sets of [its page](../../../notes/signing/hash-signer-many-keys.md), and `Z` is R13 with option Z there. The block proof *on lists* is the original one, which the page on [the one-row block proof](../../../notes/short-proofs/flat-block-proof.md) calls J.

## The prototype

`payment-build/` proves and verifies a payment with the random-modulus test, on made-up instances and test keys. `config.sh` selects the set (A, U or C), the signer, the signature tape, 32-bit symbols and longer epochs. Section 1 of [the format](../../../notes/systems/flat-parameter-set.md) says how it relates to the format that the bounds cover.

| Command | What it does | Output |
| --- | --- | --- |
| `sh all.sh size` | Proves a payment in each configuration and prints the proof's size | `size.out` |
| `sh all.sh tests` | Tests the constraints against a direct checker, and the verifier against altered proofs | `tests.out` |
| `sh all.sh model` | Compares the constraints with the Python model of signers and trees in `checks/` | `model.out` |
| `bash records/test.sh`, `bash records/test.sh S0 4` | Tests the block proof's records, public words and constraints for set A against a direct evaluation of [the predicates Check and Tie](../../../notes/systems/flat-ledger-theorems.md) and against the prover's library | `records/test.out`, `records/test-S0.out` |
| `bash records/time.sh build`, then `run` | Times a validator's work on set A's records, with light and with full tables of tops | `records/time.out` |
| `python3 errors.py` | Computes the round errors of the three admitted shapes and of one larger shape, and checks that each admitted shape is among the sets that [Lean](../../../lean/short-proofs/random-modulus-rows) certifies | `errors.out` |
| `python3 header.py` | Tests the packed 9-byte header | `header.out` |

It uses `shared/tower-kernels` and `shared/flat-oracles`. With `BLAKE2B_CHAIN=1` in the environment the oracles are BLAKE2b chains, and the outputs with `-chain` in the name are from such runs. Times are in [`bench.out`](../../quantum-proofs/chained-blake2b-oracles/bench.out). It needs g++ on a processor with AVX-512 and GFNI, Python with blake3 and pycryptodome, and an OpenSSL with SLH-DSA. A digest of the sources enters the prover's randomness, so nonces and similar incidental figures in `tests.out` change with any edit to the code.

In `tests.out`, *taken* means accepted. The line "flips of Stm: 34 taken of 756" comes from flipping bits of the statement in memory, without recomputing its two digests, `nx` and `nr`. The verifier reads the 34 bytes only through those digests. Offsets 592 to 623 are the field `zid`, which is hashed into `nx`. Offsets 688 and 749 lie in the first epoch tree's key state, which unkeyed trees do not use and which is hashed into `nr`. Outside the tests a statement is never received: `pay_stm` builds it and computes both digests. Flips of `nx` and `nr` themselves are refused.

`records/` has the form of [set W's records](../../quantum-proofs/quantum-ledger-reductions-set/toy-build/records), with two additions to the body that its receiver computes: the roots of all 64 strata, and at each opened point the 128-bit sum of the modulus test. Five more Keccak calls (four with our signer) carry those sums, so that a constraint can read their low 16 bits. `records/test.out` also runs bodies that break one test and meet all others, and counts the input lanes that no constraint fixes.

Positions that are fixed to 0 are not sent, but they are hashed in place. So at $K=256$ Check and Tie take 2,703 Keccak calls, or 1,940 with our signer, against the 2,579 and 1,777 that [the format's count](../../systems/flat-parameter-set/uploads.out) gives for packed columns. All seeds are fixed, and the code is not constant-time.

## The scripts

Run each with `python3 NAME.py` in its folder; `NAME.out` is its output. They import `shared/flat-counts` and `shared/ledger-readings`, and some need numpy or scipy.

- `flat-bytes/` counts on-chain bytes. `one_row.py` counts the size and the round errors of the one-row block proof on the shapes in `one_row_entries.txt`, with the programs of [`../flat-block-proof`](../flat-block-proof). `kept_bytes.py` gives the tables of Section 2 and Appendix A, with the measured one-row proof for sets A and U. `six_rounds.py` treats the wallet proof on published coding bounds, where the protocol has six rounds in place of seven.
- `signature-tape/` computes the probability that a signature's chains do not fit the tape of Appendix A, for uniform digits, and models the tape's constraints. Run it with `sh run.sh`.

The bounds treat the oracles as ideal.
