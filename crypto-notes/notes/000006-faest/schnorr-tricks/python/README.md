# Prototypes for "Schnorr's Tricks on FAEST"

This code implements, at real parameters, the five constructions of [the paper](../paper.pdf) that [its README](../README.md) lists, and is intended to be read alongside the paper. It is slow and not constant-time, and it keeps no secrets in storage and erases none. The prototypes lack a ledger and a network layer. They also do not take on the obligations that the paper places on the caller, among them voting once for each published nonce and, in the adaptor signature, keeping the records of the buyer, who pays for a secret key with a signature.

| File | Contents | Parameter sets |
| --- | --- | --- |
| `votes.py` | Extractable votes | 128s, 128f, EM-128s, EM-128f |
| `adaptor.py` | The adaptor signature that only the seller of a secret key can complete, and the seller's proof of consistency (the seller is `Holder` in the code, the buyer `Signer`) | EM-128f |
| `aggregate.py`, `subfield.py` | Joint signatures | EM-128s or EM-128f keys |
| `taproot.py` | Commitments in public keys | 128s, 128f, EM-128s, EM-128f |
| `contract.py` | Sign-to-contract | 128f, EM-128f |
| `estimates.py` | The figures that the paper quotes: sizes and error terms of joint signatures, signing attempts, costs of commitments in keys and of sign-to-contract, the unused space in the opening of a tree, the bounds in bits, and the rare events in the proofs | |
| `faest.py` | FAEST v3 and [FAEST′](../../README.md#the-proposed-change), which hashes the message last, built on `aes.py`, `common.py`, `native.py` and `native.c`, whose AES key expansion uses the method of Gueron's white paper on Intel's AES instructions | |

## Requirements and usage

The code requires Python 3.10 or newer (3.10, 3.12 and 3.13 have been tested) with no packages to install. It also requires GCC or Clang, invoked as `cc` or by the name given in the variable `CC`, and a Unix system on an x86-64 processor with AES-NI and PCLMULQDQ. FAEST's constant tables and test vectors, along with a second verifier, are loaded from `potluck/rust/`. For that reason the directory cannot be moved away from it.

```
python3 -B -m unittest      # 56 tests, about two minutes; ends with "OK"
python3 -B estimates.py     # under a minute; prints estimates.txt
```

The table below gives the numbers that `estimates.py` reports for joint signatures, in which the proof commits to a Reed–Solomon encoding in $N$ columns and opens $t$ of those columns. The final column shows the soundness of the proof's three steps:

| Joint signature | Mean bytes for $n$ signers | Upload per signer | Bits per query: degree test, folds, opening |
| --- | --- | --- | --- |
| $N = 2^{11}$, $t = 19$ | $8543 + 352n$ | 0.4 MB | 144.1, 124.2, 128.4 |
| $N = 2^{14}$, $t = 12$ | $7498 + 240n$ | 3.1 MB | 128.4, 124.2, 128.5 |

For the adaptor signature, the mean it reports is 21.3 signing attempts. By sampling, it estimates that one session in a thousand needs more than 560 attempts and that the tree node revealed least often needs around 1000 on average.

## Other verifiers

The tests additionally run `potluck/rust/tools/verify.py` on the signatures the constructions emit as plain FAEST v3 or FAEST′ signatures. That script verifies both schemes and contains nothing specific to these constructions. Two environment variables add further verifiers, and they can be used alone or together. `TFAEST` points to the [Rust verifier](../../potluck/rust/README.md#building-and-running):

```
(cd ../../potluck/rust && cargo build --release --bin tfaest)
TFAEST=../../potluck/rust/target/release/tfaest python3 -B -m unittest
```

`FAEST_REF` points to a checkout of the FAEST team's reference code at version 3.0.3, [built](../../faest-v3-security/python/README.md#the-reference-code) in `path/to/faest-ref/build`:

```
FAEST_REF=path/to/faest-ref python3 -B -m unittest
```

The reference code is the only verifier written by others, and it is limited to FAEST v3. The tests submit 15 FAEST v3 signatures to it, to `verify.py` and to `tfaest`: 12 valid and 3 invalid, over the four 128-bit sets. On each of them, all three give the same verdict.

## Test coverage

- *Extractable votes.* Extraction of the key from a double vote is exercised for each of the four sets. Votes from seven kinds of dishonest voter are accepted, and each such voter loses the key nonetheless. A scheme reduced to $2^{16}$ challenges is used to test two messages with the same challenge.
- *Restricted adaptor signature.* Exchanges and retries with FAEST v3 and with FAEST′ are tested, as are altered offers, altered incomplete signatures, proofs of false statements, replays, faults, a rewound buyer, the weighted choice of the node and the rejection sampling of attempts.
- *Joint signatures.* The tested cases are groups of 1, 3 and 16 signers, wrong keys, two attacks in which a folded value is adjusted, a victim listed twice, sessions that are relayed or spliced, and the proof's simulator under honest challenges. These attack and simulator runs use $N = 2^{11}$ and skip proofs of work. Four of the attacks come with a control run that switches off the countermeasure they target.
- *Commitments in public keys.* Spending by signature and by opening the script are both exercised, and so are false openings, the bound on the nonce and the change of salt.
- *Sign-to-contract.* The cases are true and false openings, a failing random generator and a fault.
