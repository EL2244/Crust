# Code for a wallet proof filled by two owners

This folder holds the prototype and the calculations for [Two owners can fill one hash-based wallet proof](../../../notes/wallets/segmented-hash-proof.md).

| Program | What it does | Output |
| --- | --- | --- |
| `python3 shapes.py` | Finds integer certificates for the two-owner shapes, and computes their round errors, capacity, proof size and traffic. It also computes the rank of the answers that an early holder gives under repeated masks. | [shapes.out](shapes.out) |
| `python3 counts.py` | Reads `shapes.out` and `split.out`, and checks the certificates by direct sums. It computes the upload, the hiding bounds, the terms for seeded randomness and for the freshness of $E_B$, the cost of salting the early holder or giving it a tree of its own, the calls that the split adds, and the bytes of a part on chain. | [counts.out](counts.out) |
| `sh split.sh` | Runs the prototype. It prints circuit, verifier, traffic and merge counts, and then runs the tests. Proof lengths depend on the challenges. | [split.out](split.out) |
| `sh split.sh times 2>&1 >/dev/null` | Prints the times of the same runs, on one core. The saved file has three runs on the processor that it names. | [times.out](times.out) |

## The prototype

[split](split/) has the two-owner prover, its verifier, the ledger relation of Section D and [a merge of split proofs](split/src/merge.rs). It is written in Rust, needs AVX-512, and builds on [the BLAKE3 proof](../../shared/blake3-proof/) and [the registry design's code](../../systems/registry-specification/). Both roles run in one process, with seeded randomness. The code is not constant-time.

The tests in [soundness.in](split/src/soundness.in) try valid payments, invalid witnesses and tampered messages, and the run with merges tries a child whose matrix claim is false. Those in [views.in](split/src/views.in) compare a real holder with the simulator, and recover witness words from a holder whose masks repeat. In the output, "coins" are a holder's randomness.

The design's simulation trapdoor is a hash preimage of zero, which nobody has. So that the tests can run the simulator, the prototype replaces zero with the hash of a fixed test string. Anyone can therefore forge the prototype's proofs.

The list of circuits has one item in each run. The function `party` leaves two duties to its caller, refusing invalid witnesses and verifying the proof before its release, so that the tests can run it on invalid ones. The tests place their notes directly on the ledger, and choose the salts and tags themselves.
