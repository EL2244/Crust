# Signing with a proof of one hash call

These scripts go with [the page on the preimage-proof signature](../../../notes/signing/one-call-device-signatures.md). Each has its output beside it, in a file ending in `.out`.

The prover, the circuit verifier and their tests are the module `one_call` of the crate `auth` in [blake3-proof](../../shared/blake3-proof). That signer is host code. It uses a constant where a device hashes its firmware, computes each signature once without the page's comparison of two runs, and is not constant-time. The signer for a device, with its measurements and fault trials, is in [`device/`](device/).

| Script | What it does |
| --- | --- |
| `bounds.py` | Computes the round errors, the verifier's calls and the size of the reply for each parameter set. It also evaluates the oracle terms of Theorem 1 and the constants in its lemmas. |
| `levels.py` | Computes the whole bound at an assumed PRF level, the cost of simulating a session, the worth of the verifier's arithmetic in calls, and the price of a fault counter. It also samples the length of the nonce searches, computes the cost of padding them, and checks the identity in Lemma 8 on 3-bit keys. |
| `payment_counts.sh` | Prints the circuit counts and proof sizes of a payment with two spends and two outputs. It covers one to four checks of this signature (`ONE_CALL`), one or two of the ladder hypertree (`CODED`), and two of the walk signature, which is the default of the program `bench`. Run `RUSTFLAGS='-C target-cpu=native' cargo build --release` in blake3-proof first. |
| `payment_times.sh` | Prints the times to prove and verify the payments with this signature, on one core. |
| `rank.py` | Computes the rank of the map of steps 7 to 9 in the proof of Lemma 5, for good challenges and for challenges that fail a test. |
| `tests.sh` | Runs the module's tests. |

Run a script as `python3 bounds.py` or `sh tests.sh`. The Python scripts take under a minute each. The three shell scripts need Rust, and both payment scripts need the build above.

The third and fourth signature checks repeat the keys of the first two, so their counts are lower bounds.

## Reading tests.out

The tests run the verifier in two ways: directly, and inside a real proof of a circuit that contains it. The second verdict is marked `real`. A verdict marked `without` has one of the verifier's checks deleted, to show that this check is the one that rejects. The checks are named `ap.final` for (V1), `ap.tree` for (V2), `col` for (V3), `ap.path` for the Merkle paths and `grind` for liveness.

- `soundness` flips a bit in each word of a reply, and then runs provers that deviate in one place. Two kinds of deviation are accepted, as they should be. No constraint reads the free slots, and a pad that is not tied to another may take any value, so a prover that holds the key still makes a valid signature after changing them.
- `columns` first shows that the prover's own check of (V1), the option `strict`, withholds the reply for each of 60 faulty traces. It then hands the verifier the committed columns in full, in order to test (V3). The first of these lines (`k 0 b 0 patch 3`) is an unaltered proof, and is accepted. The second proves a false public key, with the last message adjusted to pass (V1). The others alter the first message (`k 3`), one row in half of the columns (`k 4`), or half of the digests (`k 6`). (V3) rejects the false key and the cases `k 3` and `k 4`. The Merkle paths reject `k 6`, with or without (V3).
- `hiding` fixes the challenges and computes the rank of the linear map from masks to the view. It holds fixed the pads of rows 8 to 10, where the nonlinear ties lie. Each triple gives the number of mask words, the number of view words that depend on them, and the rank. In the first, the rank falls short by just the two words that (V1) determines. The other triples leave out more masks.
- `vectors` prints the parameter set, an index, the reply's length and checksum, and the verifier's verdict.
