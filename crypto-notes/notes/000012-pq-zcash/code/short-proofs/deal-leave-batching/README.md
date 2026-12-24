# Deal and leave: prototype, parameters and costs

These programs go with [the page on proving a batch from shared witnesses](../../../notes/short-proofs/deal-leave-batching.md).

## The prototype

The Rust crate implements Section B. It takes the field $\mathrm{GF}(2^{192})$ and the hash call from [the BLAKE3 proof system](../../shared/blake3-proof), and ML-KEM-768, ML-DSA-65 and AES-GCM from OpenSSL.

| File in `src` | What it holds |
|-|-|
| `class.rs` | The lane circuit, the glue and the demonstration relation |
| `wallet.rs` | Dealing, the helper, and the answer of one-trip mode |
| `server.rs` | A session: H1 to H5 and the one-answer rule |
| `lead.rs`, `verify.rs` | Steps 1 to 9, for the lead and for the verifier |
| `hash.rs` | Tweaks, trees, the transcript and the level-0 commitment |
| `small.rs`, `large.rs` | Arithmetic in the two fields, many elements at a time |
| `prims.rs`, `link.rs` | The function $\mathsf{X}$, the KEM, the signatures, and the links to the servers |

It needs OpenSSL 3.5, and AVX-512 with VBMI, GFNI and VPCLMULQDQ.

    sh run.sh test    # runs cargo test, about a minute; prints tests.out
    sh run.sh         # prints bench.out

The tests in `parts.rs` compare the kernels with direct definitions. Those in `protocol.rs` run honest and faulty wallets, servers and leads, and aim a forgery at each check of the verifier, except the two that only an unlucky challenge can fail. Those in `misuse.rs` run the attacks of Sections F.4 and F.5. In the tests and the benchmark, wallets' keys and witnesses come from fixed seeds, and sessions draw fresh keys.

`bench.out` has two lines for each class, of $m$ lanes, $B$ slots and $k$ servers: sizes, and then single-core times per statement. Each class runs eight batches, alternately in one process and over TCP on the loopback interface, and the times are medians that leave out the first batch of each kind for the servers. The times of H1 to H5 are summed over the servers, and include the lead's adding of their answers. The last part of the file times separate proofs with the program `leaf` of the BLAKE3 proof system.

## Parameters and costs

`params.py` finds each level's agreement threshold and its certificates for Lemma 5, and evaluates Theorems 1, 2 and 4, the variant with two candidates for $r$ and the key search of Section A.3. The certificates come from a search, so they need not be optimal, and they are checked in exact integers. It then counts the bytes of the proof, the verifier's hash calls, the upload, the traffic and the memory, and checks the first two against `bench.out`.

`costs.py` estimates the wrap and the merging of separate proofs, from the time per verifier call of [the wide prover](../wide-aggregation-level), their ratio at every pairing of the ranges' ends, the size of an aggregate, and the uplink at which a deal pays for the wallet. Run both with `python3`. Their outputs are `params.out` and `costs.out`.
