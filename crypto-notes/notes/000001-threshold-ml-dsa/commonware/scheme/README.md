# chain-scheme

`chain-scheme` implements Commonware's certificate traits for Simplex and for the aggregation engine, and its votes are unmodified FIPS 204 ML-DSA-65 signatures. A vote consists of one signature. A certificate lists the signatures from a quorum, in the encoding defined by [the specification](../../specs/simplex-lists.md). The crate runs on the published crates of Commonware 2026.10.0 and applies no patch to any of them. The design is explained in [the page](../../ideas/chain/vote-lists.md).

## Running

- `cargo test -p chain-scheme` executes the trait tests and runs Simplex proper on four or seven validators, some of them offline, with Commonware's deterministic runtime and the mocks of corrupt validators that Commonware publishes.
- The demo, `cargo run --release -p chain-scheme --example demo`, runs three public ML-DSA verifiers over a list.
- `bash scheme/published-tests.sh FOLDER` takes the tests that Commonware maintains for the schemes it ships and runs them on lists, inside a copy of the published crate. The tests for Simplex and for the aggregation engine pass. As a control, a run on a backend that accepts any signature fails.
- `cargo bench -p chain-scheme --bench rows` prints sizes and times, and those of Commonware's Ed25519, BLS multi-signature and threshold BLS schemes for comparison.

## Correspondence with the specification

The table maps sections of the specification to the code that implements them.

| Specification | Code |
|-|-|
| 3, `SignBody` | Party::sign |
| 4, lists and certificates | List, Party::{certificate, check, check_certificate} |
| 2, committees and domains | Voters::{named_by, new} |
| 8, the adapter | simplex::Scheme, aggregation::{Scheme, Purpose} |
| backends | [Backend](src/backend.rs): Plain (the crate mldsa, by default), RustCrypto (ml-dsa, under the feature mocks, for tests and measurements), AwsLc (checks by aws-lc-rs, which expands the key at each check, and signs by mldsa, under the feature aws-lc) |

## Assumptions

Links are authenticated, and in any committee at most f members are corrupt or have a listed key that has leaked. The theorem of [the page](../../ideas/chain/vote-lists.md) also assumes that the caller meets the obligations below.

- Any turn from which the caller constructs `Voters` must be one it has accepted. `Voters::named_by` checks that the members are named by the turn.
- The caller's application fully validates a block, `header::follows` included, before it casts the notarize vote on it. It proposes only blocks that follow their parent and pass the same validation. The caller runs Simplex with one view per leader and no early vote by the next leader, and uses 48-byte header digests as payloads.
- The Simplex journal persists across restarts and belongs to one epoch. No vote key is held by more than one process (otherwise [these attacks](../attacks/tests/votes_restores.rs) apply).
- The caller attests a header only if it has accepted that header as final, and does so under the domain named in the header. It feeds an engine with `Purpose::Attest` only such digests, each at its height, since a quorum of them moves clients to another committee ([row 'the engine attests final headers'](../../code/calc/variants/lists_forms_inputs.py)). `Party::sign` signs any body that it is given, so the obligations that section 3 of the specification places on bodies are the node's to meet.
- When [the rules of terms](../../specs/simplex-terms.md) require it, the caller destroys the stored seed and then calls `VoteSecret::erase`.

## Verification

No Lean theorem covers this crate. Its types of keys and signatures are translated as values with the crates that hold them, for their proofs. [Tests](tests/scheme.rs) confirm that the crate's checks agree with those of chain-core, and tests/mutants.tsv lists the changes to signing and erasure that the tests catch.

## Limitations

- Simplex sends each certificate to every validator, and lists are large. Without [the relay](../relay), each validator sends roughly N squared signatures per view.
- Because ML-DSA lacks batch verification, votes are verified individually. `assemble` takes no subject and verifies nothing, so its caller must pass in votes that were verified on a single body, or run `verify_certificate` on the result ([the attack otherwise](../attacks/tests/votes_blame.rs)).
- Erasure clears the key in memory. Under Plain and AwsLc, signatures withheld after a fault are also wiped ([test](tests/wiped.rs)). Both measures are best effort. The caller is responsible for erasing the seed on disk.
- After a detected fault, signing under every vote key halts until the process restarts, so a validator in that state counts as silent. Once `Backend::faulted` is set, the caller stops the identity keys of crates other than [chain-links](../links). The caller also sets this flag when those crates report a fault. Detection misses a fault that is persistent or injected twice, that corrupts both computations identically and that leaves the signature valid. On a vote that is no longer remembered, 34 of 200 persistent faults in one bit of the nonce exposed the key ([test](../attacks/tests/votes_faults.rs), [the specification](../../specs/simplex-lists.md)).
- An engine that attests headers serves only one term, and the caller arranges this by the obligations in section 8 of [the specification](../../specs/simplex-lists.md). On an empty journal the engine starts at height 0. Genesis and earlier headers name other domains. It follows that such engines halt after their first window unless their journals begin at a tip. Each node uses the tip one above the turn where the term starts. The engine is documented as filling no gaps and sending no certificates. A node must therefore be able to fetch the turn's list from a peer. With no theorem on the engine's progress, a chain must not count on the engine as the only source of this list. Because a dropped request can be taken as final, the application holds on to a request until the header is final. [Tests in chain-seeded](../seeded/tests/all/attest.rs) start the engine at such tips and at others, with requests held in some runs and dropped in others. As its source documents, an aggregation engine panics if the number of members differs between epochs. This forbids an engine on items from straddling a turn that changes that number. Within a term an item names only a height and a digest, so two streams of items that share a term must hash their purpose into the digest ([the attack that works otherwise](../attacks/tests/votes_clients.rs)).
- Each party stores up to 16 checked signatures per member (5 MB at 100 members), plus [64 KiB](../../code/common/mldsa/src/verify.rs) per expanded key. A peer that shows older valid lists can push entries out, which costs repeated checks.
- The schemes accept digests of any length, so that Commonware's tests run on them. A chain must use `Digest48`.

## See also

[Rows of bls-aggregate](../../benchmarks/designs/bls-aggregate.md), [rows of bls-threshold](../../benchmarks/designs/bls-threshold.md), [rows of ed25519-list](../../benchmarks/designs/ed25519-list.md), [rows of list-certificate](../../benchmarks/designs/list-certificate.md), [Lean model](../../lean/Consensus).
