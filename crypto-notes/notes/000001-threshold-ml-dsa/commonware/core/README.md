# chain-core

This crate implements the rules that a Simplex chain takes on when its certificates consist of lists of standard ML-DSA-65 votes. These rules cover what a vote key signs, the conditions under which a list of signatures passes, what counts as evidence of a double vote, the contents of a header, and how a light client advances from one turn to the next. The code works purely on bytes, with no input or output and no secrets held; its single dependency is the crate [mldsa](../../code/common/mldsa). Byte formats are defined in [the specification](../../specs/simplex-lists.md), and the rationale for the design is given in [the page](../../ideas/chain/vote-lists.md).

## Assumptions

We assume that ML-DSA-65 is unforgeable and that the hashes are collision-resistant. For the light client, the turn it starts from is trusted, and every term it passes through has few faulty members, as made precise in [the proof](../../proofs/simplex-lists.md). Any caller of `list::check` or `evidence::check` must supply a committee together with [the domain of that committee's term](../../code/calc/variants/lists_forms_inputs.py).

## Running

Running `cargo test -p chain-core` exercises the rules and the test vectors, along with a campaign of altered messages. The demo (`cargo run -p chain-core --example demo`) walks a client across a turn.

## Correspondence with the specification

The table below pairs each section of the specification with the module or items that implement it.

| Specification | Code |
|-|-|
| 1, hashes | src/hash.rs |
| 1, ML-DSA-65 `Verify` | src/ext.rs |
| 2, committees | committee::{Committee, faults, quorum} |
| 3, signed messages | vote::{message, body, attestation, item, post, change, ready} |
| 4, lists | list::{check, signers, encode_head, shorten} |
| 5, evidence | evidence::{conflict, check} |
| 6, headers | header::{Header, follows, domain_after} |
| 7, the light client | client::Client |
| [proved lists](../../specs/proved-lists.md), 1, the body of a turn with a label | label::body |

## Verification

The Lean theorems live in lean/ties/Refine/Chain.

| Rust | Lean theorem (lean/ties/Refine/Chain) | What it shows |
|-|-|-|
| bytes, vote, header, label, committee, list, evidence, client: each public function | `Refine.Chain.refines` | Each function returns the value that lean/Consensus/Statement defines (message, Passes, Evidence, Link, Term.Fits) or, for the bytes of lists, bodies of kinds above 3 and labels, the value that the claim itself defines, for all hashes and checks of signatures that agree with a suite of the model (a labelled hash and a signature scheme). The client is stricter: it asks for exact counts of signatures, and adds the tests of domain, epoch, height and turn in section 7 of the specification. Calls that read incoming bytes never panic. |
| hash.rs, ext.rs | `Refine.Chain.real` | They are cSHAKE256 under their labels and ML-DSA-65 Verify under the empty context string, at the bounds on loops of the crate mldsa, after the test on [blank](../../specs/definitions.md#reports-and-committees) keys. |
| Client, list::check, follows, evidence::check, the signed bytes | `Refine.Chain.carried`, `carriedReal` | The game in which the code makes these tests and forms these bytes is the model's game, so the model's bounds on forks, false accusations and finality hold for the code. |
| the same, for a voter | `Refine.Chain.votesPass` | Each vote that the model allows passes the code's tests, if its lists encode exactly a quorum of signatures. |
| list::{check, signers, signature}, evidence::check | `Refine.Chain.accounts` | Two passing lists of a quorum on conflicting votes in one term give passing evidence against N - 2f members. |
| Client and evidence::check, on vectors/lists.txt | `Refine.Chain.Witness.Vectors.walk`, `refused`, `further` | With the translated hashes and ML-DSA-65 Verify, the client walks from genesis across the turn to height 10, accepts evidence of a double vote, and refuses planted changes. These are single runs with four members. [lists-vectors.sh](../../lean/ties/test/lists-vectors.sh) compares the values in Lean with the file. |

The "bounds on loops" of `Refine.Chain.real` extend to the challenge sampler inside ML-DSA-65 Verify. The model, like the code, caps at 256 bytes the hash output it reads to derive the challenge, and both turn away any signature whose challenge calls for more. The bounds of `carriedReal` name forgery against this verifier ([bounds](../../lean/BOUNDS.md#s4)).

The compiler, Charon, Aeneas and the models in lean/ties/Rust/Std lie outside the proofs. The proofs also do not address allocation failure, payloads within 90 bytes of usize::MAX, the derived Clone, or field privacy, which keeps committees and clients well formed. Key generation, signing and Simplex's rule on views are handled by other crates and are not part of the proofs. The application's test of a block lies outside the proofs too, as do the tests that a key is live and listed, that a node starts on genesis or on an accepted header, and that an attested header of the term was accepted. These tests and the rule on views are duties outside this crate, and the bounds of `carried` and `carriedReal` hold for parties that keep them. The file mutants.tsv records source changes that make the proofs fail, together with harmless ones under which the proofs still go through.

## Limitations

The client verifies the input it is handed and does not fetch anything. Rules of the chain decide which committee a turn may name and how a vote key is bound to an identity. `list::check` receives the required count from its caller, which must supply T for a certificate, a quorum for a turn, and [more than f](../attacks/variants/votes-few-attestations.out) for other lists of attestations. [Evidence covers votes; attestations lie outside its scope](../attacks/tests/votes_clients.rs). Small helpers such as `quorum`, `epoch` and `list::signature` can panic outside the ranges that their comments state.

## Related files

See the [Lean model](../../lean/Consensus), the [translation](../../lean/ties/Rust/Chain) and the [refinement proofs](../../lean/ties/Refine/Chain).
