# chain-links

The crate supplies ML-DSA identities that implement Commonware's signing traits, and it runs the handshake from [chain-handshake](../handshake) on Commonware's streams under those identities. On top of it, the record layer and both p2p networks work without modification. `links(signer)` takes the place of the classical upgrader in a p2p configuration. The [specification](../../specs/pq-links.md) defines both forms of identity as well as the handshake; the [proof](../../proofs/pq-links.md) establishes its security.

## Usage

```sh
cargo run --release -p chain-links --example demo
cargo test -p chain-links
cargo bench -p chain-links --bench rows
```

## Requirements on the caller

The crate takes for granted that the caller:

- assigns every deployment a distinct namespace;
- uses an identity key to sign only via `Signer::sign`, and never under a namespace ending in `pq-links/listener`, `pq-links/dialer` or `pq-links/hedge`;
- states the name of the peer it dials, and admits the names it accepts;
- imposes a deadline and a rate limit on handshakes, as p2p does;
- lets no other party see the signer's outputs, since the hedge is the hash of a signature; the keeper of a remote signer sees them;
- erases the state of its generator, along with any buffer a key is encoded into or decoded from;
- keeps [the duties that come with the library for P-521](../handshake/README.md#duties-that-come-with-fastp).

The specification lists [all duties of the caller](../../specs/pq-links.md#duties-of-the-caller).

## Correspondence with the specification

| Part of the specification | Item |
|-|-|
| Whole-key form | `identity::{PrivateKey, PublicKey, Signature}` |
| Digest form | `identity::{NamedKey, Name, NamedSignature}` |
| Hedge, first flight, bounds on frames | `frames` |
| Order of frames, draws, transcript | `Hybrid`, and `Links` over the record layer |

## Verification

| Item | Evidence |
|-|-|
| `identity.rs`, `frames.rs` | [refinement proof](../../lean/TIES.md#peer-links-on-commonwares-streams): at all three parameter sets the calls on keys, names and signatures compute both forms of identity, the checks return on all bytes, the signer is read from each value long enough to carry a key and the call panics on a shorter one (decoding and signing give none), making a key panics only if a loop of FIPS 204 passes its bound, a signature leaves only if it verifies under the signer's own key and no fault was marked when the call began, and the hedge, the first flight and the bounds on frames are the specification's. No bound of the game is carried. mutants.tsv lists changes of the source that test the proof |
| `Hybrid` as the identity of the steps | [refinement proof](../../lean/TIES.md#peer-links-on-commonwares-streams), on a reading by hand of its four calls: at ML-DSA-65 each step, and each signing for another use, replies as the honest party of the game while no fault is marked. `tests/twin.rs` tests the calls against the plain identity of chain-handshake, and `tests/laws.rs` tests name, length and check at all sets against the text of the proof's premise |
| `identity/library.rs`, `stream.rs` | Tested, not proved: the library's traits, decoding with its lengths, the atomic fault mark and its panics, the order of sends and reads, the Syn and the sizes passed to `frames.rs`, and the draw from source and clock. Signatures are checked against three stock verifiers, handshakes against the test vectors, and the mark against a corrupted key. `tests/twin.rs` compares keys, verdicts, frames, refusals and a record with a second implementation of the same rules, which is not independent of the crate |
| Secrets | [`ct.sh`](../../code/ct.sh), run on the demos as `bash code/ct.sh -C commonware chain-links chain-handshake` from the parent of `commonware/`, tracks the identity keys in this crate and the draws in chain-handshake. The stored runs of the mutants do not cover the present source. `tests/stack.rs` inspects the stack after a key is generated, drawn or decoded, after the hedge is formed, while each side waits after its draw, after a dial that cannot send its Ack, and after a dial and a listen through `links` that complete successfully ([`tests/mutants.tsv`](tests/mutants.tsv) lists the changes it rejects). It asserts the wipe itself after key generation and after forming the hedge, and elsewhere that no piece of a secret stays. `tests/freed.rs` searches freed blocks for the hedge, the signature behind it, the seed and the secret key |

The refinement proof is valid only up to fixed lengths. In the calls that deal with keys, names and signatures, namespaces and messages may reach 2^30 bytes. The claim about the bounds on frames takes signatures of at most 2^16 bytes. In the claims about the steps, the limit is 2^16 bytes for namespaces and dialed names and 2^18 bytes for namespaces and messages of other uses ([length bounds](../../lean/BOUNDS.md#s78)). SampleInBall consumes at most 256 bytes in both the model and the code, and a verifier treats as invalid any signature whose challenge needs more ([bound on bytes](../../lean/BOUNDS.md#s4)). A signer that overruns this bound or 1,000 attempts produces no signature, at which point the code panics. The claims about the handshake steps and about the hedge take as a premise that the signer answers ([signer bound](../../lean/BOUNDS.md#s79)). The claims about the steps also carry the premise that each call of ML-KEM-1024 returns, because its sampling loop is not translated ([ML-KEM premise](../../lean/BOUNDS.md#s77)). They take ML-KEM, P-521 and the test on points as any functions that return, ECDH as one that gives a value on each point that passes, and the comparison of confirmations as exact. The proof models no fault of the machine, so it does not show that each signature is made twice, and it reads the cell that keeps a key's expansion as empty or correctly filled.

## Limitations

- An attacker who steals an identity key can impersonate its owner until the peer set drops that name (see [the test](../attacks/tests/handshake_order.rs)).
- Detecting a fault during signing triggers a panic. Like any other panic within a signing operation, it sets a mark, after which every subsequent signing panics. The identity keys use the same mark as the vote keys of [chain-scheme](../scheme).
- No signature verifies under a [blank](../../specs/definitions.md#blank-keys) key. A key whose public half is blank is made with no refusal, then signs nothing and sets the mark.
- The caller must refuse a Hello that carries its own name, which no step tests, and must not accept the classical handshake for any name of these identities.
- The digest form expands the carried key at each check, while clones of a whole key share one expansion. Each key is decoded and expanded anew in the benchmark rows, which time the four steps without the `Hybrid` wrappers.
- Because the code that produces and checks the signature behind the hedge treats signatures as public, timing at the start of a handshake can reveal parts of that signature. This crate's identities wipe their copies of it on a best-effort basis, unless a panic interrupts the signing; another signer used under `Hybrid` can leave copies behind.
- After forming the hedge and after each step, `Hybrid` makes a best-effort overwrite of 64 KiB of stack. [`links`](src/stream.rs) also overwrites 64 KiB after each poll of a dial or a listen; during the final poll, the session key passes to the record layer. The wipe does not reach the record layer's keys, and a caller that places `Hybrid` beneath a record layer is responsible for wiping these frames itself. When a generator is used as the source, the entropy remains in its state.
- Once a key is generated, 640 KiB of stack (1 MiB under debug assertions) is overwritten as a best effort, which requires the thread to have that much stack. A build without debug assertions that leaves mldsa, or the crate that generates the key, unoptimized is not covered.
- Any protocol signing a 32-byte digest under an identity key depends on collision resistance at that length.

## See also

[Page](../../ideas/chain/commonware.md), [specification](../../specs/pq-links.md), [proof](../../proofs/pq-links.md), [refinement proof](../../lean/TIES.md#peer-links-on-commonwares-streams).
