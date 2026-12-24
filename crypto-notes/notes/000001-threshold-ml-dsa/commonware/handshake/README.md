# chain-handshake

chain-handshake is a three-message authenticated key exchange in which both parties sign a key exchange over a composite KEM (ML-KEM-1024 and ECDH on P-521). The code is organized as plain functions from bytes to bytes. The crate implements the [specification](../../specs/pq-links.md), and its security proof is [proofs/pq-links.md](../../proofs/pq-links.md). The handshake runs over Commonware's streams in [chain-links](../links).

## Assumptions

The adversary has control of the network, may corrupt identities at any moment and may be quantum. The caller is bound by the [duties](../../specs/pq-links.md#duties-of-the-caller) listed in the specification. In particular, each draw needs fresh entropy, each state is given one message, and the three labels for listener, dialer and hedge are used for nothing else.

## Running

    cargo run --release -p chain-handshake --example demo
    cargo test -p chain-handshake -p chain-links
    bash handshake/model/check.sh        # needs tamarin-prover 1.12 with Maude 3.5.1
    java -cp bcprov-jdk18on-1.85.2.jar handshake/vectors/Bouncy.java handshake/vectors/composite.txt   # optional

Adversarial tests are in [links/tests/steps.rs](../links/tests/steps.rs), which repeats them for every kind of identity.

## Layout

This table shows which functions implement which steps of the specification.

| Step of the specification | Function |
|-|-|
| Composite.Gen, Enc, Dec | `composite::{generate, encapsulate, decapsulate}` |
| Keys, draws, names, hedge | `hash` |
| frame, IdSign, IdVerify | `forms` |
| DialStart, ListenStart, DialEnd, ListenEnd | `dial_start, listen_start, dial_end, listen_end` |

ML-KEM comes from the ml-kem crate, and P-521 from [fastp](../../../000002-fast-p521-p384/code/small/rust/README.md), the crate of note 000002, with its assembly and on the backend that it detects. That note [proves](../../../000002-fast-p521-p384/code/small/rust/README.md#proofs) in Lean, on stated premises, what `new`, `public_key`, `ecdh` and `check_point` return on all inputs. With assembly, the theorem on `check_point` has [one more premise](../../../000002-fast-p521-p384/proofs/NistP/Small/Aeneas/README.md#statements-to-read), which is derived on AArch64 alone, backend by backend, and which no theorem on a whole build discharges. These theorems leave out detection, which is read from the IR of the Linux build alone. The note's statements on timing and clearing read the assembly and, in listed cases, the IR that rustc 1.89 emits before optimisation. The runs that build the peer's tables have a proof of timing in the portable code alone. The code that the compiler emits has no proof, and [fastp's tests of a build](../../../000002-fast-p521-p384/code/small/rust/README.md#tests) do not run on this crate. No theorem joins these results to the refinement proof below. The map from a draw to a scalar and the test of a point's first byte are in `ext`.

## Duties that come with fastp

`ext` makes the tables of the curve at the first call and keeps them (320 KiB, once more for each thread that arrives meanwhile). It gives each call a work area of its own on the heap, leaves the detected features as they are, and takes the seed of `ecdh` from the last 32 bytes of the draw. If `ecdh` fails, the step refuses as it does for a point that fails the test, and if `new` or `public_key` fails, it panics. [The other duties](../../../000002-fast-p521-p384/code/small/rust/README.md#what-the-caller-does) stay with the program:

- *Build.* The profiles of a workspace do not follow its crates. Optimise fastp and this crate, turn overflow checks off for fastp, as [Cargo.toml](../Cargo.toml) does, and keep [the rules](../../../000002-fast-p521-p384/code/small/rust/README.md#building) on x18, SVE, SafeStack and tests of each build. On AArch64, [join.sh](../../../000002-fast-p521-p384/code/parts/join.sh) runs once before the first build; the present source has not been built there.
- *Processors.* Disable speculative store bypass where [the table of processors](../../../000002-fast-p521-p384/code/small/README.md#what-the-caller-does) asks for it, which no call here does. Where [detection](../../../000002-fast-p521-p384/code/small/rust/README.md#choosing-the-backend) finds nothing or the target has no assembly, as on Windows, the portable code runs, which the table advises against on some cores, and without detection AArch64 runs without DIT. On cores where it detects DIT, fastp sets it except while it reads the seed and writes the peer's tables, and the map from the draw runs without it. On Neoverse V2, threads keep the length of SVE vectors.
- *Signals.* No wipe reaches [an alternate signal stack](../../../000002-fast-p521-p384/code/small/README.md#clearing): block signals around the steps, or clear it.
- *Seeds.* A seed serves one call, is independent of the key and unknown to the peer. Here both come from one stream of SHAKE256 or KMAC, which [hop 0](../../proofs/pq-links.md#proofs) pays for. The steps keep these rules while draws stay secret and do not repeat, and no state is copied. A program that calls `composite` itself decapsulates once under a key and uses coins once.

## Verification

| Item | Evidence |
|-|-|
| The protocol | [paper proof](../../proofs/pq-links.md); [Lean](../../lean/Channels/Main.lean), with [P-521](../../lean/Channels/P521.lean) as the standards define it and not as fastp computes it; [Tamarin model](model/handshake.spthy), which has only the digest form of names and, in its runs with a known random source, forms one hedge for each namespace where the specification and the code form one for each identity, with the controls in [expected.txt](model/expected.txt) |
| `steps`, `composite`, `hash`, `forms`, `ext` | [refinement proof](../../lean/TIES.md#peer-links) of the four steps, of `composite` and of `Stock`, with ML-DSA-65 as the only parameter set; `ext` is not translated, and the proof takes its ML-KEM, P-521 and test on points as any functions that return, its ECDH as one that gives a value on each point that passes, and its comparison as exact (mutants.tsv lists changes that must break it; the stored run does not cover the present source); [vectors of the handshake](vectors/handshake.txt), and [vectors of the composite](vectors/composite.txt), which [a second program](vectors/composite.py) prints and [a third](vectors/Bouncy.java) checks against Bouncy Castle, in both directions except at the edges of the draw; `tests/composite.rs` tries malformed points, the edges of the draw and its carries, and `tests/curve.rs` notes the scalar and the seed that `ecdh` gets and makes it fail ([changes that tests must catch](tests/mutants.tsv)) |
| `scalar` in `ext` | [Lean](../../lean/Channels/Scalar.lean), on [a reading by hand](../../lean/Channels/Statement/Scalar.lean) of the function on machine words: on all draws it returns the bytes of Scalar, the private key of FIPS 186-5, A.2.1. The reading is trusted, no theorem joins it to the refinement proof, and it says nothing of timing. It prints [vectors](vectors/scalar.txt) for `tests/curve.rs` and `tests/scalar.rs`, which compare the key that `ecdh` gets and the public point, and [a script](../../lean/run/scalar.sh) compares them, its table and the lines that it quotes with the crate. The rest of `ext` is not proved |
| Secrets, altered messages | [ct.sh](../../code/ct.sh) on the demo (`bash code/ct.sh -C commonware chain-handshake`, from the folder of the note), which lists branches and addresses inside outside crates such as fastp, on the backend that it detects under Valgrind, and does not fail on them, and `tests/hostile.rs`; `tests/stack.rs` reads the stack after `Stock::new`, after a signing and after each step, `tests/curve.rs` after a call on a draw and after a step whose `ecdh` fails, and `tests/freed.rs` searches freed blocks for entropy, hedge, session key, the dialer's confirmation, spare signatures and a point left in the work area |

The refinement proof relies on a few bounds and premises. ML-DSA's challenge sampler, SampleInBall, reads at most 256 bytes of its hash stream, both in the model and in the code (FIPS 204 allows any bound of at least 221 bytes). If the sampler would read further, a verifier declines the signature and a signer gives up ([bounds](../../lean/BOUNDS.md#s4)). The proof counts on the signer answering within 1,000 signing attempts, and the code panics if none of them succeeds ([bounds](../../lean/BOUNDS.md#s79)). Calls of ML-KEM-1024 are treated as functions that return. The claims therefore do not cover ML-KEM's sampling loop, which has no bound ([bounds](../../lean/BOUNDS.md#s77)). The claims hold for namespaces and dialed names up to 2^16 bytes long, and for namespaces and messages of an identity up to 2^18 bytes long ([bounds](../../lean/BOUNDS.md#s78)).

## Secrets in memory

Wiping is best effort. Since the states, a draw, the session key and `Stock` keep their secrets on the heap, moving them leaves no copy behind. The caller fills the boxes of a draw in place. Each call on the curve overwrites its work area, unless it panics, and a call on a draw also 64 KiB of stack. The only copy of a signature that signing leaves is the one it returns, unless a panic cuts signing short. A caller that forms a hedge must erase its copies of the signature behind it and overwrite the stack that `hash::hedge` used. `Stock::new` ends by overwriting the stack it used, so creating an identity needs 640 KiB of free stack (1,152 KiB for `Stock` and 1 MiB for chain-links with debug assertions). These figures are the wipe sizes that [forms.rs](src/forms.rs) and [identity.rs](../links/src/identity.rs) set. Consider a build with debug assertions off and this crate or mldsa unoptimized. It needs up to about 1.1 MiB, and such a build is not covered. With this crate unoptimized, with debug assertions or without, the work area of 70 KiB passes through a frame and the frames of fastp lie below the wipes, so such a build is not covered either.

## Limitations

- Any dialer that claims an admitted name gets a signature from the listener ([test](../attacks/tests/handshake_order.rs)).
- Names cross the network unencrypted.
- A recorded run can be replayed if the random source, the clock and the peer's message all repeat. The replay is accepted until the clock advances and refused after it has ([tests](../links/tests/steps.rs), [attack](../attacks/tests/links_peers.rs)).
- On a fault that it detects, `Stock` panics without recording the fault, so it signs again with the same key at the next call, and a calling program that catches the panic must drop the key itself. The identities in chain-links record the fault.

## See also

[Page](../../ideas/chain/commonware.md).
