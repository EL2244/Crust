# nilas

The crate implements Nilas following the definition in [specs/nilas.md](../../specs/nilas.md). The other files on Nilas are the [page](../../ideas/test-skipped/nilas.md), the [specification](../../specs/nilas.md), the [proof](../../proofs/nilas.md), the [Lean statement](../../lean/Nilas/Statement) and the [benchmark rows](../../benchmarks/designs/nilas.md).

## Overview

Exactly T of N parties generate a short-lived ML-DSA-65 key by adding up fresh Gaussian shares. Each party next *vouches* for the key: it signs the key's statement under its own identity key. Signing by the T parties runs in two rounds and has no rejection test. Without the test, each response leaks a small amount of information about the signer's share, so each signer meters how much its share has leaked and stops once it reaches a budget. [proofs/nilas.md](../../proofs/nilas.md) carries the security proof.

## Usage

    cargo run --release -p nilas --example demo
    cargo test -p nilas
    cargo run --release -p nilas --example cheat 17
    cargo bench -p nilas --bench rows -- 17-of-25
    bash check.sh reference nilas

## Interface

Each protocol step comes with two calls: one for the party, and one through which the coordinator processes the replies.

| Step | Party | Coordinator, on the replies |
|-|-|-|
| Offer | `Offer::new` | `Opening::new` |
| Open | `terms_of`, `signers_of`, `Offer::open` | `Opening::finish` |
| Finish | `Opened::finish`, `Statement::load` (in the process of the identity key), `Statement::vouch` | `Key::certificate` |
| Commit | `Opened::commit`, `Signer::commit` | `Key::reveal` |
| Reveal | `message_of`, `Signer::reveal` | `Session::answer` |
| Answer | `Signer::answer` | `Key::combine`, `blame::plausible` |
| Verify | `certificate::check` once a key, `Certified::verify` | |

Internally the crate is split into the modules `suite` and `params` (constants), `hash` (the oracles), `draw` (sampler), `vector` (rotations, rounding, packing), `commit`, `challenge`, `ledger` and `list`. Calls named `accepts` test one reply each, as it arrives, and also return false for a wrong group, key or place. The method `kid` of `Opened`, `Signer`, `Opening` and `Key` returns the name of their key. The sum is left out of this name: signers that received different sums get the same name and can hold different keys. `tests/common/mod.rs` demonstrates the way steps share a round.

## Assumptions and caller obligations

The security argument assumes random oracles, the hardness of the MLWE, SelfTargetMSIS and MSIS problems of ML-DSA-65, and unforgeable identity keys. The adversary may corrupt the coordinator, the network and all parties other than one signer.

All of the caller's obligations are listed in the specification together with the proof tables it names as binding, most of them in [section 7 of the specification](../../specs/nilas.md#7-what-an-implementation-must-ensure). The caller

- provides fresh uniform seeds, does not disclose them, wipes each seed once `Offer::new` or `commit` has returned (these calls borrow the seed and wipe only their own copy), and never persists, copies or restores any value of the module `party`,
- stores `lasting` and the seed of its identity key under a digest that it tests at each load ([stores](../../specs/definitions.md#stores)),
- never moves a nonce away from the signer that created it, since a step consumes the nonce's value even when the step refuses,
- if it maintains the count of openings described below, declines an offer, before it calls the store, whenever it already holds a run under that offer's digest, and forgets a digest only in the very operation that erases all that is filed under the digest's run, because the crate ties a nonce to its signer through `kid` and place only ([premise C4](../../proofs/short-keys-count.md#1-model)),
- draws seeds from a source whose state is held outside the memory of runs and does not give earlier seeds again to whoever reads it (with `lasting`, such seeds rebuild an erased run),
- keeps the specification's count of openings in a monotonic store whenever it cannot exclude a rollback to an older state, and then
  - preserves the count at least up to the list's last date, and afterwards drops it only under a persistent mark on `lid`, following [the tables on the count](../../proofs/resets-short-keys.md#9-the-hosts-count),
  - uses the run for no other step, and puts the reply in no cache, before the store has accepted,
  - ends the run if the count is missing or differs, if the store refuses for any other reason, or if a call returns no answer,
  - increments the count only once the step has returned its reply and before the reply goes out, and erases any reply it withholds,
- makes offers to known requesters only and at a bounded rate, since the bound grows with their number, and refuses a Commit, dropping nothing, once the run holds twice as many unrevealed nonces as the parameter set permits concurrent sessions,
- lets a run serve only the authenticated requester of its offer, creates at most one offer or nonce under each name a requester provides (names are scoped to the requester), replies to a duplicate request from a cache or discards it, never passes a refusal on as an empty reply, and checks that the list and matrix named in an offer request match its own,
- initiates an offer only at the place of its own identity key, keeps that key in a separate process, and hands to `Statement::load` in that process nothing but the bytes of the statements of its own runs, together with their group and place, over a link that only it can write to, even once a run has been read,
- binds each approval to one run, for one Reveal, and files runs and approvals under the list's hash, the party's index and the name that its own `Opened::kid` or `Signer::kid` returns, never under the public key or under a name the coordinator reports,
- links a run to a certificate only when the certificate passes `check` on the run's own list and `certificate::statement`, applied to this list and all its fields, equals the bytes of the run's `Statement`; links it to a credential of a root, which names no signer, only when the credential passes and contains the list, key and terms of this `Statement`; and takes a key to be the group's only from a passing certificate, never from its own `Statement`,
- gives approval to its own terms and messages by handing them to `open` and `reveal`, which compare them with the request, and sets bounds on the span and the first date of terms,
- allows no other signer of the identity key, `ext::sign` among them, to sign anything besides the `Statement` of one of the party's own runs under the contexts `nilas/vouch` and `nilas-87/vouch`, since one list decodes for both parameter sets (`Identity::sign` refuses both), and lets the key serve no interface that takes `mu` or a formatted message from outside,
- drops a run together with its nonces when its key reaches its last date, when its vouch is refused, once no nonce can pass for budget, and after an abort that ends the run, and drops an unopened `Offer` after the time shared by parties and coordinators,
- keeps in its own settings the deployment's `domain`, which no adversary chose, constructs each `Group` through `Group::new` (no bound applies to `Group::of` on a list in which a key appears twice), and never writes to a field of a `List`,
- as coordinator, files any offer under the group it was made for, samples each salt uniformly and anew once all T offers or commitments are in, sends identical bytes to all signers, resends a request byte for byte (a fresh salt calls for fresh offers or nonces), accepts only replies that are authentic and bound to its own requests, treats a refusal as silence, and falls back to new offers if it loses its state,
- as coordinator, so that [the bounds on progress](../../proofs/nilas-progress.md#4-progress-to-a-signature) apply, obeys the scheduling rules R1 to R4 (no second Reveal under a key before its first session has been combined, no drop of a key, where deadlines are set, before the deadlines of key generation and of the first session have passed, offers kept in stock for over the window, twice the delay and two round trips (one round trip with no rate), and renewed one round trip early, as soon as the window allows, by a request that makes no party busy, long lifetimes without deadlines), runs keys one after another if it has deadlines, and otherwise tests each reply as it arrives, starts a key exactly when T parties are not busy and have offers in stock, and creates no further session under a key after a failure that identifies no party,
- as coordinator, keeps count of the Commits it has requested and requests none past the parameter set's caps on nonces and on unrevealed nonces, asks for a Commit apart from Open only after that party's reply to Open is in, combines each answered session, calls `Key::fits` on the session's own key prior to an Answer and, if it returns false, sends no Answer, retires the key and sets no party aside, and sends a Reveal only when `Key::room_beside` permits it, each session awaiting responses fits beside one more, and, except where the Reveal goes out together with Finish, all vouches are in,
- as coordinator, regards a session as permanently open when `Key::combine` has returned an error that identifies no party, because such an error charges nothing,
- gives verifiers an authentic member list (in which T keys mean T holders) and a clock, has them keep each `Certified` value whole where the adversary cannot write and test the free bytes of its terms, and has them compare the matrix seed when two deployments share a list.

## Verification

The source is translated into Lean ([translation](../../lean/ties/Rust/Nilas)); [`lean/ties/Refine/Nilas`](../../lean/ties/Refine/Nilas) holds the refinement proofs from code to model.

| Rust | Theorem | What it says |
|-|-|-|
| the public calls of `party`, `coordinator`, `certificate` and the parts | `refines` | for all answers of the hashes, each step returns on all bytes from other parties, for values that the crate made, and gives the model's reply, refusal and state on the decoded bytes, or refuses bytes that do not decode and terms or a message other than the application's; a step under another group refuses and blames nobody (`Statement::vouch` tests the list and not the matrix); the parts need their stated lengths; `Opening::finish` and `Key::combine` need the standard's hashes, with samplers that end |
| the game played on these calls | `carried`, `secure`, `secureRules`, `secureAtRows`, `coinsUnseen` | with the hashes as random oracles and a uniform matrix, a forgery against the code by a classical or quantum adversary is bounded as in the model, at one threshold and in one deployment, plus 2^-256 for each identity key; the game runs the identity calls (for other strings, the inner call of `Identity::sign`, which tests no context), and a corruption reveals all keys, seeds, draws and signing coins but those of a call that gave no nonce or no signature |
| the same game, second bound | `secureU`, `secureStockU`, `listsTested` | one term of MLWE on a Gaussian secret for each Offer, which is an assumption of its own, and SelfTargetMSIS once for each identity key, since the verifier refuses a list that holds a key twice |
| the first game, with the public `Identity::sign` | `publicSame`, `publicAtRows` | the bounds of `secureAtRows` hold for a calling program that passes each context and message to the public call with no test of its own |
| the first game, on the bytes of `G` | `rawCarried`, `rawSecure`, `rawPlays`, `rawReal` | the classical bound of `secureAtRows`, and that of `secureRules` at one private call more for each call, hold when `G` is one random function from a label and an input to bytes (uniform, except that no polynomial of a share's pad runs out of its six blocks), which the crate reads as `hash` does and the adversary reads under any label; on the bytes of cSHAKE256 its table is that of the crate's own hashes; this game is not joined to leaks or to draws from seeds, and states no quantum figure |
| the reductions of both bounds | `codeSolvers`, `codeCuts` | around a quantum adversary of the first game they are quantum programs; calls are counted and gates are not, and the private random functions, the memory of the tables and the draws at a corruption are not priced |
| the draws from seeds | `seeded`, `seededAtRowsQuantum`, `seededStock`, `seededSolvers` | with the two streams of draws as random oracles, both bounds hold, classical and quantum and with FIPS 204 identity keys, if all Offers have uniform hidden seeds, or all have a secret `lasting` and seeds that do not repeat, in one domain |
| the game with leaks of single runs | `leakCarried`, `leakSecureStock`, `leakSecureU` | the model's bounds hold, on fresh draws, when the adversary may also read a run's seeds, share, nonces and `lasting` (not the identity key or the coins of the vouch), for a signer with no finished run on the certified string or with one that never leaked (for the second bound, with no leaked run) |
| the three games, with `Statement::load` before each vouch | `apart` | a calling program that reads each statement from its bytes, as a process that holds the identity key apart does, serves each adversary as the calling program of each game does, on an ideal link, so all bounds hold for it |
| `ext` with FIPS 204 | `stockCalls`, `secureStock`, `forgersSolve` | the term of each identity key is a forgery against the standard's ML-DSA-65 or ML-DSA-87, and at ML-DSA-65 one on ideal draws |
| `coordinator` with the verifier | `outputs`, `unended`, `honestSigns`, `laterSigns`, `hostSigns` | each certificate and signature that the coordinator gives passes the verifier, honest sessions with small noise sign, later ones under the caps on nonces and Reveals if the ledgers have room, and an honest run of the game signs with positive chance |
| `hash`, `ext` | `hashes`, `bodiesRun` | the bodies are SHAKE256, cSHAKE256, rejection sampling, ExpandA and ML-DSA of FIPS 204, stock under a group's key and with the test on [blank](../../specs/definitions.md#blank-keys) keys in key generation and under listed keys, and the claims of `refines` hold with them |

The claims of `refines` on `Opening::finish` and `Key::combine`, and those on honest runs, depend on two premises: ExpandA needs no more than 336 triples for each entry of the matrix, and SampleInBall needs no more than 256 bytes of its stream for the challenge, as many as the code reads ([bounds on steps](../../lean/BOUNDS.md#s29)). `unended` describes what the crate does beyond them, a case that no seed or challenge is expected to reach on random answers. The bounds assume neither premise. In their games SampleInBall reads 256 bytes and keeps a lighter challenge if these run out ([challenge bytes](../../lean/BOUNDS.md#s3)). The game on the bytes of `G` (`rawCarried`, `rawSecure`) draws each value under `nilas/share` among those that fill each of the six polynomials of a share's pad within its six blocks of 168 bytes, and `rawPlays` takes this as a premise ([pad blocks](../../lean/BOUNDS.md#s99)). No term covers a value of `G` on which a polynomial would run out; on such a value the crate fills the rest with zeros.

The proofs do not cover the compiler, the translators and their models of the standard library, timing and wiping. Also outside them are the calling program's use of `kid`, Rust's rule that a value without `Clone` is used once, a source that repeats a hidden seed, weak coins for identity keys, vouches that `Statement::vouch` does not sign on a statement of the party's own Finish, a signer outside the crate, the link to the process that holds the identity key, and the probability that the public test refuses an honest response. In `mutants.tsv` are the code changes that the proofs reject, marked kill, along with two harmless ones that they accept, marked pass; [`tests/mutants.tsv`](tests/mutants.tsv) lists the changes that the tests reject.

## Limitations

- A cloned running process can answer twice on one nonce, leaking its share. A seed repeated at two offers under one list exposes the key, and a seed repeated across two domains exposes it at the offers.
- If a calling program invokes `Statement::vouch` inside the process of a run, the identity key stays in that process, where reading the process discloses the key. The specification mandates a separate process, in which `Statement::load` first reads the statement.
- Because a share's pad is drawn by rejection sampling, its timing shows which candidates were skipped. Signing a vouch has the same timing leak for its refused attempts, as noted in [mldsa](../common/mldsa/README.md).
- As everywhere in [the code](../README.md), wiping misses registers and any copies the caller makes. A reply occupies one block, which the caller wipes if the reply is not sent. A caller that joins replies allocates a block of the full size and wipes the parts, and [a test](tests/wipe.rs) checks freed blocks for any part of a reply.
- Every key depends on all T signers and their memory, and losing a signer makes a new key necessary.
- Up to 1 percent of honest sessions fail and are run again. The strongest cheating strategy found that stays inside the public test pushes this to between 0.9 and 4.4 percent, depending on the threshold ([simulation](../calc/short-keys/failures.py) of both), without anyone being identified.
- A session that is revealed but never answered holds back the worst-case charge, [2,402 units](../../specs/nilas.md#5-signing) of budget, which is the mean charge of about 49 sessions.
- Until the last date of a key, no revocation takes place.
