# glaze-helped: the helpers-ahead protocol

The module implements a second protocol, helpers ahead, on top of the key generation of [this crate](../../README.md). Before any message is signed, 2f + 1 holders set up a pool for f + 1 named signers. The f holders who are not named leave deposits with the coordinator before going offline, and when the time comes to sign, the named signers do so without them. The protocol exists in two forms, plain and with a secret first coin. Both forms are implemented for seventeen settings ranging from 3 of 5 up to 9 of 17, with ramp, triangle and stock keys (9 of 17 has no ramp; see the limitations below). The parameter sets for them are defined in `src/rows.rs` (`rows::ahead`). [The page](../../../../../ideas/test-hidden/pingo-helpers-ahead.md) explains the idea, [the proof](../../../../../proofs/pingo-helpers-ahead.md) makes the security argument, [a second proof](../../../../../proofs/pingo-helpers-ahead-as-specified.md) carries it to the specified form, and [the specification](../../../../../specs/glaze-helped-ahead.md) lists the steps. The correspondence table below is ordered by section of the specification.

## Caller's duties

The caller inherits the assumptions of the crate and keeps all obligations that [pingo](../../../shared/README.md#obligations-of-the-calling-program) sets out for its plain form: descriptions, long-term seeds stored with their did, fresh bytes, runs, strings on disk, the naming of a kid, the kid for `verify`, builds, pools and memory. The first three duties in [the crate's list](../../README.md#obligations-of-the-caller) also apply here, with `Plan::ahead` and with the number in the bytes of `ahead::Pool::name`, and so do the duties to enter each description for one group only and to use each coordinator for a single pool, with one call of `named` before its other steps. Beyond them, the caller must:

- pick holders and signers (`Store::key`), and limit series, blocks, attempts and pools to the memory that duty 7 of the specification counts;
- call `approve` only on an `ahead::Approval` whose did, kid, both sets and party were read from a record belonging to the application itself, take the did from the trusted description and in no case from a `Group` or a store, let no approval outlive a restart, and never use any bytes of a signature as a seed or identifier;
- run the steps on a pool in turn, one call at a time and all within one process, since two calls that race give two proofs and two Opens under one screen, and so reveal the blind; and never store, copy or resume a pool;
- close a block whenever it fails to reach the end of Answer;
- at a helper, which needs no approval, drop deposits as soon as the link has delivered them.

[The sample calling program](../../tests/common/host.rs) includes [a part for this protocol](../../tests/common/host_ahead.rs).

## Running and benchmarking

    cargo run --release -p glaze-helped --example ahead -- stock 9 5          # ramp | triangle | stock, N, signers
    cargo bench -p glaze-helped --bench rows -- 5-of-9 form=coin key=ramp     # or form=plain

## Correspondence with the specification

| Part of the specification | Code |
|-|-|
| Parameter sets and description (sections 2, 3) | `rows::{LATER, ahead}`, `Plan::ahead` |
| The second field; shared values, places and deposits (2, 4) | `binary`; `values` |
| The engine for the powers (5); relation and foldings (6) | `powers`; `fold` |
| The pool (7) | `Pool::{name, start, engines, roots_due, roots, toss, echo, ready}` |
| Blocks (7) | `Pool::{commit, ahead, approve, score, prove, coin, second, open, answer, close}` |
| The coordinator (7) | `Coordinator` |

## Formal verification

The module has a Lean translation. A refinement proof spread over [Ahead.lean](../../../../../lean/ties/Refine/PingoHelped/Ahead.lean) and [AheadKeys.lean](../../../../../lean/ties/Refine/PingoHelped/AheadKeys.lean) shows that the module computes, without panicking, a Lean text of sections 4 through 7 of the specification, and [AheadTraces.lean](../../../../../lean/ties/Refine/PingoHelped/AheadTraces.lean) lifts single use to sequences of calls. The result is stated for 64-bit words and for the twelve settings of this form whose parameter sets helpers online also use. The proof reaches that text and no further, and no security game is attached to the text. No theorem bounds an adversary, asserts that pads cancel, or asserts that honest runs pass. Two bounds also underlie the theorems. SampleInBall reads at most 256 bytes of the hash stream, in the code as in the text, and the verifier of desk keeps to the same limit ([bound on bytes](../../../../../lean/BOUNDS.md#s4)). The claims on the crate's own calls assume that the rounding shared with Pingo returns within 2^56 turns ([bound on steps](../../../../../lean/BOUNDS.md#s38)). A list of the theorems follows.

| Rust | Theorem | What it says |
|-|-|-|
| `binary::Big`, `fold` | fields | The calls are the operations of the second field, and the claim, both foldings and both checks of section 6, on values in stated ranges. |
| `binary`, `values`, `powers` | deposits | A holder's values are those of Table 4 under hand pads, and the engine for the powers on any bytes, and its relay on any T messages at least as long as its offset, give the message or refusal of section 5. |
| `Pool` | session | If the engine for coins, draws, rotation and steering compute some functions in stated ranges, each call but `stored`, on any bytes and in any order, gives the reply or refusal of the text of section 7, unless a call below it or the draw of a score does not end. The crate's own calls meet this on the terms of the online form. |
| the text of section 7 | rules | On one ready pool each of the eight steps of a block replies only after the step before it, Reveal binds the digest of the approved message, and Prove spends its series. The clauses are on single calls, these steps with `ahead` and `close`, and none covers Coin in the plain form. |
| sequences of calls on `Pool` | traces | On the terms of session, over each sequence of calls on a pool that `name` gives, each of the eight steps replies at most once on a block, and Prove replies at most once in a series. The steps from Score on reply only after `approve` has replied on this block, on an approval that names the did of the key's group, kid, both sets and the party. A sequence runs on one value of the pool, so nothing is said across copies. No witness reaches a reply of a signer in the code. |
| `Coordinator` | desk | On blocks that it committed and any replies, each call but `order` and `names` gives the value or refusal of the text (`scored`, `opened` and `answered` once it holds the sums of deposits, `opened` if the two laws on floats of the online form hold and the rotations of the call end and are not void, `answered` on a group that holds the matrix and t1 of its key and a fraction below q), and Algorithm 8 of FIPS 204, from the digest of the session, accepts each signature that it gives if ExpandA (cut at 336 candidates for each entry) gives this matrix on the key's seed. |
| `Pool` and `Coordinator` on `key` and `keygen` | composed | A loaded key meets the premises of session on the terms of the online form, and a coordinator on a verified group those of desk on coordinator, steering and group. No witness reaches such a key or coordinator. |

The theorems are stated over the parameter sets of helpers online. Of the seventeen settings of this form, only the twelve named above are among them. Outside their scope are the five parameter sets that only helpers ahead uses, rounds 2 to 5 of key generation on dealt masks, `Session::{content, view}`, and the items listed in the crate's README. The claims on single calls also hold on copied pools and on repeated bytes, so they give no protection there.

## Tests

- The stock verifiers accept the signatures from complete runs of both forms: on generated keys, with the engines, for four parameter sets up to 5 of 9 (`tests/ahead_session.rs`); and on keys and coins from a dealer, for the five parameter sets unique to this form (`ahead_rows.rs`, with 9 of 17 in an ignored test).
- [A second program](../../../../../specs/reference/glaze_helped_ahead.py) forms single messages of both forms again from given keys and proofs (`bash check.sh reference glaze-ahead`).
- [The replay in the crate](../../reference) reproduces, on honest messages, the complete runs of the test vectors (`bash check.sh reference helped-ahead helped-ahead-steps`).
- Each row of the input tables is refused, in a test whose control is a twin input that passes (`ahead_refusals.rs`, `ahead_blocks.rs`; a flag simulates a void rotation). Altered messages trigger no panic (`ahead_hostile.rs`).
- False scores, bits and sums open nothing that is encrypted, and false powers end the pool; for each case the control is a twin run without the corresponding rule. False coins and deposits open nothing either, with no such twin run, and only the test vectors pin the term that tests the coin and most labels (`ahead_cheats.rs`).
- Tests exercise the caller's duties on the sample calling program (`ahead_host.rs`), and the `ahead-` rows of `tests/mutants.tsv` record changes to the code that the tests catch.

## Limitations

These add to the limitations of the crate on keys, seeds, features and the calling program.

- Any f + 1 stores suffice to compute the key, one corruption past the tolerated number reveals a pool's masks, and one honest approval is sufficient for a signature. On a triangle, signing is open to only 3 x 2^(f - 1) sets of signers.
- No co-signer stops a copied signer, or one whose bytes repeat at `name` and `roots`, and this form has no gate of an idle signer that could. Two answers on one nonce leak a share. Two proofs, two Opens or two Answers in one series reveal entries, the blind or the screen, and two runs of Coin reveal the coin prematurely. Bytes of `name` that repeat at all honest holders reveal the blind and each coin, in the form with a secret coin even without any message. Knowledge of the blind or of a coin lets a false score pass.
- A pool is usable by one set of signers, and losing any of them, or the coordinator, loses the pool; each pool ties up megabytes at the coordinator. A false deposit spoils its series or pool and identifies nobody.
- Quantum queries and strong unforgeability lie outside the claims. Adaptive corruption is handled at the cost of guessing the corrupt set. For the forgery claim, one long-term seed may be shared by several descriptions, within the four rules that the crate's README lists ([proof](../../../../../proofs/pingo-helpers-ahead-as-specified.md#2-other-descriptions-and-adaptive-corruption)).
- The crate offers no ramp for 9 of 17, which needs a centre. Memory use matches the count in duty 7 of the specification. In a pool, a memory shortfall is refused only for the long vectors of the engine's check. Elsewhere it ends the process without wiping.
- In one run of both forms on a ramp at 3 of 5, on x86-64 and x86-64-v3, `bash ct.sh glaze-helped` detected no branch, address or division that depends on a secret. The finding also takes in refusals at the Verdict of each engine, at Echo, at Ready and at each step of a block (most in one form only), on a foreign approval, and where a false proof, coin, second part or Open opens nothing. The code here inherits [the limits of pingo](../../../shared/README.md#limitations) on floating point, checks for overflow and timing leaks. When a score is drawn a second time, the verdict on that draw is opened. This happens with chance 2^-87, and the verdict reads only words that are discarded afterwards.
- Wiping is done on a best-effort basis. The box that holds both engines has unset bytes, which retain old stack contents, so each round wipes it completely (`tests/freed.rs`). A test searches freed memory for 41 kinds of secrets after a complete run, and after a short or altered request at each step other than some rounds of the engines (`ahead_wipes.rs`). The search uses 16 bytes of some values of each kind, so shorter blocks go unnoticed. The test marks no value inside the engine for coins and no encryption key, and it marks few of the values that a step converts in place into its message.
- `View` and `fold::Shown` hold borrows, and the steps contain the hooks of the feature `lab`.
