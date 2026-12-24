# glaze-helped, module `dealt`

This module implements the dealt check of [Pingo for helpers and larger groups](../../README.md) at 13 of 25. [The specification](../../../../../specs/glaze-helped-dealt.md) defines the check and the terms used below. The 25 holders all sign, any T_0 of them approve (13 ≤ T_0 ≤ 25), and at most twelve are corrupt. The signature that comes out passes an unmodified FIPS 204 verifier.

At 13 of 25, seeds for all sets of twelve signers would be too numerous. The design instead has each prover deal its masks itself, from keys that it shares with each set of a other holders, for some a from 1 to 6. Random sums show that the prover's values are short; bits dealt in two fields bind the coins to the proofs. Two rows are defined, for cells of 10 and of 11 bits. [The page](../../../../../ideas/test-hidden/pingo-wider-check.md#dealt-masks) explains the construction, and [the proof](../../../../../proofs/pingo-wider-check.md#3-the-dealt-check) why it is secure.

## Requirements on the caller

The assumptions are those of the crate, on Gaussian pieces. A piece is the short part known only to the holder who made it. The caller carries the duties that [the crate's README](../../README.md) lists, other than the choice of the signer set and of the active signers and the two duties on approval from outside: the one on `Outside` and the call of `Coordinator::opened`, which this module does not have. The duty on `Approval` applies: did, kid, set and party come from the application's own record. The caller must also:

- supply 32 fresh bytes to the first call of `coins` (the bytes passed to later calls are ignored), to `link` and to every call of `prove`, and twice 32 bytes to `roots`. Someone who knows the openings of all honest signers in advance knows the toss and can then pass false scores;
- test each build against the vectors. A build with `dealer` enabled replays [vectors/dealt.txt](../../vectors/dealt.txt); a build with no feature replays the two runs among 25 holders on generated keys, [vectors/dealt-generated.txt](../../vectors/dealt-generated.txt). All builds must agree bit for bit on the rotations, matrices and weights they form, since one discrepancy at an honest checker reveals a secret value to a corrupt keeper;
- cap the blocks and attempts in a pool, and close each block that does not reach the end of Answer.

[tests/common/host.rs](../../tests/common/host.rs), the sample calling program, has [a part for this protocol](../../tests/common/host_dealt.rs).

## Running

    cargo run --release -p glaze-helped --example dealt               # 13 of 25; A and BITS may follow
    cargo bench -p glaze-helped --bench dealt -- 13-of-25             # a=1 to 6, cell=10 or 11

## Correspondence with the specification

| Part of the specification | Code |
|-|-|
| Rows and key (sections 3, 4) | `rows::{DEALT_ROWS, Plan::dealt}`, `key::Store::dealt_key`, `groups` |
| Fields (2), deals (5) | `fp`, `gf`; `wedge`, `deal` |
| Coins (6) | `engine` |
| Attempt, relation and folding (7); link (8) | `attempt`, `relation`, `fold`; `link` |
| Name to Ready (9) | `session::Pool::{name, start, coins, roots_due, roots, toss, link, ready}` |
| Commit to Answer (9) | `session::Pool::{commit, ahead, approve, help, score, prove, answer, close}` |
| Names and the coordinator (9) | `names`, `coordinator` |

A build without the feature `dealer` makes only `session` and `coordinator` public.

## Verification

Lean translations cover most of this module. The refinement proofs Refine.PingoHelped.Dealt in [lean/ties/Refine/PingoHelped](../../../../../lean/ties/Refine/PingoHelped) establish that the module computes a Lean text of the specification without panicking. They hold for 64-bit words, both rows for 25 holders, and the build with no feature. [A paper proof](../../../../../proofs/pingo-dealt-as-specified.md#6-the-code) bounds forgery for this text with the hashes modelled as random oracles. The same proof shows that a build returns the text's replies under named premises. The named premises include that `engine`, `make`, `drafts`, `matrix` and rounds 2 to 5 of key generation compute the values of the specification. No bound is proved on the code itself, because no named premise makes the hashes random. The Lean files state no security game for this module, and none of their theorems bounds an adversary. No theorem states that honest parties pass a test or reach a signature, or that a false proof fails.

| Rust | Theorem | What it says |
|-|-|-|
| `fp`, `gf` | fields | On reduced values the operations are those of the four rings of section 2, p is prime, and each residue and each element of K and L has exactly one form as bytes. That K and L are fields is shown [on paper](../../../../../proofs/pingo-dealt-as-specified.md#2-deals). |
| `relation`, `fold`, `link` | proofs | Both readers take any bytes, and points and provers compute the text of sections 7 and 8 in stated ranges (`fold::point` on claims that `push` and then `close` build), unless a stream gives no further value. |
| `deal`, `wedge` (public side), `names` | dealing | `Deal::new` returns for each a from 1 to 6. On any bytes, the lengths, parts, paths, test (T1), points on given drafts, names and window test are those of sections 5 and 9. |
| `attempt` except `matrix`, and score, shape and nonce on these rows | draws | They compute the base's programs with the changes of section 7, with `twist` under a law on floats and the nonce if each rounding ends within 2^56 turns. No law of a value is shown. |
| `session::Pool` | session, ownCalls | Suppose that engine, `make`, `drafts`, `matrix`, draws, rotation and steering compute some functions in stated ranges. Then each call except `stored`, on any bytes and in any order, gives the reply or refusal of the text of section 9, unless a call below it or a draw from a stream does not end. The translated ones meet this premise under a law on floats and if each rounding ends within 2^56 turns. The laws on the other four bind lengths and sizes alone. None of these laws is shown, and no witness goes past Start. |
| the text of section 9 | rules | On one ready pool, each step from Commit to Answer replies at most once on a block, and in order. Reveal binds the approvers and the message digest, which at an approver is its own. |
| sequences of calls on `session::Pool` | traces | On the terms of session, over each sequence of calls on a pool that `name` gives, each of these five steps replies at most once on a block. Score, Prove and Answer reply only after a reply of Reveal on this block, on a set of approvers that passes (A2): of `approve`, with the party in the set and an approval that names the did of the key's group, kid, all 25 holders and the party, or of `help`, with the party outside the set. A sequence runs on one value of the pool, so nothing is said across copies. |
| `coordinator` | desk | On blocks that it committed and on any replies, each call except `names` gives the value or refusal of the text: `coins` if the relay returns, `new` and `scored` on a public part in range, and `answered` on a group that holds the matrix and t1 of its key and a fraction below q (all three premises hold on the group of a record, by keys). FIPS 204 accepts each signature that the coordinator gives on the digest of the session if three conditions hold: the group holds the matrix and t1 of its key, ExpandA (cut at 336 candidates for each entry) gives this matrix, and the challenge has full weight. |
| `Store::dealt_key`, `groups` | keys | It refuses a key of another form, a failed draw and a failed key check. Otherwise it gives the seeds, share and shape of the text, in a key that meets the premises of session. No witness reaches a key. |

These theorems are stated under bounds on steps and bytes, [listed with the rest](../../../../../lean/BOUNDS.md#s38). In the draws and session rows, they assume that each rounding of the nonce ends within 2^56 turns. For a rounding that runs longer, the theorems give no guarantee. The nonce refinements of this module and of Pingo for helpers share Pingo's bounds ([dealt](../../../../../lean/BOUNDS.md#s40), [helped](../../../../../lean/BOUNDS.md#s41)). The coordinator's claim that FIPS 204 accepts is made on the assumption that the challenge reaches its full weight within 256 bytes of stream, the limit that the code sets ([bound](../../../../../lean/BOUNDS.md#s4)).

Not covered by the proofs:

- on dealt masks, the engine with its relay, the secret side of deals (`Deal::{make, drafts}` and the secret side of `wedge`) and the matrix (`Twist::matrix`). This code runs, and the tests below exercise it, but it has not been translated;
- `Pool::stored`, `Coordinator::names`, `Session::view` and the small rows;
- memory exhaustion, timing and wiping;
- the compiler, the translators and the models of library calls.

The crate's README explains how wiped boxes and lists are interpreted. From pingo the module calls the key check, latent, rounding, score and scans, and from [glaze](../../../core) it calls the steering.

## Tests

- Complete runs among 5, 7 and 25 holders (`tests/dealt_session.rs`, `tests/forms/dealt_vectors.rs`) go all the way to the stock verifiers. [Vectors](../../vectors/dealt.txt) pin five of them, and [more vectors](../../vectors/dealt-generated.txt) pin two more runs among 25 holders on generated keys. The build with no features matches those vectors under both integer programs of `Twist::matrix`, on the targets x86-64 and x86-64-v3. `tools/compilers.sh` checks that the runs repeat across Rust versions and build settings, and [a second program](../../reference) replays the five runs of dealt.txt from the specification, on honest messages (`bash check.sh reference helped-dealt`).
- Rows of the input tables are refused one by one, each paired with a twin input that passes (`tests/dealt_refusals.rs`, `dealt_engine.rs`).
- Under false scores, long entries or unequal twins, the encrypted values are not opened, and each case has a twin without the rule (`dealt_cheats.rs`).
- The values in a run are recomputed from the formulas (`dealt_names.rs`, `dealt_values.rs`).
- The tests exercise copies, repeats, altered messages and wiping (`dealt_values.rs`, `dealt_hostile.rs`, `dealt_wipes.rs`, `dealt_freed.rs`).
- On the sample calling program among five holders, the caller's duties are exercised, apart from checking a build against the vectors (`dealt_host.rs`).
- In `tests/mutants.tsv`, the rows that start with dealt list mutations that the tests catch.

## Limitations

### Key stores

Any 25 − a of the stores give the key at once. With a recording, thirteen stores open all past pools, and the key follows after about 10^4 recorded releases (limit 1 in [section 11 of the specification](../../../../../specs/glaze-helped-dealt.md#11-what-opens-and-what-the-caller-must-ensure)). One lost store ends the key.

### Pools

A reset pool (one restored from a saved state) serves all its blocks again, without approval if T_0 < 25, and shows the exact differences of entries. A pool needs an answer from all 25 holders, and a failed test names no cheater. At T_0 = 13, a signature needs only one honest approval.

### Memory

At a = 4 a party keeps 10,626 seeds, and at a = 6 it keeps 134,596. At a = 4, a ready pool holds approximately 41 kB for a block of ten attempts ([rows store-pool and store-stock](../../../../../benchmarks/designs/glaze-dealt-check.md), and duty 3 in [section 11 of the specification](../../../../../specs/glaze-helped-dealt.md#11-what-opens-and-what-the-caller-must-ensure)), plus:

- 0.2 MB for the pool;
- 0.16 MB for each committed block, or 0.28 MB from Prove onward;
- 0.18 MB for each block whose drafts are formed in advance.

In a pool, a memory shortfall is refused only for the long vectors of the engine's check. Elsewhere it ends the process without wiping.

### Timing

On x86-64 and x86-64-v3, a run of `KEY=dealt bash ct.sh glaze-helped` among seven holders found no secret-dependent branch, address or division. The same is true of:

- refusals at (M1), (M2), (M3), (M6) and (M9) of the engine;
- refusals at Toss, Link, Ready and each step of a block;
- refusals on a foreign approval and on a rest that fails the key check;
- the case in which a false entry stops the encrypted values from being opened.

No run used up the draws of rows. `Twist::matrix` contains two integer programs, and the target decides between them. On a random oracle, the chance that the two programs differ at some name is under 2^-1112 ([proof](../../../../../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)). The verdict on a second draw of a score is opened, as in pingo; it has chance 2^-87, and the words it reads are all dropped afterwards ([pingo's `score.rs`](../../../shared/src/score.rs)).

### Wiping

Wiping is on a best-effort basis. The run of `ct.sh` lists, among the blocks freed without a wipe, those of messages that a party sends. The padding of value pairs in Ready and Answer is wiped with the values (`tests/freed.rs`). In runs among seven holders, `dealt_freed.rs` finds no block freed by a pool with an aligned 8-byte word that appears random and is not public. The settings it checks are a pool on the engine as far as Ready, blocks on dealt coins, and pools that stop at each step apart from some rounds of the engine. A word is also public here if more than three holders free it or if it appears under another key. Small values like bits and kappa, and the values of a key that loads, are searched for only where `dealt_wipes.rs` flags them.

### Rows under test

Most tests use rows for 5 and 7 holders. These rows are available only with the feature `dealer`, and no proof covers them. For 25 holders the tests make three complete runs:

- two on keys from a dealer, with cells of 11 bits and a = 4 or 2;
- one on a generated key, with cells of 10 bits and a = 4.

Apart from these test runs, [the vectors on generated keys](../../vectors/dealt-generated.txt) pin two more runs among 25 holders on generated keys.

Other settings appear in [the benchmark](../../../../../benchmarks/designs/glaze-dealt-check.md).

### Code structure

The session is modelled in part on pingo's. Statements, witness and parts hold borrows. The key check gets its row from `Row::shaping`, a row whose two quotients are the variances for cells of 11 bits.
