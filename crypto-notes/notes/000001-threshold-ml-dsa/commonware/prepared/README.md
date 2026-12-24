# chain-prepared

The crate implements Simplex consensus with lists of ML-DSA-65 votes as certificates and a post-quantum seed attached to each view. Varve produces the seed, which elects the view's leaders and unlocks a timelock. While an epoch is in progress, the next committee prepares a Varve table ([varve](../../code/varve/)) and Varve keys ([varve-keys](../../code/varve-keys/)), with the chain of [chain-epochs](../epochs/) acting as its log. Votes never wait for a session's data. Blocks include signed receipts, and when a cheater gives data to some members but not all, the rest receive it as erasure-coded fragments. The design is written up in the [page](../../ideas/seeds/varve.md), and the crate follows the [specification](../../specs/simplex-prepared.md).

For the tests and the demo, identities are Ed25519 and the network is the one simulated by the deterministic runtime. Post-quantum identities are provided by [chain-links](../links/). The feature `mocks` adds cheating members and tables from fixed seeds, and must be off in a deployment.

## Running

Run these from commonware/:

```
cargo run --release -p chain-prepared --example demo
cargo test -p chain-prepared
```

## Assumptions

Finality needs the assumptions of [lists](../scheme/) and no others. Seeds and keys depend on the assumptions of the two cores, and on the committee that prepares them having at most f corrupt members. The caller is responsible for the points below.

- Links are authenticated, and a vote is accepted only if it comes from its signer. The session channel allows `max_size` bytes and bursts of about 4N + 128 messages per peer. The links between members of the next committee are already up when that committee's session opens, deliver short messages before chunks, and keep messages of equal priority in order. `start` rejects both the option that listings must be distinct and any plan whose table can reach 2 GiB.
- The plan, window, pace and field capacity do not vary between nodes. The quiet heights span more than 22 windows, to which a plan with keys adds 24 for each of f + 1 batches. The two premises of [claim 3](../../specs/simplex-prepared.md#6-claims) must be met within half a window, so the window is chosen long enough for them, and `pace` leaves enough slack beneath the consensus timeouts for a parent to be fetched. Window, quiet heights and rows are interdependent. For links at 1 Gbit/s with round trips of 100 ms, a pace becomes necessary for keys when the committee reaches 10 to 13 members, and for a table without keys when it reaches 28 to 34 ([counts](../../code/calc/chain/prepared_waits.py)). The exact point depends on which waits are counted and on how leaders are picked ([plans](../../code/calc/chain/prepared.out), [waits](../../code/calc/chain/prepared_waits.out)).
- No validator uses its session secret on more than one launch of one chain, in genesis too, and each finds its own listing in genesis. The board's storage partition is used by a single process and is left out of backups (the chain's stores must be too), and it survives when those stores are cleared. After a break-in the operator empties it together with the key store; the crate does not refuse an old one, which can bar the node from joining.
- A payload can fit `max_record` bytes beyond those of the application, and `lifetime` spans a session and has one value across all nodes.
- Running nodes are never cloned, and images of their memory are never kept. The runtime's random generator keeps no state from which earlier output can be reproduced, because each session draws its fresh bytes from it.
- The party sending a sealed message provides the set-up of the current or the next epoch, and the highest view of that epoch that may be open.
- Operators who roll a chain back or launch it again give it new listings, a new tag, a new domain and a new table.

## Correspondence with the specification

| Step of the specification | Function |
|-|-|
| Keys, set-up, digests | `service::{identity, setup}`, `hash` |
| Side half | `fields::Fields`, `votes::{Side, Record}` |
| Leader | `elector::FromTable`, `votes::elect` |
| Record, Apply, Advance | `board::{Record, Session, Board}`, with their bytes in `form` |
| Tests of a block | `service::Service::{build, step, holds}` |
| OnFinal | `service::Service::finalized`, `journal::{Journal, pick}`, `actor::Actor::{on_final, respond, go_on}`, `desk::shelf::Shelf` |
| Halt | `service::Service::halts`, `actor::Actor::leave` |
| Streams, fragments | `streams::Streams`, `coding::{Shards, fragment}`, `desk::{needs, room, slots}` |
| Announced blocks | `desk::heard::Heard`, and `form::Blocks` from chain-epochs |
| Announced lists | `layout::Announced`, `parts::{arrange, restore}` |

## Verification

The rules of the board have a [model in Lean](../../lean/Consensus/Receipts), and [the proof](../../proofs/simplex-prepared.md) points out which of its steps Lean checks. [Refinement proofs](../../lean/TIES.md#prepared-seeds-the-board) cover the board, streams, desk and fields. They include one bound, on two seeds for a view under a table that is final in Varve's game ([`one_seed`](../../lean/ties/Refine/ChainFields/OneSeed.lean "Refine.ChainFields.one_seed")). Apart from this bound they play no game on signatures or digests. The proofs for the board take the model's premises on honest members and do not show that honest posts keep within the bounds on size, and those for the desk take formed sessions, at most 128 members and the actor's tests of digests, and for the cap of 64 served blocks they take blocks that come by votes alone. Those for keys and set-ups take the premises of Varve's refinement proof. Those for the fields take a law of the codec of side certificates, which is tested and not proved, and leave out the callers that fill the record of seeds. The proofs for the board, streams, desk and fields take words of 64 bits. These proofs are confined to stated sizes: a session of fewer than 65,535 rounds (once a session gets that far, the code's counter stops and rounds repeat their number), fewer than 2^40 ticks, 2^50 pieces, grants or announcements, 2^60 entries and 2^40 peers with waiting requests, and pieces and bounds smaller than 2^32 bytes ([board](../../lean/BOUNDS.md#s70), [desk](../../lean/BOUNDS.md#s72), [streams](../../lean/BOUNDS.md#s74)). The proofs for the fields and the service also presuppose that the hash Varve uses to draw values and ML-KEM's sampling both return, although the code places no bound on either loop. The claim says nothing about a key on which those loops run forever. The proof for the service asks, with Varve's, that no seed give a blank ML-KEM key ([premises](../../lean/BOUNDS.md#s82)). The proofs for the service and keys also start from the premise that key generation is done within 481 bytes and 336 triples; if it overruns them, `identity` panics and the claim lapses ([fields](../../lean/BOUNDS.md#s73), [service and keys](../../lean/BOUNDS.md#s71)). mutants.tsv, mutants-streams.tsv, mutants-desk.tsv and mutants-fields.tsv hold the changes to the source that test them. The actor and the service's own calls have tests but no proofs. The codec, the erasure code, the progress of streams and the bytes on a link are outside the proofs too.

## Tests

In the sessions the tests run, f members lie, withhold data or blocks from some members, cite no honest data in receipts, lead blocks containing no honest entry, supply false fragments, sleep, stop or craft entries. Runs take place over slow and lossy links, through committee changes, and through restarts of one node and of all nodes. Most tests of a refusal have a passing counterpart.

Tests that drive the actor of one node call by call exercise most of its checks: those on its own signatures, keys from peers, the bound on a held part, digests, signatures on roots, coding jobs, the first repeat of an entry, rebuilt blocks, how long pieces are kept, and the waits at a halt. Untested are the mark on a node's own table that does not read back and the byte bounds for one stage and for blocks.

Sessions of four and seven members total the fresh bytes of streams on each link, leaving out the first chunk of a stream that declares too many bytes, and compare these totals with the bounds the specification sets for a round. In sessions of four they are also measured against the specification's bounds for a table and for keys.

tests/wiped.rs and tests in src/fields.rs inspect the stack once a node has taken its session keys and once it has checked its own field for an epoch's first view, and they inspect the small blocks that this check frees. One test, tests/erased.rs, looks at the heap after halts, the local deadline, the end of an epoch and a turn. It turns up no key for a session that is over and no fresh bytes. Save after the turn, it also turns up no process seed and no seed carried over to the keys. A freed block that was overwritten escapes it, and it skips shares, tails, phase keys and the secret held with the vote key, which a halted node keeps. tests/mutants.tsv records source changes that this test catches, others that the actor tests catch, and others about the byte sums and the order of parts. code/ct.sh, run on examples/ct.rs, lists the blocks that varve frees in a session for a table whose bytes are derived from secrets, which hold what a member forms to post. No other test scans memory for erased secrets.

## Limitations

The limitations of the specification apply here, and this section adds more. More than f' corrupt voters of a node's term, where f' is the voters' fault bound, can make it store blocks of their own making without limit.

In every lane it has, a corrupt peer can hold as many as 1,024 marks of dropped streams, even by way of empty chunks, and so stop that lane's wait from ending. Beyond that number, what that peer has in transit is no longer bounded by the window. A fragment delayed by a link into the next session, under a digest reused by a cheater, fails its test if the holder's place or the committee size has changed, and that failure leads the actor to block the honest holder ([attack](../attacks/tests/prepared_streams.rs)). If both are unchanged, the fragment passes, and under a different digest it is dropped. One cheater can make each list that holds its vote travel in full. When lists are announced, the certificate channel must let a full list through along with its padded fields.

The ways in which losses, slow links and corrupt peers delay streams are listed in [Section 8 of the specification](../../specs/simplex-prepared.md).

When an actor stops, it does not wait for the step in progress and runs no fault test on that step's signature. A build with neither optimization nor debug assertions leaves the signing keys of sessions on the stack ([varve](../../code/varve/)). The voter's table secret persists in the scheme's clones until the consensus tasks holding them are done. `Opened`, `seed` and `unlock` hold true seeds only, but these include seeds of views whose lists failed. Finalize votes bear a field, and the seed shows up once more in the next block.
