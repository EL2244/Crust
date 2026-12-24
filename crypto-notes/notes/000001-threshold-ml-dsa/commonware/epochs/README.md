# chain-epochs

The crate implements a small chain of many epochs on top of Commonware's Simplex, marshal and broadcast. A certificate in this chain is a list of ML-DSA-65 votes. The [page](../../ideas/chain/committees-and-clients.md) lays out the design, and the code is an implementation of the [specification](../../specs/simplex-terms.md).

Here a *term* means a run of epochs under one committee, and a *turn* means the block that names the next committee. A member has one vote key for each term. The member *posts* its next key in a block, and at the turn it erases the old one. A *change* of members goes through only with the approval of a quorum. Nodes and light clients pass a turn on the strength of *attestations*: signatures in which a quorum of the old committee declares the turn final.

## Running and testing

    cargo run --release -p chain-epochs --example demo    # simulated network
    cargo run --release -p chain-epochs --example tcp     # TCP, ML-DSA identities, the relay
    cargo test -p chain-epochs

The tests exercise the codec, signing, the stores and the way the crate uses Commonware's crates. Attacks on old keys are part of the suite, and each attack has a matching control. In [tests/twin](tests/twin) the rules are written out in a second form, which is not independent of the first, and the two forms are run against each other on random inputs. Missing from the second form are the tests before an approval, the leader, a walk's entry into a turn, and short calls that the two forms share, like `State::due`, `Params::room` and `Term::opened`.

## Correspondence with the specification

| Step of the specification | Function |
|-|-|
| ApplyItem, NextCommittee, Step | `rules::State::{apply, turn, step}` |
| Blocks, messages | `block::Block` on `body`, `wire::Message` |
| OnFinal, Pass, Duties, OnTurn | `node::Node::{on_final, pass, duties, on_turn}`, on `pool` and `gather` |
| Approve | `node::Node::on_approve`, on `rules::State::approves` and `slots::offers` |
| Settle, counters | `slots`, under `store::Keys` and `store::Counter` |
| Draw | `store::Keys::coins` |
| Joining | `walk::walk`, on `search` |
| Leaders | `elector::InTurn` |
| Hooks for other schemes and services | `form::{Form, Blocks}`, `observer::Observer` |

## Assumptions

Members that are corrupt, or that list a key which leaks before it is erased, number at most f in any committee. The crate's other assumptions are these.

- An operator approves a change only if this count still holds after it. Outside the chain, the operator confirms that each listed key belongs to the party named beside it, using the tests of [Table B of the proof](../../proofs/simplex-lists.md#8-inputs-of-the-parts-with-no-code).
- No one but the node reads or writes the partition of the vote keys, and backups and snapshots leave that partition out. A party able to write to a partition is counted as having corrupted the member.
- The chain's partitions survive or are lost whole, never in part.
- The source of fresh bytes is sound when the first key is drawn, when a new key store names its chain store, and when a key store that has no seed draws an offer. Other draws also hash the key store's seeds.
- The operator puts the first key in place with [`store::install`](src/store.rs), into an empty key store before the node's first start. The call comes from a program other than the node, and no other copy of the seed is kept.

## Limits

### Key erasure

Erasure wipes the expanded key in memory and both copies of the store. It does not touch swap or the blocks that a disk remaps. The crate therefore assumes that key storage overwrites in place or is encrypted under a key that can be destroyed. The key store attempts to wipe its record and the buffers of its reads and writes. The attempt is best effort: it applies on the runtime's default layout of files, and not when a start is cut short during a read.

### Memory held for peers

Every member can make a node hold four blocks of the maximum size. The same holds for each newcomer on a chain with keys for a service, and for each bootstrap peer on a network that is given addresses.

### Joining

A walk cannot begin at the newest turn, because it needs the preceding committee. A walk requires a bootstrap peer that admits the node, in the way that members admit the newcomers of a recorded change. On a network that discovers addresses, that peer must also be listed in the network's settings.

A lagging peer can end a walk in an old term when no peer shows a later turn within one round of requests, or within two if the lagging peer answers late. Should no bootstrap peer supply the block of the newest turn, or should all of them go silent above some turn, the walk additionally asks the members on both sides of that turn, so it ends as soon as a single honest holder among them admits the node and is reached. A network that is given addresses dials the members named in the turn, whereas a network that discovers addresses learns their addresses only from a connected peer that has passed the turn.

### Scope

The payload is filler. Pruning is limited to old vote records. Addresses are supplied externally.

### Stores and chain identity

As soon as the key store holds a turn above genesis, it records genesis, and as soon as a key in it runs or the node draws or marks one, it records identity and genesis. The chain store records genesis. After that, a start under a different name or on a different chain stops before any key or note changes. Because a first key that has not run records no owner, a first start on another launch binds it to that launch at the first turn. Opening a new key store opens a new chain store, and the old partitions are kept until the operator removes them.

### Copied key posts

If posts carry a single signature, a corrupt member can post a copy of an offered key ([attack](../attacks/tests/epochs/posts.rs)). After a turn has seated the copy without listing this key for its holder, nodes will not approve the key for that holder, and the holder has to offer a new one ([section 3 of the specification](../../specs/simplex-terms.md#3-the-state-and-the-test-of-a-block)).

### Limits of the design

For the limits of the design itself, see the [specification](../../specs/simplex-terms.md#8-limits).
