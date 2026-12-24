# chain-side

chain-side is a threshold signer that runs alongside Simplex consensus. Blocks are finalized by lists of votes. Once a block is final, $`f + 1`$ validators sign its header under a short-lived [Nilas](../../code/nilas) key. A client then has one standard ML-DSA-65 signature to check, and the unmodified FIPS 204 verifier accepts it. The short-lived key gets its certificate from its signers, from a quorum, or from a long-term root key. Majority Moulin holds the root key, which passes to the new committee at each turn, a turn being the change from one term to the next. Nilas can be swapped for [range keys](../../code/range-keys). The demo uses a stand-in root. For tests and simulations, the feature `mocks` turns on an ideal stand-in signer. For the design, see its [page](../../ideas/chain/side-signer.md), and for formats and rules the [specification](../../specs/side-signer.md).

## Running

```sh
cargo run --release -p chain-side --example demo
cargo test -p chain-side
```

## Assumptions on the caller

Security presumes that $`f`$ or fewer of the $`N \ge 3f + 1`$ members of a term are corrupt. A member counts as corrupt if its memory is read. It also counts as corrupt if a party other than the member writes its store of secrets, since a forged store can be loaded, and a mix of blind writes and loads can read the store even when it is tagged. The member is the sole writer of its store.

The caller is obliged to:

- report a header only if the caller's consensus holds it as final;
- require a quorum of attestations before entering a term, and leave the term at the turn or after its node has halted (chain-epochs tells its observer about both);
- communicate over links on which the sender is authenticated, through a channel that accepts 64 concurrent messages of `actor::MAX_MESSAGE` bytes from one peer, as the actor sends the pieces of a long message concurrently (messages larger than 4 MiB are dropped);
- never copy the memory of the process, nor restore it;
- provide fresh, secret randomness from a generator whose state cannot reproduce past output, since the secret `lasting` is shared by all terms and bytes of that kind would rebuild runs that have been erased, and provide a seed for the matrix of the short-lived keys that no party chose;
- set `signers`, `slots`, `window`, `rooting`, this seed and the root key alike at all members (with range keys also `shift` and `spares`), and run one kind of short-lived key on a chain, since the vouches of Nilas and of range keys are statements of the same kind;
- when driving `Node` without `actor`, call `tick` at intervals of 250 ms or less, matching what `actor` does, because `deadline` leaves out the times of erasures and of some waits, and give it times that never go back, since the age at which a run is erased is counted on them;
- give `enter` the height of the turn that began the term, which `Mailbox` does on a chain of terms, and stop if a root refuses its stored state (a part that has refused its state panics before it would overwrite it);
- at each start, load the part stored for a holder, including after that holder has left, since a node lacking a part, or holding an empty one, is released immediately and [may overwrite its store](../attacks/tests/side_root.rs);
- ignore the notice of release (`Out::Released`) at a node that has not joined yet, which gets it too;
- leave the feature `mocks` off except in tests and simulations.

A term names no revision, and the members all compute the spares, the layout, the challenges and the root's public values identically, bit for bit. This means that all members must run builds with the same parameters for Nilas, range keys and the root, and that changing a step in a build requires a new revision of the rule. Range keys are the only part that has such a revision, so no step tests that members run alike builds of Nilas or of the root.

When a root is in use, the caller must, beyond this, ensure that:

- the root key is dedicated to this chain and is generated before launch;
- the first share is taken with the genesis members and comes from the holder's own run, as no test detects a share that another party wrote; a holder whose share is rejected does not start the chain;
- in the first sharing, and in any committee toward which a move has started, $`f`$ or fewer holders are exposed;
- the call that stores state does not return until the state is on disk. The root's state has no digest, so the store either replaces it completely or leaves it as it was, no write leaves an older copy behind, and the host keeps a check value over it, which it tests before loading;
- the links to a validator that has left are kept until its release, and after a restart the caller names these peers anew (`Mailbox::linked`);
- a fixed threshold suits each term; in a term that it does not suit, the root also stalls.

A client passes a turn only on a quorum of attestations or on the root's signature (`card::turned`), and never on a signature under a card. `card::signed` [does not test this](../attacks/tests/side.rs): it also passes on a false turn.

## Layout

| Part | Code |
|-|-|
| terms, cards, certificates, a client's checks | `card` |
| approval and budgets of a member | `member` |
| sets, rounds and strikes of a coordinator | `lead` |
| range keys: dealing, signing, schedule | `range` |
| batches, moves and proofs of the root | `keeper`, `record`, `moulin` |
| messages | `wire` |
| one validator with no input or output, and one on a channel | `Node`, `actor` |

Signers are connected via the traits in `signer`. Short-lived keys go through `nilas`, or, if the feature `range` is enabled, through `range` as a complete engine, which runs [range keys](../../specs/range-keys.md) in place of Nilas. Majority Moulin as the root goes through `moulin`, and an ideal stand-in through `mocks`.

## Verification

For the chain's part of the guarantee to clients, Lean proves, with one view per leader and full checks ([proofs](../../proofs/simplex-lists.md)), that a header which passed an honest member's check while the premises held is final, unless there is a forgery under a vote key or a collision. Lean also proves [Nilas's classical bound](../../lean/Nilas/Statement/Side.lean) with vote keys as identity keys that vouch under all indices, and [the step to a signer's own index](../../proofs/short-keys-steps.md#3-how-an-identity-key-vouches-in-nilas) is on paper. No theorem composes the games for lists, for the signer and for the root.

The Rust code is tested and has no refinement proof. tests/twin_node.rs runs the node alongside a second implementation of it, and tests/twin_root.rs runs the root alongside a second implementation of the same rules; tests/range.rs does the same for the module range, in four tests always and in the others only with `RANGE_TWIN=1`. None of these second implementations is independent.

## Limitations

### Signing

A signature reaches its coordinator three message delays after finality (on Nilas, two for keys with two signers, and four without direct openings). It identifies no signer. Coordinators are known in advance, and $`f`$ corrupt coordinators in a row [delay a covering signature by <i>f</i> blocks](../attacks/tests/side.rs). Cheaters can make a coordinator lose keys, and a coordinator makes two keys every $`N`$ heights. It loses more keys to cheaters when honest members have strikes, while the chain stalls, and after it restarts. This is because the signer starts at the node's stored tip, and members that refuse invitations past their cap or for slots that are long past are given a strike for refusing. A restart ends the keys in which the member took part. An honest member more than $`N`$ heights ahead of a coordinator [can refuse its invitation](../attacks/tests/side.rs), and it is then given a strike. A node keeps maps of notices and repairs by sender until the term ends. Committee size is capped at 128 members, and for range keys it has a floor of four. No signer or root runs in a term outside these bounds.

### Root key

Each turn moves the root key. A single corrupt member can [void a move of the majority Moulin key](../attacks/tests/side_root.rs) without being identified. The move also fails if a member is down or has lost its vote key, and the old holders must then remain. [A move that fails at its last echo](../attacks/tests/side_root.rs) leaves a share on each honest member's disk until a later proof. After two such failed moves, a coordinator can make no more moves in the term. When a corrupt coordinator confirms a move to members, it can make them [spend the runs of their windows on proofs that fail](../attacks/tests/side_root.rs). A run of the root opened by a coordinator makes each party write its state once, with up to $`f + 6`$ such writes in a window. A holder that answers just before each deadline stretches a signature of the root to [26 waits](../attacks/tests/side_root.rs). If the window is shorter, no such signature completes. The numbers of steps and the lots of a move rest on the node's seed alone, so seeds that repeat can stall a move. All root steps except replays run on the actor's task, and in large committees they can hold up its other replies.

### Range keys

Range keys send more bytes per block than Nilas, and they are generated anew after each turn. A card of a range key names no signers, and a client takes it on the vouches of $`f + 1`$ members (`card::shared`). This test names no rule of range keys, so a rule that is withdrawn as unsafe needs a new kind for the vouch or a new domain. Any $`f + 1`$ memories give each key of the term, and $`f + 1`$ vote keys vouch for a card, whatever `signers` is. [Theorem P](../../proofs/range-keys.md#2-theorems) gives progress under one honest coordinator with timely replies. For the schedule and waits of this module, progress of key generation with $`f`$ faulty members is not shown: they can end a coordinator's sessions without being identified.

Four labels come with the feature `range`. A session key is the ML-DSA-65 key generated from a seed drawn under side-signer/session-key from a fresh seed, the secret `lasting` and the enrolment minus its key. The vote key certifies it through a statement on the side-signer/session hash of the terms, the serial number (eight bytes) and the key. Under the context side-signer/own, the session key signs its enrolment and its place. For an absent member, the place is filled with bytes drawn under side-signer/blank from the terms, the serial number and the place (one byte). These bytes make a key that nobody has.

A member joins a session only on terms that name the term's domain, the coordinator and an open generation. It takes parcels, tags and shares from members, and all other requests from the session's coordinator alone. It tests both signatures of each entry itself, and lists the blank where no entry is shown, a signature fails, or the key has another length or equals a blank or a key listed before it. Key generation runs on this list with threshold $`f + 1`$, open dates and the terms as free bytes. A dealer refuses a flag at a blank place. A member tests its signatures under the session key before they leave, and the seal of its dealing as a receiver does. A failed test counts as a fault in signing, as does a listed session key or a one-time key that gives no signature, and the node then sends and reports nothing but its release. A member that ends the last round forms the card from the session's own terms and key, and vouches on the digest of the card. It echoes a request only if the terms cover the height, on the header that it holds as final there, in at most `attempts` attempts. It erases its shares when their generation closes, when the term ends and at the age `life`.

### Wiping

Wiping is done on a best-effort basis. Until they are wiped, the root's long-term seeds are confined to one location. The actor's steps, `Work::run`, and the root's `is_first`, `launch`, `state` and `load` overwrite 256 KiB of stack as they return. Computation on public values goes deeper. [tests/stack.rs](tests/stack.rs) checks that this depth does not exceed 1 MiB, so their threads should be given that much stack. On Linux, and nowhere else, tests/stack.rs checks that for committees with four members no seed the node draws is left behind in their frames. It uses an optimized build and does not cover one built without optimization. tests/mutants.tsv enumerates the changes this test catches, plus two caught by other tests. A caller driving `Node` without `actor` must overwrite its stack (`ct::wiping` with `actor::STACK`), and the caller of `Setup::new` must wipe its copy of the secret `lasting`. Copies may persist in the states of the cores that get moved. The secret `lasting` for short-lived keys stays at one place on the heap, and on Linux [tests/freed.rs](tests/freed.rs) checks that the blocks of a set-up, a node and an actor hold no copy of it. Root sessions and sessions that generate range keys are boxed, so that few leftover stack bytes end up in their empty slots. In other states the empty fields are inline. These are the node's state proper, a root's record and selectors, and, when range keys are in use, the results of long steps, a coordinator's attempts and a member's lists of tags and shares. In blocks freed unwiped, these states can carry leftover stack bytes, seeds among them.

Related material is in the [page](../../ideas/chain/side-signer.md), [Nilas](../../code/nilas), [range keys](../../code/range-keys) and the [proofs on lists of votes](../../proofs/simplex-lists.md).
