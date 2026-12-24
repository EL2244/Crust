# chain-relay

chain-relay is a wrapper underneath Simplex's channels. Its validator's certificates are announced in about 100 bytes each, and the signatures themselves go only to a peer that lacks them. It implements [the certificate relay](../../specs/certificate-relay.md) that [Announced lists](../../ideas/chain/announced-lists.md) describes. It runs beneath Commonware 2026.10.0's engine, which needs no modification, for any scheme whose certificates are lists of their signers' votes. The crate binds a plain core to Commonware's tasks and channels. It holds no key, so it has no checks for secrets. Its seed, fresh and hidden from peers, hides salts, the order of asks and answers and the lot of rule 7, and has no other use.

## Usage

Start the relay on both of the engine's channels and feed its result to the engine:

    let settings = Settings { rate: NonZeroU64::new(uplink_bytes_per_second / 2), ..Settings::default() };
    let config = Config { me, place: Place::Engine(epoch), committees, layout: Lists::ML_DSA_65, blocker, settings };
    let Channels { votes, certificates, .. } = start::<Digest, Sha256, _, _, _, _, _, _, _, _>(context, config, votes, certificates);
    engine.start(votes, certificates, resolver);

The default sets no rate, and due answers then leave at once. Set one, about half of the uplink: narrow uplinks need it, and in the cases listed under Limitations only the rate bounds a flood of asks. Traffic does not change the other settings, whose defaults suit links near 50 ms.

### Requirements

The relay expects the following conditions to hold. Safety for lists of signatures does not need any of them: the engine checks everything passed to it. Under [chain-locked](../locked/README.md#channels), rows and shares are unsigned, so their provenance depends on authenticated links and on the relay keeping the sender of each vote.

- Links are authenticated.
- The engine's timers allow for the delay of one pull, and the relay's timeout for the round trip of an ask with the hold and the holder's queue. An engine that skips silent leaders waits longer than the relay's timeout before it does ([duty 5](../../specs/certificate-relay.md#4-duties-of-the-application)).
- The engine's timers grow with N, and the engine or node fetches the notarizations that it has passed over. If one of these fails, cheaters can stall the chain once bad links have marked the honest validators; for the second this is shown from N = 64 on ([attacks and proof](../../proofs/relay-progress.md)).
- The relay runs at all peers on the certificate channel, and they agree on the layout, the hash and the length of block digests. This includes each validator: an engine without a relay blocks the sender of any message it cannot read.
- The relay gets the committee, in the scheme's order, and the engine's blocker. Its context outlives that of the engine by `keep`, so that the last finalization of an epoch is still served.
- The channel's quota allows three messages for each certificate and peer. Its size limit is large enough for an ask with N + 1 prints and for an answer with all parts, and padding makes such an answer longer than the certificate.
- Where multiplexers are used, `committees` answers only for epochs whose engine has already started or is the next to start.
- The trait obliges a layout from another crate to bound the lengths of frames, bodies and votes, and the number of parts that it lists. The relay drops any shape that has no part or more than N + 1 parts, that has a part of 2^32 bytes or more, or whose head or tail lies beyond the frame.
- The hash is collision-resistant, or an honest peer could be blamed.

## Building, testing and benchmarking

`cargo test -p chain-relay` covers three sets of tests. One set checks the rules individually. Another runs scripted attacks on the search for a holder. A third runs Simplex itself over simulated links, with silent, starving, lying or flooding validators and with cuts, restarts and loss.

These tests carry no blocks and charge no processor time. Only one of them uses real ML-DSA. The other Simplex scenes substitute a stand-in with the sizes of ML-DSA, and the rest run on toy parts or Ed25519. [chain-sim](../sim) does carry blocks and charge processor time. [runs/scenes.txt](runs/scenes.txt) has the lines that five of the scenes print.

`cargo run --release -p chain-relay --example demo` runs the relay next to plain Simplex on real ML-DSA-65 votes. `cargo bench -p chain-relay --bench rows` prints bytes and times for as many as 100 validators. At that size, each of the four runs needs up to [13.1 GB](runs/memory.txt). `-- 17-of-25` restricts the bench to one smaller cell, and `-- scene=calm` to one scene ([stored rows](../../benchmarks/designs/announce-and-pull.md)). `cargo run --release -p chain-relay --example seeds` plays five scenes of the tests on the seeds 1 to 20, each beside its controls ([output](runs/seeds.txt)).

## Code structure

For each section and rule of the specification, the table gives the code that implements it.

| Specification | Code |
|-|-|
| 1, parts and frames | layout::{Layout, Lists, Whole} |
| 2, messages | wire::Message |
| rules 1 and 2 | core::Relay::{broadcast, vote} |
| rules 3 to 5 | Relay::{announced, park, pursue} |
| rules 6 and 7 | Relay::{asked, serve} |
| rules 8 to 10 | Relay::{filled, failed, deliver, block, replay} |
| rules 11 and 12 | Relay::{heed, take_turn, ask_in_turn} |
| 4, the place under the engine | start, Place, Committees |
| 1, the hash | ext::Hash |

## Verification

Safety is independent of the relay. Because [the theorems on finality](../../proofs/simplex-lists.md#3-the-theorem) hand the adversary control of the network, they apply to any relay that holds no vote key and draws its secrets separately from the vote keys. The rules of the relay itself are proved in Lean to refine a specification. One theorem, `safe`, places them in the game on lists, and the others play no game.

| Rust | Lean theorem (in `lean/ties/Refine/ChainRelay`) | What it shows |
|-|-|-|
| wire, layout::{Lists, Whole}, each public call of core::Relay | `Refine.ChainRelay.refines` | From each state that keeps the invariant, it returns on all incoming messages and gives the reply, state and actions of rules 1 to 12 as Spec/ words them. |
| any list of these calls on a new relay | `Refine.ChainRelay.runs` | The lists of the store are bounded in length, and so are the bytes that `stored` counts. An announcement is answered at most once for each peer, not before the hold has passed since the earliest send of a certificate with its digest, and draws at most one Ask. The price lies between the other announcers that were counted while the certificate was kept and all that arrived, of any epoch, each less f. A peer pays no more than its cap and its share of each announcement. Among asks that are due, validators are answered first, and no peer gets three answers in one tick before each other peer of its kind with an ask due at the first has had a turn, until the count of cycles reaches 2^64 - 1. |
| the same lists of calls, over many ticks | `Refine.ChainRelay.queues` | A turn answers or refuses one ask. A waiting ask leaves only by a turn, or by a block, a covering announcement of any epoch or a surplus ask of its peer. Let an ask be due at one turn and still wait at a later one, let the clock not step back to before it fell due, and let its peer not ask for the digest again at that very time. From the first turn up to the later one, which is not counted, its peer has fewer turns than places, no outsider has a turn if that peer is a validator, and each other peer of its kind gets at most two Fills more than it and at most one more than a peer has places, until the count of cycles nears 2^64. With a rate, a turn comes no sooner after a Fill than this Fill and all since take, less 2 ms. Once an ask is due and each earlier Fill has had its time, `wake` names no later time and a tick has a turn, and a tick leaves a due ask waiting only while the time of some Fill still runs. The price is the number of other validators whose offers stood when the certificate was last newly kept or whose announcements counted since, less f. [A proof on paper](../../proofs/relay-draws.md#3-the-wait-in-the-queue) (Theorem 5) sums these to a wait in time. All times are those that the calls carry, and, by reading, actor.rs passes a time of its own, which follows the runtime's wall clock forward and never steps back. |
| the runs of a relay and of a peer's relays, with one layout, committee size, hash and length of block digests | `Refine.ChainRelay.origin` | Let each announcement from the peer have left one of its relays. Each certificate that the relay gives its engine under that peer came whole from it, or its own engine or the peer's engine sent it to all, or the runs show a collision of the hash. |
| any list of these calls, with `take` at any points among them | `Refine.ChainRelay.late`, `Witness.Late.waits` | `runs`, `queues`, `origin`, `draws` and `mixes` are stated for calls that are each followed by `take`. The actor takes once in each pass of its loop, after the tick. Such a run returns, and the actions taken, followed by those that wait, are the actions of the same calls with `take` after each. Times stay those of the calls. A run with a call and a tick before one `take` meets the premises. |
| `Relay::receive` on a Fill | `Refine.ChainRelay.taken` | Let a relay that reads bytes alike have cut a certificate, and let an ask for its announcement be open to a peer that is not blocked. If the asker remembers the certificate's own vote for each part that the answer of rule 7 leaves out, this answer gives the engine that certificate under the peer, and nothing else. That such a state is reached, and that the holder answers, are not claimed. |
| any list of calls, with a share of credit | `Refine.ChainRelay.mixes`, `draws` | Take at most x peers, and those Fills to them that have a price of x or more and a certificate that is not repeated. These Fills hold at most N - 1 - f lengths of the longest certificate in all, and share lengths more for each announcement of the run, whatever other Fills the run holds. `draws` is the case in which the peers get no other Fill. |
| the rules of Spec/, run for all validators | `Refine.ChainRelay.safe`, `bars_nothing` | The rules are a layer of the game on lists, so the bound on forks and false evidence holds above them, for one view per leader and full tests of blocks. The proof reads no rule. The layer bars no move of that game. |
| single runs with 25 validators and a toy hash | `Refine.ChainRelay.Witness.Calm.met`, `mixed`, `full`, `free` | Beside 16 announcers the price is 8, and a peer gets two lists and is refused the third, also after a list that it got at the price 0. The premises hold for the layout of ML-DSA-65 lists. At the price 0 eight peers draw 24 lists for three announcements, more than the bound of `draws`. |
| single runs with four validators and a toy hash | `Refine.ChainRelay.Witness.pulls`, `replays`, `floors`, `takes`, `spaced`, `drops`, `stands`, `stepsBack`, `collides`, `turnsAndShows`, `Taken.met`, `Taken.lacks` | A pull ends in a delivery and passes through a state that awaits the answer as `taken` asks, an answer that leaves out a part held with other bytes delivers nothing, a turn asks for a slot, a list is shown under an announcer, an early vote is replayed, a price is charged, peers take turns in one tick and under a rate, asks leave in each way, a clock that steps back breaks the turns, and under a hash that always collides a false list is delivered. |

Bounds assumed by the theorems on the code (`safe` and `bars_nothing` take none of them):

- 64-bit words;
- up to 2^16 validators;
- a hash with digests of 32 to 2^16 bytes;
- values of at most 2^16 for the settings `keep_most`, `votes`, `announced` and `waiting`;
- messages shorter than 2^32 bytes, meaning that the theorems do not apply to a run with a longer message; for `refines`, `taken` and `late`, also fewer than 2^60 actions waiting to be taken ([bounds](../../lean/BOUNDS.md#s92));
- lists with a width of 1 to 8 bytes, and other fields under 2^32.

In addition, the hash and `ext::within` are assumed to return the values that their comments describe. It is also assumed that a layout from another crate returns on every input of up to 2^50 bytes and keeps its output lengths inside the bounds of `Layout.Sane` in Spec/. For the layouts of chain-prepared and chain-locked, this has not been shown.

Not covered by the proofs:

- actor.rs, the channels, the engine and its blocks;
- waits in time, the randomness of the lot, other memory and progress;
- the compiler, Charon, Aeneas and the models in lean/ties/Rust/Std;
- failure to allocate.

tests/twin.rs runs this implementation of the rules alongside a second one, which is not independent of it. mutants.tsv records source changes that break the proofs, together with harmless changes under which the proofs still pass. The tests also reject the harmful changes on shapes. They additionally reject changes to the span over which a scene counts, to the clock and to the cap on outsiders (tests/mutants.tsv).

## Limitations

- If exactly one honest validator can form a certificate, that certificate is delivered later than in plain Simplex, and where a rate applies, the holder's queue adds to the wait. The delay is whichever is longer: two hops plus the grace period, or the hold.
  False announcements cause extra timeouts. On a toy engine at N = 25 to 100, cheaters that take rule 11's turns and use up 3 to 10 spare lists (lists of lower views that could be formed by them and no one else) delay the list of a marked lone holder by 2.1 to 7.1 s. Turns never come into play for a notarization below a held certificate. In that situation, 31 spare lists kept for 60 s delay it by 13.4 to 15.8 s ([tests](../attacks/tests/relay_spare.rs)). [The bound with turns](../../proofs/relay-delivery.md#6-a-chain-that-moves) is N timeouts and one pull, with one extra timeout for every block. It brings a slot at or above one that an honest holder announces as its highest, unless the ask to this holder is lost or, for a finalization, its offer gives way before it is asked. When there is no block and no queue, that is 5.3 s at N = 25 and 20.3 s at N = 100. With the further conditions that no other ask is lost and that no lower slot is offered by an honest validator, the bound becomes f + 2 timeouts and one pull (2.3 and 7.3 s). The bound holds under premises concerning the links, the engine's checks, and credit, stores and places at a holder.
  For a notarization below a held certificate, a lost answer plus 16 spare lists (or 64 if lists are kept for 60 s) makes the holder drop its list, which from that point is delivered only with a repeat ([tests](../attacks/tests/relay_spare.rs)).
- What cheaters can still draw and delay is listed in sections 5 and 7 of [the specification](../../specs/certificate-relay.md) and in [the proof on draws](../../proofs/relay-draws.md#6-limits), and [the scripted attacks](../attacks/tests/relay.rs) exercise the ones in section 5. The bound on floods of asks needs a hold that covers the delays between honest validators. Without it only the rate bounds the sum, and the same holds on any links in the cases of section 5: a corrupt leader, a certificate handed out in two groups, a holder that counts few announcers (as after a restart or for a slot that it gets late), and peers outside the committee. Price and rate play no part on the resolver's channel. On that channel the engine answers each request with a full certificate, and apart from the quota, nothing bounds what a peer draws.
- While an offer for a slot is standing, a sender gets one chance to stop that slot's rounds, and a cheater that uses it is marked. Yet after pushing out the last offer, the cheater can stop the rounds again on the next occasion the slot is wanted. This is stated in section 7 of the specification and shown by [a scripted attack](../attacks/tests/relay_limits.rs). With the same move it can, in addition, get an honest sender of a full certificate marked, after which that sender is asked later. A validator that lacks more than 32 slots of an honest holder can mark it by the same method until another answer from that holder is taken up.
- The relay's time advances with the runtime's wall clock, and the runtime's sleeps must be unaffected by steps of that clock. When the clock steps back, the relay's time carries on from the value it already had. As a consequence, a forward step, even one that cancels out a step back, can cut short any of the following: holds, rounds, pins, the keeping of certificates and the last answers. A step back can add at most one interval to a wait that was in progress when the relay last read the clock (here an interval runs from the last message or wake of its task before the step to the first message after the step). The end of a hold with no ask is not a wake. After a step the premises on quotas and links are not taken to hold, and the bounds count from the time at which they hold again. A lost pull, or one late by a timeout, marks its holder. After that timeout the search goes on to another fresh offer. If there is none, it waits for the late answer or for a later offer, such as a repeat. Only the relay's clock is stepped in the tests.
- Nothing of an epoch reaches a peer on the certificate channel before the peer has entered that epoch, except when the peer's relay runs under multiplexers and peers can open that epoch there. The peer learns from votes that others are further along.
- Handling a message involves scanning the waiting asks and the announced slots. A round's cost is the product of offers, signers and remembered votes. A tick runs as many rounds as there are due slots and as many scans of the waiting asks as there are answers. A turn under rule 11 goes through all offers twice, checking each of them against a list of validators.
