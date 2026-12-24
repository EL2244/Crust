# all-live

The crate provides a signer for a group where all N parties join in signing and up to T - 1 of them may be corrupted. A trusted dealer stands in for key generation, and if a party is absent there is no fallback. Its signatures pass ML-DSA-65 verification with no change to the verifier. The code follows the [specification](../../specs/all-live.md) of the design that [the page](../../ideas/test-split/all-live.md) describes; [the proof](../../proofs/all-live.md) shows that it is secure.

## Design

The key is the sum of N short pieces, and each party receives one of them. Each party runs the rejection test on the piece it holds, with a table that matches moments. Pairwise masks conceal the honest responses, so that nothing but their sum becomes public.

Pieces come in two kinds, and the parameter sets differ between them:

- Narrow pieces (5 of 9 to 17 of 25) are low in cost, with security based on MLWE at the distribution of the pieces themselves.
- Stock pieces (3 of 5 to 7 of 10) rest on the MLWE instance of ML-DSA-65 itself, and their cost in bytes is many times higher.

## Building and running

- `cargo run --release -p all-live --example demo [narrow | stock [T N]]` goes through the parameter sets above.
- The tests: `cargo test -p all-live`.
- `bash check.sh calc all-live` carries out the calculation.
- `bash check.sh reference all-live-rows` hashes the tables again in Python (vectors/pins.py) and compares the digests with section 3 of the specification.

## Correspondence with the specification

| Step of the specification | Function |
|-|-|
| Rows and tables | Row::find; params.rs, tables.rs |
| Kinds of pieces, Passes | piece::draw, piece::passes |
| Deal, and loading (V1 digest, V2 tag and Passes) | enrol, deal; Group::read, Signer::load |
| Heads (V9) and the seal on the record (V8) | link.rs, whose deal, Signer and Session wrap those of dealer.rs, party.rs and coordinator.rs |
| Accept | accept::entry, accept::accept |
| Cell, Open, Steer, the filter | padded::high, padded::open, steer::steer, steer::admissible |
| Commit, Reveal (V3 approval, V4 own digest) | Signer::commit, Signer::reveal |
| Flag (V5 seeds), Respond (V6 list, V7 own bits), masks | Signer::flag, Signer::respond, wanted, add_mask |
| Coordinator, Combine | Session::committed, reveal, revealed, flagged, responded |

## Security model and requirements on the caller

Corruption is static and covers at most T - 1 parties. The coordinator and the network are in the adversary's hands. [The proof](../../proofs/all-live.md) models the hash functions as independent random oracles; beyond that it assumes MLWE for the kind of pieces in use, as above, SelfTargetMSIS and the IND-CPA security of ML-KEM-1024. It falls to the caller to ensure the following conditions.

### Randomness and state

- Seeds, the dealer's random bytes and those of each Commit are uniform and unobserved, and no Commit's bytes are used twice. The crate's types rule out stepping twice from one state. It is up to the caller to supply fresh bytes and to handle forks and machines that are copied or restored.
- No seed is used for more than one group. A holder enrols in a given deal once. It files the seed under dealer, deal and place, and stores it before its key is sent. Since the name of a deal can recur, the holder never replaces the seed. If the party's host (the machine or program, with its store and all processes on that store, that runs it) calls enrol once more, it compares the resulting key with the first one, sends no other key and wipes it, as a fault can affect it. A state is used only by the signer that created it, and a step will not accept one that comes from any other signer.
- Across all restarts and loads, the caller keeps count of the sessions that a party binds at reveal, signed or not, and stops once the count for a key reaches 2^64.
- A host serves a state only to the requester of its Commit, as a different coordinator could use it under a standing approval: [it then signs in 8 of 12 sessions](../experiments/attacks-earned/tests/side_all_live_sessions.rs). No approval is needed for a Commit, which can occupy as much as 9 MB, so a host answers Commit requests only from the requesters it lists and bounds the number of states for each requester above the stock that it keeps. It drops old states, which is safe at any time. A refusal accuses nobody: a retry of commit after a lost reply can give Abort::Coordinator with no value changed.

### Links and the group record

- Each party's ML-KEM key reaches the dealer unchanged, in one authenticated string that names this dealer, the deal and the place, and so do the first record and each report of a load. A changed key gives that party's piece away. Section 7 of the specification has the rules for these links in full.
- Each party gets the group record and its number, unaltered, from the dealer that the caller names. The coordinator and all parties compare Group::id over a trusted channel before use, and with the stored value whenever they load. No genuine parcel loads under a changed copy of the record, yet a deal that a stranger makes for itself passes every load: [it loads under the true public key](../experiments/attacks-earned/tests/side_all_live_deals.rs). A party's host stores the string that loaded, because the party is the only one able to check the last 32 bytes of its parcel ([a modified seal passes the digest and is refused at the load](../experiments/attacks-earned/tests/side_all_live_deals.rs)).
- A dealt key does not say who holds it. An outsider therefore gets the key from the dealer, bundled with the list of holders and the thresholds, in one authenticated string.

### Dealing

- For each deal the dealer draws a new name and sends it to every holder over that holder's link. A key or a report for a place is accepted only from the holder whom the dealer's list puts in that place. A deal has one list, fixed for its lifetime, and that list is shipped with the key. Any change of holder means a new deal.
- The dealer forgets its seed, whether the deal goes ahead or is dropped. The parameter set and the keys enter into its draws, so the same seed gives a different key for a different list. If they did not, [six cheaters of ten forge after a second deal on the same seed](../experiments/attacks-earned/tests/side_all_live_deals.rs) ([variant](../experiments/attacks-earned/variants/side-all-live-second-deal.toml)). A piece is never dealt more than once, nor are new pieces drawn for the same key.
- The key is not given out before all parties have reported, under Group::id, that seed, record and parcel are stored and load from the store. The caller puts a limit on the number of deals, a number that is a factor in the bound.

### Signing sessions

- The caller maintains a count of sessions and feeds reveal the message and context that its application approves. An approval specifies Group::id and Signer::party, and a host never indexes it by the public key, which a second group can copy. A host never calls reveal without an approval for Group::id, because empty strings approve the empty message: [otherwise 7 of 12 sessions sign it at 3 of 5, and none do if the calling program does not call](../experiments/attacks-earned/tests/side_all_live_sessions.rs). Indexing approvals by public key lets [9 of 12 sessions sign a message approved for the other group](../experiments/attacks-earned/tests/side_all_live_deals.rs).
- When a host holds two keys, it tells which group a Commit belongs to by the Commit's link. It looks up a state by this link, the party's number and the head (a Committed state by bytes 64 to 128 of its reply), because a state used by mistake is consumed: [an old request handed to the newest state stops 12 of 12 sessions](../experiments/attacks-earned/tests/side_all_live_sessions.rs).
- Every Commit request gets 32 freshly drawn bytes from the coordinator. No party ever derives its own random bytes from this request: [if all five honest parties do, four cheaters forge in the third session](../experiments/attacks-earned/tests/side_all_live_sessions.rs). A reply under a different head (Session::commits, answers) counts as silence, and a cheater can choose silence at no cost. Heads are computable by anyone. The place of a reply is therefore set by its link: [a calling program that files replies by their heads names honest party 3](../experiments/attacks-earned/tests/side_all_live_sessions.rs). The caller provides this link. It authenticates each reply as a whole and carries nothing else.

### Tables

The tables are constants of the source, and no call tests them. On the source that it builds, the caller runs the tests of the tables' digests.

A host can hash its signer's table after each load (Signer::group, Group::row, Row::table) in case the build or the machine is faulty. tests/tables.rs does so, unlike the demo. Such a host serves a step only if the digest matches the one that section 3 of the specification lists for the parameter set named by the first three bytes of the record.

This hash misses:

- faults in the code;
- faults that arise after the load;
- faults in the other numbers of the parameter set. A host can check Row::numbers and Row::attempts against section 3, and no call returns weights or dense.

Faults in the samplers' tables escape every check at load. There are faults at the dealer that pass every load. Among them is a fault in one bit of dense (64 to 0): the key comes out with no second part, and [the record then suffices for a forgery](../experiments/attacks-earned/tests/side_all_live_deals.rs) ([variant](../experiments/attacks-earned/variants/side-all-live-dense-bit.toml)).

## Formal verification

The source has a [Lean translation](../../lean/ties/Rust/AllLive), and [lean/ties/Refine/AllLive](../../lean/ties/Refine/AllLive) holds the theorems. Most rows of the table below concern the inner calls, which link.rs wraps. The two rows on link.rs lift these results to the public calls except for one step: the Lean game deals and loads once, through the inner calls, and the claim that the seal adds no term is proved only [on paper](../../proofs/all-live.md#6-what-lean-proves). The game's bound is numerical only at stock 3 of 5.

| Rust | Theorem | What it says |
|-|-|-|
| enrol, deal, Group, Signer, Session | refines | For all answers of the hashes and of an ML-KEM that does not panic, each call returns on all incoming bytes, at states that the crate made. Deal (on the hash of its bytes, the parameter set and the keys) and each step of a party give the model's reply, state and reason of refusal. Session gives those of the specification's coordinator. |
| parts | refines | Each call computes its function on arguments in range, as the protocol passes them. Outside these nothing is claimed. |
| Session | accepted, agrees, verifies | The game's verifier accepts each signature that a session gives. With hash.rs, Verify of FIPS 204 rejects none of them. It may give no answer if ExpandA or SampleInBall passes its bound. The tests run a session that signs at SHAKE; Lean does not. |
| an honest run, from enrol to responded | correct | If ML-KEM opens the parcels, a call refuses only at a bad or repeated key, a failed draw or a long context. Pads and masks cancel, and the session combines the nonces' sum plus c times the pieces' sum. It gives a signature that the game's verifier accepts if three bounds hold at an attempt that it asks for. How often this happens is [measured](vectors/fit.txt) and [computed](../calc/all-live/sessions.py) from there, not proved. |
| the game played on deal and the steps of parties | carried, asked, secure, secureQuantum, withNumbers | Suppose an adversary sends bytes, sees each reply and reason, and does not call the hash from which the deal draws. It wins as often as in the model's game, so the model's bounds hold, with N more oracle calls for each move. With n classical calls of this hash, it gains at most n / 2^512. No theorem prices calls in superposition or a second deal on the same bytes. The bound has a number only at stock 3 of 5 and for classical calls: 21 times 2^-128, within caps and with each advantage and the failure rate of the KEM at most 2^-128. The row on public steps has other levels. |
| link.rs | wraps, same, stays | Each public call returns on all incoming bytes and, where its own tests pass, gives the result of its inner call. Seals and heads of replies are cSHAKE256 under their labels. Heads of requests after Commit are 32 bytes of the session's name. An honest run on the public calls gives what the inner run gives, and a public session gives only signatures of an inner one. |
| the game played on the public steps of a session | unheaded, secureHeads, quantumHeads, numbersHeads, levelHeads | Let link.rs serve Commit, Reveal, Flag and Respond, and let the inner calls serve Deal and Load. Then heads add no term: the bounds above hold with three more oracle calls for each move. The factor 21 holds at each level 2^-k with k up to 128. The level 2^-128 is nominal, and [the guide](../../lean/GUIDE.md#the-all-live-signer) estimates the level at the caps. |
| hash.rs | hashes | The bodies are cSHAKE256 under the labels, SHAKE256, ExpandA and ExpandS. No bound reads them. The game has independent random tables, while ExpandS, H and ML-KEM share SHAKE256. |

Bounds on reading limit these claims. FIPS 204 Verify is considered only where ExpandA reads 336 triples or fewer for an entry of the matrix and SampleInBall 256 bytes or fewer, which are the bounds in the code. Beyond either bound, Verify has no value and the claim asserts nothing ([bounds](../../lean/BOUNDS.md#s68), [SampleInBall](../../lean/BOUNDS.md#s4)). The game draws the matrix and the pieces as whole uniform values. The code instead reads 336 triples an entry for ExpandA and 481 bytes a polynomial for ExpandS, and beyond those it fills in zeros for the matrix and 4 for the piece ([bounds](../../lean/BOUNDS.md#s60)). If its 256 bytes run out, the code's SampleInBall gives a challenge with fewer than 49 terms. Each of these three cases has [chance under 2^-253 a call](../calc/all-live/constants.py). The refinement presupposes that every call of ML-KEM returns: nothing bounds its sampling loop, nor is the loop translated, and where such a call does not return, none of the claims says anything ([bounds](../../lean/BOUNDS.md#s69)).

Nothing is proved about:

- the compiler and the translators;
- how the translators model the standard library and num-bigint;
- allocation;
- the 256 KiB of stack overwritten by a step;
- timing and wiping;
- the four functions of ext.rs, treated in the theorems as any functions that do not panic.

The game obeys Rust's rule that a state is used once, and it loads a party once, so restarts are outside the proofs. The figures of the tables are premises of the bound, and ../calc/all-live computes them. At the other eight parameter sets, the figures available in Lean leave the bound vacuous.

## Tests

mutants.tsv lists small changes for ../tools/mutants.py. Refine.AllLive.Main breaks under each of them but under none of the harmless edits in the file. mutants-link.tsv does the same for link.rs. tests/mutants.tsv lists changes to link.rs, to refusals and wipes, to the driver in examples/demo.rs and to parameter sets and tables, and some test fails under each of them.

The tests demonstrate attacks on misuse, among them a mask and a nonce used for two challenges. On Linux they find no known secret on the stack after a step.

../ct.sh finds no branch, address or division in this crate that depends on a secret, in the runs it performs. Those runs are narrow 5 of 9 and 13 of 19, and stock 3 of 5 and 5 of 9. CT_ROWS="2 3" selects other parameter sets by their position in section 3.

## Limitations

- Signing stops if even one party is absent, and some sessions end without a signature.
- The key ends if one party's seed is lost, or if every genuine copy of a parcel is lost.
- A false commitment, accept bit or response points to no one. In a session, Abort::Party(j) is evidence against j only at an honest coordinator that runs the parties' build over authenticated links. A party names no other party, since the coordinator carries every value. For a repeated key, the dealer's check names nobody, since either holder may have copied the other.
- An approved session can output two signatures on its message ([in 8 of 40 sessions at stock 3 of 5](../experiments/attacks-earned/tests/side_all_live_sessions.rs)), and the signatures are distinguishable from standard ones.
- Secrets are wiped on drop. On return, a step that computes on secrets overwrites the stack below it, as [a best effort](../README.md#security-considerations). Copies of a dealer's record and parcels, made for sending, are freed without being wiped.
- A Committed state keeps its K nonces in memory (11 kB each, 9 MB with stock pieces at 7 of 10) and cannot be serialized.

## See also

[Lean model](../../lean/AllLive), [translation](../../lean/ties/Rust/AllLive), [refinement proofs](../../lean/ties/Refine/AllLive).
