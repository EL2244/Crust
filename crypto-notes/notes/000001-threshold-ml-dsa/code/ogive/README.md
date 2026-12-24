# ogive

## Overview

The crate implements [Ogive](../../ideas/test-hidden/ogive.md) in Rust and follows [its specification](../../specs/ogive.md). Ogive is a protocol for threshold signing among three or four parties, at most one of them corrupt. It outputs one signature, which the stock ML-DSA-65 verifier (unmodified FIPS 204) accepts. After the message, signing takes [about 3.2 rounds](../../benchmarks/designs/ogive.md), 2.2 with slots.

## Protocol structure

Pairs of parties hold the nonce pieces, while attempts are tested along a chain. A nonce piece is a short part. It belongs to a pair of parties, and both expand it from one stream. The commitments are opened while the message is still unknown. When the message comes in, a coin drawn late makes the challenges fresh. The parties test the attempts in the order of the chain. An attempt pairs one nonce with one challenge. The chain goes no further than the first attempt that passes, so all commitments after that point can be used again. [The proof](../../proofs/ogive.md) holds the security argument, and [the bounds on its integer programs](../../proofs/ogive-integers.md) go with it.

Three parties take part in a signature, or two from each of two teams. T of these approve the message. The rest answer on request, with no approval. As a consequence, a signature depends on T − 1 honest approvals. The crate is organised around four objects:

- a **gid** is the name of a key;
- a **pool** fixes the random streams for one set of parties and, with three signers, also holds kits, the shared randomness behind their joint test;
- a **block** opens up to 64 commitments, which then join the supply of attempts;
- a **list** tests a selection of those attempts on a message.

## Building and running

From code/, run:

```
cargo run --release -p ogive --example demo
cargo test -p ogive
python3 tools/test-mutants.py ogive
cargo bench -p ogive --bench rows [-- quick | T-of-N]
python3 ogive/reference/check.py
```

The last command tests the crate against its Python reference. It needs the packages of [calc/requirements.txt](../calc/requirements.txt).

## Correspondence with the specification

| Specification | Code |
|-|-|
| 2, hashes, streams, places; responses | frame.rs, link.rs, pack.rs; response.rs |
| 3, parameter sets | params.rs: Row::find |
| 4, description; key generation; Check; Recover; Passes | describe.rs; keygen.rs and transcript.rs: KeyGen, Relay; record.rs: group; load.rs: Signer::recover; keycheck.rs |
| 5, nonces; Round; parts and halves | nonce.rs; round.rs, fixed.rs; halves.rs, digits.rs |
| 6, Noise, Total, Count | score.rs |
| 7, pools; the circuit; the check; the coordinator | making.rs: Signer::toss, Making::step; circuit.rs, wires.rs; prove.rs, using Nunatak's check in [nunatak](../nunatak)::proof; relay.rs: PoolRelay |
| 8, Commit, Open, Take | keeper.rs: Keeper::keep; block.rs: commit, open, take |
| 9, List, Pick | list.rs: read_list, Keeper::list, help |
| 10, Score, Claim, Release, Reclaim | stage.rs: score, release, reclaim |
| 11, Flags, Call | chain.rs: flags, call |
| 12, the coordinator | coordinator.rs: Coordinator, Stocking; session.rs: Coordinator::list, Session::step |

The sampler is imported from common/gauss. Rime's test and key check, F, ML-DSA-87 and ML-KEM are reused from [rime](../rime)::parts. Steering is drawn from the same module, or from [all-live](../all-live)::parts with three signers.

## Security assumptions

Over a key's lifetime at most one party is corrupt, and the coordinator may be corrupt as well. The proofs are based on MLWE and SelfTargetMSIS in the random oracle model, with classical or [quantum](../../proofs/ogive-quantum.md) queries. With stock pieces these problems are assumed at the parameters of ML-DSA-65 itself, and with Gaussian pieces MLWE is taken at other widths. The proofs also depend on ML-DSA-87, ML-KEM-1024 and KMAC as a PRF.

## Requirements on the caller

The caller must:

- agree on the description over a trusted channel and build it with describe, check that Signer::party returns the expected number, and never use a seed for more than one description. For a key of another length, or a name or list of keys that does not fit a byte, describe returns an empty string, which every call except description_id refuses, so check that the string is not empty before passing it to description_id;
- limit the number of key-generation runs on one description. Before KeyGen::start is called, the counter must be tested and incremented atomically, across all of the party's processes. The counter must never be decreased. It must sit in storage that no restart or restore can bring down, and it must carry on into any new description used for the same purpose. Every run must have an authenticated initiator. After seeing the key, any party or the coordinator can cut a run short, and each time the number of runs doubles, one bit is lost;
- publish which gid is in use and compare it to Group::gid after Signer::recover and after group, because several runs on one description produce several keys. Publishing a gid and using its key must wait until all parties have stored the recovery data and recovered from it. Each party has to confirm this itself on the description's channel, in a message naming the gid and the party. A message from the coordinator is not enough;
- count two places on one machine, and each later corruption, toward the single corrupt party. Together, any two parties of three signers, or one party from each team, hold the key;
- give KeyGen::start and Signer::toss fresh random bytes that are used for nothing else, and never store, clone or resume a KeyGen, Making, Pool or Keeper. The types do not stop anyone from forking or snapshotting the process. If both honest parties of a pair are cloned or reuse their bytes, a corrupt party in the set learns the key, and if this happens to every party, the coordinator learns it. When there are three signers, cloning a Making at one party, or reusing its bytes, leaks masks of its kits and may leak verdict bits, and that party is then regarded as corrupt. Signer::toss should receive bytes hedged under a stored key and a stored process number, in the way [section 14 of the specification](../../specs/ogive.md#14-what-the-caller-must-ensure) describes; the crate provides no call for it;
- look up a Keeper by gid and party, from the link, and give a KeyGen or Making only the reply to the last message it sent. Their requests bear no name, and a misdirected request ends the run;
- call Keeper::list only upon an approval by the application, and once per approval, with the use written, before the reply leaves, to storage that no restart rolls back. An approval names the set, the context and the message. It is filed by did, gid and party, never by public key, name or message alone, and serves only the description and the party for which it was given. The did, gid and party must be taken from the committee record that the calling program itself keeps, never from the Keeper or from anything a group publishes. There is one record for each enrolment. The application names it by a handle of the calling program, never by a gid, hash, public key or name from a group, and the record holds a gid only after Signer::recover has passed on its description. An approval for a different description, key or party is refused by the call. The lists for one message must also be capped, because each list can produce one more signature. Keeper::help requires no approval;
- resend a stored reply only for the same request from the same requester, with replies keyed by gid, party, step and bytes, and for a Making also by its run and round, which the transport names. A step must never be run again, and no reply of Signer::toss may be stored, because equal requests start distinct pools;
- authenticate coordinators, name the step of each request, and ration pools, blocks and lists. The caller must end stalled states with close (on the names from Keeper::lists), drop_blocks and forget. For a new List request that the application does not approve, the caller must call decline. Reaching a Keeper is enough to spend its supply or fill its caps, which are 16 pools, blocks and lists, 1,024 attempts, and 65,536 pools over the life of a Keeper;
- stay below the theorems' counts: 2^70 attempts in pools of three signers, and 2^64 K in blocks of two pairs, for K = 12 or 9. The code does not count them;
- report a refused call to others without saying why, and treat only Abort::Party as naming a party. It signals an ML-KEM key or a coin that this party signed during key generation and that fails (V4). The caller ends pools and Keepers, closes or declines lists, drops blocks and resends stored replies on requests, replies, approvals, clocks and refusals alone, never on a secret of a state;
- when acting as coordinator, hand the record of a pool to exactly one Coordinator. A Coordinator takes the record by value, refuses a name that it has already recorded, and records no more than 65,536 pools in its lifetime, yet a second PoolRelay on the same replies produces the record again. If the Coordinator refuses a pool's record, the caller must have the parties forget that pool, unless some Coordinator keeps a pool of that name. For each step, the coordinator must pass one reply per place, each answering that step's request. The coordinator must also deliver a pool's Commit and Score requests in the order they were made, and have the parties close a list after a refusal or Next::Spent.

## Formal verification

The source has been translated into Lean, and the theorems are in [lean/ties/Refine/Ogive](../../lean/ties/Refine/Ogive). They are refinement proofs, from the code to the model. The comparison is between the code and the specification (written as functions on exact integers), over the three forms and the 16 parameter sets. The static bounds of [lean/Ogive](../../lean/Ogive), which assume classical queries and one party corrupt from the beginning, apply to the keeper's steps as the specification defines them, with one keeper per party that is never renewed or restored ([OgiveGame](../../lean/ties/Refine/OgiveGame)). There they hold over typed random tables, with an ideal key on a uniform matrix and, among three signers, ideal pools. The adaptive bounds are not lifted to these steps, and no bound reaches down to the code itself.

The refinement proofs leave F, ML-DSA-87, ML-KEM and the weights of a pool's check abstract, as arbitrary functions that return. FIPS 204 hashes with SHAKE. Working through the state of a sponge, the framed hash has laws that no random oracle satisfies. The specification leaves the kinds and order of refusals unconstrained, and they are read off the code. Calls are considered on well-formed groups, signers and pools, and on states produced by the crate. States are constrained up to what later calls read of them, not beyond.

| Rust | Theorem | What it says |
|-|-|-|
| Row, describe, group, Signer::recover | recovers | The parameter sets are those of the tables. Check and Recover return on all data and give the specification's group, signer and refusal. |
| KeyGen, Relay | generates | Each step returns on all messages and gives the specification's message, state and refusal. |
| Signer::toss, Making, PoolRelay | makes | The same for pools, with the circuit of kits and the levels of Nunatak's check. One gid must have one set of terms, and each stream of a point must hold a draw that is no node, which is not shown for SHAKE256. |
| Keeper, read_list | keeps | Each call returns on all requests (a List of at most 2^30 bytes) and gives the specification's reply, state and refusal, on pools made under the terms of the key. |
| Coordinator, Stocking, Session | coordinates, verifies | Each call returns on all replies and gives the stated requests, state, signature and refusal. A signature leaves only after Verify of FIPS 204 accepts it. One gid must have one set of terms and one pid one form. The claims take messages of at most 2^30 bytes and at most 2^30 free attempts at a coordinator, on states that the crate made. |
| none (the specification alone) | once, frees, approved, counted | Along any calls on one new keeper, whose pools come with no link key, no attempt is drawn or called twice, no kit serves twice, and no attempt up to a called place serves again, counted by pool and number. Later places return to the supply only on the own seal or on the showing of a pass. Each open list has the message hash and set of an approval, or of a help that names T others in the set; that an approval serves one list, and that these others replied, is not claimed. The circuit has the gates and layers of the text. |
| frame.rs; hashes and ML-DSA of rime, all-live and nunatak | hashes | The bodies are SHAKE256, KMACXOF256, cSHAKE256 and ML-DSA, with loops cut at the bounds of mldsa and the test on [blank](../../specs/definitions.md#reports-and-committees) identity keys, so ML-KEM alone stays outside. |
| none (the specification alone) | Agrees | On states that agree, which no theorem shows a run to set up: pads and gates cancel in a block; the link string of a Commit reads nothing of its block; an Open takes a string where the pool has no link key, and else passes on the held string alone (that other calls keep it is not claimed); the word of a stage names the first verdict of 1; the three parts of Release add up before their seals; and the coordinator follows the chains of two pairs. The table of a kit meets its formula. |
| none (the specification alone) | OgiveGame | The keeper's steps in the specification are played in both games of the model against a classical adversary. The hashes are typed random tables, of which no single function on bytes is an instance; the key is ideal, the matrix uniform, the keys of parties and pairs and seeds are names, pools and kits among three signers are ideal, one party is corrupt from the start, keepers are never renewed or restored, and the calling program ends the pool of a Commit whose pads run out, which the specified step does not do (parameter sets 15 and 16, under 2^-430 a pad). There a forger against the steps gives one against the model, so both bounds hold in numbers for these steps, down to MLWE (on Gaussian pieces not the instance of ML-DSA-65) and SelfTargetMSIS. The message forged is one for which no list has a reply to List or help from each honest party of its set, or one that fewer than T parties, corrupt ones counted, approved. The calls of the reductions are counted and their work is not. No claim bounds the signatures for one approval. Samplers and pads equal the model's, and so do key check, count and the circuit of a kit among three signers. No bound speaks of the code on its own hashes, of key generation, of the making of kits or of the coordinator. |
| none (the specification alone) | apart, views, binds | The listed secrets, pads, MACs, views, digests and signed values of key generation and of pools are bytes of the framed hash under heads of their own, on listed inputs. The values signed in the rounds, the name of the key, the digests of coins and deals and the MACs of pools are equal under all hashes only on equal inputs. The proof of a pool is outside. |
| whole runs | keysRun, Witness | At toy functions, three parties and four parties run key generation and recover, all forms run to a first test with no pick (its request, and the later messages of a pool of three signers, are made by hand), and one party passes Call or Release on requests made by hand. The coordinator with one party of two pairs reaches a signature only on replies fitted by hand: witnesses run on toy functions with parts made by hand, and none reaches a signature of all parties. As a test and not a proof, the compiled translation plays the whole runs of the vectors, with stand-ins for ML-KEM and the Keccak permutation ([ogive-run.sh](../../lean/ties/test/ogive-run.sh)). |

Some of these theorems depend on bounds or premises about streams. The theorem on hashes has SampleInBall read at most 256 bytes of its stream, matching the code, and after those bytes ML-DSA neither outputs a signature nor accepts one ([bound](../../lean/BOUNDS.md#s4)). Since nothing bounds the code's loop, the refinement of pools assumes that each stream of a point contains a draw that is not a node ([premise](../../lean/BOUNDS.md#s34)). ML-KEM's sampling loop likewise has no bound and has not been translated. The refinement of the key-generation code accordingly takes as a premise that every call to ML-KEM returns, and makes no statement about a run in which some call does not ([premise](../../lean/BOUNDS.md#s43)). At parameter sets 15 and 16, the game has the calling program drop the pool of a Commit once all 1,100 bytes of a pad for its 768 digits are consumed. The specification differs: it aborts the step and keeps the pool ([bound](../../lean/BOUNDS.md#s35)).

Whole runs are beyond the reach of the theorems on the code. In particular, these theorems do not show that honest parties agree, that a second block on a pool opens, that the coordinator's link strings and free attempts are those of the parties, that a signature needs approvals across parties, that two names of attempts mean two nonces, that a kit holds the true verdict bits, that a false gate fails the check, or that pads, seals and chains hide or bind. They are silent on how often a key check passes or a list yields a signature, and on how close the samplers and the score are to their exact distributions.

Rust's move semantics and the caller are left to guarantee four properties:

- a state is used once;
- fresh bytes are fresh;
- a party has one keeper;
- the record of a pool has one Coordinator.

The specification admits a second keeper with its own pools, a case the theorems leave aside. The proofs exclude the compiler, the translators, the models of Rust's library and of num-bigint, allocation, timing and wiping.

Tests in src check the vectors of steps, score, Round, parameter sets and kits. The vectors of keys, whole runs and a late false claim are checked in tests/vectors.rs, and the vectors of refusals in tests/refusals.rs. Changes marked kill in [mutants.tsv](mutants.tsv) each break a proof, while those marked pass leave the proofs intact.

## Testing

| What | How |
|-|-|
| The bytes of sections 4, 5 and 7 to 12; refusals | A [Python reference](reference) forms the [vectors](vectors) again: keys, whole runs on cells and grids, runs on dealt keys and ideal kits, a late false claim, and refused calls, some of them on edited requests, with what each leaves free or open |
| The score, Round and the parameter sets | Score and Round meet vectors that [two](../calc/variants/ogive_integers.py) [scripts](../calc/variants/ogive_grid.py) compute in exact integers. The scripts test parameter sets 1 to 12 against the five conditions of Theorem 1 on counts, and the grids against those of Lemma 5. A test holds all parameter sets against [a copy](vectors/rows.txt) of the tables of the specification |
| The rules in src/switch.rs | A test drops one rule behind a switch that exists only in tests. An attack then works, and it fails with the rule in place. Attacks on blocks and lists run on cells and on a grid (parameter sets 1, 7, 13 and 15) |
| Key generation and pools | Tests play a cheating party against (V2), (V4), (V6), (V7), the identifiers and the checks of a pool, and evaluate the circuit of kits on plain bits |
| The checks of descriptions, key generation, Check, Recover and pools; what pads, tags, MACs, salts, digests and masks read; failed draws; link strings, the coordinator's record of pools, attempts that return to its supply, and the wiping of heap and stack | A test fails under each changed line of [tests/mutants.tsv](tests/mutants.tsv) |
| Hostile bytes; timing | tests/hostile.rs and tests/keygen.rs replay a sample of changed messages. A run of all their cases (HOSTILE_SECONDS=0) meets no panic and no false signature. ../ct.sh finds no branch, address or division on a secret, on honest runs of each form and on runs in which one changed message makes a party refuse or go on from false values. The runs under ct.sh reach no failed draw, no false value under a true MAC, tag or signature, and few refusals on public values |

## Limitations

- Once key generation is over, corrupt parties are not identified. A single party can spoil a pool, a block, a count or a part undetected, and a list that stalls uses up as many as 64 attempts.
- If a link string is altered before the first Open that passes, its party gets a false link key, and lists on the pool consequently fail. Later Opens fail as well unless the altered string is sent again, and the calling program then forgets the pool. A string altered on its way to the coordinator and restored on its way to the party spoils the coordinator's record, after which lists on the pool fail until another block opens.
- Until forget is called, parties can hold free attempts that the coordinator has dropped. This arises after a refusal in Session::step, or after a release on a list with attempts of a pool that only the coordinator has forgotten.
- Attempts that the coordinator counts can be missing at a party. This follows a lost Take, Reclaim or Call with no reply, or a false key from a corrupt party that reads the other replies to Release first. The loss covers each list that names one of these attempts, with that list's attempts and approvals, until those attempts are used up or their pool is forgotten. A Reclaim, or a Call with no reply, is treated as lost when its party has forgotten either the pool named by the list or the pool of one of its attempts, and the coordinator had not forgotten that pool at the last Session::step. For this reason, the calling program should forget a pool between lists whenever possible. Regardless, it must forget a pool that no request has used for a time shared by parties and coordinators, and the coordinator must forget it first. A coordinator that keeps using its pools is not stopped by this timeout.
- If one of three signers repeats the bytes of a toss, it reveals masks of its kits (a test in src/making/tests.rs) and [counts as corrupt](../../specs/ogive.md#14-what-the-caller-must-ensure). Some bad inputs are refused by the code:
  - calls refuse fresh bytes that are all zeros;
  - KeyGen::start refuses fresh bytes that equal the seed;
  - a toss of three signers refuses two equal strings.

  No check detects bytes that repeat across calls.
- For four rules that have a switch, no test shows an attack succeeding when that rule is the only one removed:
  - With the identifiers in Load removed, the coordinator reads part of a piece among two pairs only if the test additionally skips a tag of (V6) manually.
  - Without the rule that a link key is taken only once, a later clone reveals its flags only when pads omit its string as well.
  - If Take does not test the party's own seed, one of three signers frees attempts that no partner has opened. A list's coin stops them, and no test shows a leak.
  - If the MACs of Swap omit the digests, two chains ending in the same last point both pass. Because that needs a 256-bit collision, the test alters a verifier's state instead.

  The Picks switch is an aid to testing and removes no defence.
- There is no switch for the other checks of key generation, for the pads, salts, running digests, MACs and tosses of a pool, for the gid in (L2), for the common mask or for the digest pb. Tests confirm that each refuses or reads its inputs; none plays an attack in which only one of them is removed.
- Certain failures are forced by tests. A test forces a failed draw of a nonce, of noise or of a piece by flipping its verdict, or, on a grid, by a variance belonging to no parameter set. An exhausted pad is forced through a grid size that belongs to no parameter set. Tests additionally feed a shift bytes that run out, and flip the verdicts of ExpandA, of the identity key and of a signature. SampleInBall is never run short by any test of the crate. The tests of gauss and rime make the samplers fail through their own bytes.
- A supply of attempts is tied to one set of parties. It is lost on a restart, or when the calling program ends it after a shared idle time. Memory use is about 30 kB per attempt for three signers and 18 kB for two pairs ([the count](tests/common/held.rs), which a test holds against the fields), and a pool of three signers needs 31 or 32 rounds.
- If a share fails the key check (Abort::KeyCheck), key generation finishes with no key. The rate is one or two runs per 100, and close to one run in five for two pairs on Gaussian pieces, where no piece is redrawn ([counts](examples/key_rate.txt), from `cargo run --release -p ogive --example key_rate -- 1000`).
- There are parameter sets for three signers among three to five parties, and for two teams with up to 16 parties in total. The crate has no key acknowledgement, no repair and none of the locks of Rime's bound option. Hence a party whose key-generation run is cloned or repeats its bytes [counts as corrupt](../../specs/ogive.md#14-what-the-caller-must-ensure). [A paper proof](../../proofs/ogive-cloning.md#6-key-generation-and-the-specified-form) covers such runs for classical queries, in the setting where timing reveals only failed draws. It needs one run that certified the key to have had fresh bytes, no clone and a party that is never corrupted.
- A toss sends its fresh bytes unmodified, without hedging under a long-term key, as the proof assumes. Signer::recover does not take an expected gid.
- Key generation, Round and the key check are those of rime, rime-earned and all-live (with its bound 1,250), on this crate's types, and are covered by this crate's refinement proof.
- Signer::recover and KeyGen::reply need at most 700 KiB of stack; a party's other steps, Relay, PoolRelay::round, Stocking, group and Session::step need at most 270 KiB. Under debug assertions the limits are 460 KiB for identity_key and KeyGen::start and 400 KiB for Relay, group and Session::step. These bounds are enforced by [tests/freed.rs](tests/freed.rs), and with a smaller stack the process aborts.
- T counts nothing but approvals. When N = 3, or in a team of two, losing a single seed ends the key.
- The paper proofs handle [quantum queries](../../proofs/ogive-quantum.md#2-the-theorems) in the setting where timing reveals only verdicts. Assuming MSIS, they [bound the signatures on a message](../../proofs/ogive-notions.md#1-model-and-theorems) by its opened lists. They establish [the strong form](../../proofs/ogive-notions.md#5-levels) only for two pairs in the form with slots, against classical queries and with no clone. Machine faults lie outside them.
- Wiping is [a best effort](../README.md#security-considerations), and it extends as follows.
  - Heap secrets are wiped on drop. The identity key that a call rebuilds to find its place is wiped on drop as well, since a fault can strike it.
  - Every step of a party, apart from keep, drop_blocks and the drop of a state, overwrites part of its stack.
  - tests/freed.rs runs parameter sets 2, 10, 14 and 15 under this workspace's release and test profiles, both honestly and with refusals in key generation, pools, blocks and lists. A step makes it fail by clearing too little of its stack, or by leaving bytes in freed blocks or dead frames that are not explained by the messages, the coordinator's work and a twin run on other seeds. The test tolerates a value that leaves later in the same run, a value of few bits that the twin leaves too, words holding an address or a number above -2^8 and below 2^16, and fewer than 9 unexplained bytes in each 16 of a block and fewer than 24 in each 32 of a frame. No other parameter sets are examined, and the test exercises no failed draw and no run that fails the key check.
  - ../ct.sh does no more than list what remains.
  - Freed blocks contain copies of what a step sends and, following a failed draw, the padded bytes it would have sent. Through padding, old bytes of the stack reach the heap. The test finds no freed block of a party holding a run of 32 bytes from before the step.
  - ct.sh counts as many as a few hundred marked bytes in dead frames after a step before the message, and tests/freed.rs finds none there that messages and a twin run leave unexplained.

## Related documents

[Measured prices](../../benchmarks/designs/ogive.md), [translation](../../lean/ties/Rust/Ogive).
