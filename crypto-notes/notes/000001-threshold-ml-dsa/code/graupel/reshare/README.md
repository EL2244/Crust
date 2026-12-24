# graupel-reshare

## Overview

The crate implements resharing for [Graupel](../../../ideas/test-hidden/graupel.md) as specified in section 8 of [the specification](../../../specs/graupel-keygen.md). Over seven rounds, via an untrusted coordinator, T or more parties of an old committee transfer the opening key to a new committee that has a new threshold T'. The public key and the table stay the same. The crate is used alongside [the core crate](../core/README.md).

In this README a *place* means one party of one committee, and a *host* is the machine that runs a party and stores its shares. One host may hold several places, and a duty of the host covers all programs, places and runs on it.

## Usage

    cargo run --release -p graupel-reshare --example demo  # 2 of 3 to 3 of 4, then the key file and a signature
    cargo test -p graupel-reshare                          # honest runs, cheating, altered messages, vectors
    bash bench.sh graupel-reshare                          # rows at the common cells
    python3 tools/test-mutants.py graupel/reshare              # the tests on each change of tests/mutants.tsv

## Rounds and calls

A row of the table covers one round, or several rounds together, with its checks. The party's calls are in the second column and the coordinator's in the third.

| Step and checks | Party | Coordinator |
|-|-|-|
| Admission (R1, R2, no key twice, the table, no share at the place) and 1 | start_old, start_new | start, greetings |
| 2: tags on the run | join | joined |
| 3: dealing, with a tag to each new party | OldJoined::deal | dealt |
| 4, 5: the test of these tags, shares, weights and their tags | add, weigh | fresh, weighed |
| 6: lists | NewWeighed::list | lists |
| 7: no share at the place, R3, R4, R5, the stored share, the mark | NewListed::store, NewStored::finish | stored |

## Assumptions

The adversary corrupts the coordinator, fewer than T old parties and fewer than T' new parties. We assume that ML-KEM-1024 is secure and that the hashes, oracles and pseudorandom functions in src/hash.rs are what their comments claim them to be. The caller must fulfil the obligations listed below. The caller and its operators also observe rules N0 to N3 and M of [the specification](../../../specs/graupel-keygen.md#9-the-key-file-and-old-shares), concerning storage, tables and key files, and a dealer follows rules N4 and N5 of [the specification of signing](../../../specs/graupel.md#13-duties-that-no-check-enforces).

- **Committees.** Both committees reach the party over an authentic channel, on which no secret that the machine held earlier lets anyone speak (the specification gives two ways), and the party approves them for a single run. One misled old party plus T - 1 corrupt parties suffices for the adversary to obtain the key ([a forgery at 3 of 5](../../calc/security/attacks-graupel-reshare-shares.py)).
- **Seeds.** A party draws, for each committee, an ML-KEM seed and a secret (32 bytes where it receives a resharing) from a sound source, independently of each other, and erases both along with the share. Since no call hedges these draws, a place whose draw is known or repeated is treated as corrupt. When a run is retried after a new party has stored its share, the retry uses a new committee with new keys, and at its number each party finds its own key.
- **Fresh bytes at the start.** Every start call is given 48 fresh bytes, and the caller then erases its copy.
  - If the bytes repeat at all honest new parties while one new party is corrupt, they can reveal exact equations on the opening key ([40 equations per run](../../calc/security/attacks-graupel-reshare-lists.py)).
  - If they repeat at a single new party, that party can be made to store a false share undetected ([the attack](../../calc/security/attacks-graupel-reshare-shares.py)). That party is then one of the N' - T' + 1 parties described under [Limits](#limits).
- **One share per committee.** A new party does not join a resharing to a committee for which it has already stored a share. start_new and NewListed::store are given the names under which the host files its records, damaged or intact, and refuse if any of those names is for this committee and number ([tests](tests/reshare.rs)). Without both checks, a retry replaces a share whose tags have already been sent. [A toy run at 2 of 3](../../calc/variants/graupel_hosts_inputs.py) lost the key while its one cheater stayed silent (1 of 1 runs, and 0 of 1 under the rule).
  - The host compiles the list of names anew for every call, and, for store, in the same step as its write. It deletes no share while the keys of its place still exist.
  - The names do not disclose an ML-KEM key that a second committee lists again.
- **Storing before the last tags.** A new party durably stores its share, the table and NewStored before it sends its last tags, and keeps them no matter what comes back.
  - NewStored's bytes include the tags the party expects, and they are secret. Reading them is enough to give the party a false mark and, with it, [a key file that holds while an honest party has not stored](../../experiments/attacks-graupel/tests/reshare.rs).
  - The party's own tags are the ones the other parties expect, and they therefore stay secret until the write is durable. Dropping NewStored and the last message wipes them.
  - When the write is refused or fails, the caller holds no copy in memory, and the store keeps whatever the write left in it. The caller sends only NewStored::sent.
  - The caller stores the record and NewStored, authentic at rest, under graupel::mark::name, which covers the group key, the committee and the number. A name derived only from the public key would overwrite the old share. A new name does not confer the right to write.
  - After its last step, an old party retains its share.
  - Anyone able to write to a store of secrets counts as corrupting its party, because a false store can be loaded, and blind writes combined with loads can read it, even under a tag. No one else may write to it.
- **Order of steps.** Because each step consumes its state, the steps run once each and in order. Replies do not identify their round, and each step therefore reads its reply as the one that is due. After a refusal the run is over at that party, and NewStored::finish is the only call that may be made again.
  - The caller's framing, as section 8 requires of the host, identifies the round, and identifies the run by a label that never repeats at the host. Out-of-order messages are dropped by the caller.
  - In the start, the coordinator's caller names its run the same way, and it drops every message that carries another name or comes from a round that is not due. Hence, for a later run, a party that ran on the start of an earlier run of the coordinator needs the request approved once more.
  - The last tags are passed to NewStored::finish at their place, never to a step of a run, so they cannot arrive out of order.
  - A resend by the caller repeats the same bytes and nothing else.
- **One key per place.** Each place handles a single key and table.
  - When drawing the keys, the host binds a new place to its key. It durably records the kind of run, the order and the key before the public key goes out, and adds the committee once the place is told it.
  - It refuses any run on a different key, both at admission and at the write. [Tables](../../../proofs/graupel-keygen.md#13-hosts-operators-and-readers) set out these obligations as steps.
  - No share is written by a place whose keys have been erased.
- **Key files.** The host acts on a valid key file (graupel::ext::key_file_holds) under the key of one of its places, once its operator has given the word that rule M asks.
  - It first stores the file, then ends and erases all that its places of this key hold at lower orders, erasing the shares last. Places of other keys are left untouched.
  - After that, it refuses, at admission and at the write, every committee of this key whose order is below the file's.
  - A stored file of higher order is not replaced by one of lower order, and erasure is triggered only by a strictly higher order.
  - KeyShare::retired_by makes this check when a share loads. When none loads, the host decides from the key and order stored with the place (graupel::stored::file_order).
  - When it restarts, the host first redoes any erasure.
  - The file requires a route that does not pass through the coordinator, to old hosts and to the hosts of committees that were given up.
- **The first committee.** The first committee is recorded by a dealer through Committee::register. This call checks the order, the sizes and the keys, and rejects shares that either already have a committee or differ from what the dealer produced ([tests](tests/reshare.rs)).
  - Since the core's Dealt::register accepts a hash and performs no checks, a dealer of this form does not call it. Once it has taken a repeated key, no resharing starts ([0 of 3 sets at 2 of 3](../../experiments/attacks-graupel/tests/reshare.rs)).
  - No host may call either function on a stored record, because a stored record lacking a committee reads as dealt.
- **Shares at rest.** From the moment its write begins, a share exists, whether damaged or intact. An existing share is erased by neither a timer nor an operator.
  - The share sends tags, accepts a mark, signs and deals only while it is durable and reads back intact.
  - The caller writes the share and the tags by their sealed calls, and loads them by unseal under the name of the loaded share. The handle and the number are inside the tags, and finish compares them with the share.
  - The caller makes the table durable before the share, and begins every write of a share by making the binding of its place durable.
- **The mark.** The mark is kept apart from the share, authentic at rest, and storing it never rewrites the share.
  - Because KeyShare::encode ends with a byte for the mark, the caller writes the share one time only, unmarked. After the share is marked, the caller stores the bytes of graupel::mark::to_store and, after every load, calls graupel::mark::restore.
  - Where a host has several places, it keeps each mark under the place it belongs to.
  - Once a place has been told of a run, it accepts no record from a dealer.
  - The mark's bytes name the group key, the committee and the party under the coin key; set_mark does not check this. A mark kept for the key only would let a new share sign a false key file, [one that holds while an honest party has not stored](../../experiments/attacks-graupel/tests/reshare.rs).
- **Abandoning a run.** Before a run is abandoned, or before a host that has not stored is retired, the keys of the place are erased, in a single step together with the check that no share exists. Abandoning ends every run and approval of the place.
- **Atomicity of checks.** Admission, and each check listed above, makes up a single step with the start or write it guards. None of them overlaps an erasure on the same host.
- **Order numbers.** Every new order number is larger, by a small step, than all numbers already issued for the key. Once another committee of equal or higher order has been approved, operators tell their places no request. A key is reshared no more than 2^22 times, counting failed runs.

## Verification

The Lean module Refine.GraupelReshare proves the following about the translation of this crate.

| Theorem | Statement |
|-|-|
| refines (Refine.GraupelReshare.Main) | Assume that ML-KEM and the hashes answer as in the model, and that the caller's list of names contains the party's committee and number exactly when the party holds a share. Then each round of an old signer or a new party takes the step of the resharing model, on all incoming bytes and without panicking, or aborts, on bytes that encode no message and, in round 1, by checks on key, committee and table that the model lacks. The coordinator's calls, place_taken, the mark and the kinds of abort satisfy a separate specification, since the model has none. In round 4 the aborts occur in this order: the length, then the tags, then the points. |
| hashes | The crate's hashes are SHA3-512, cSHAKE256 and KMACXOF256 under their labels. Distinct inputs of the model's PRF reach them as distinct strings. So do distinct well-formed inputs of the model's hash (at least one of them an input of resharing, and neither a sharing nor a block), where tables have distinct hashes. |
| carried, unforgeable (Statement/Game.lean, Statement/Unforgeable.lean) | The setting has random oracles, a dealt key, fixed committees, static corruption below each threshold, honestly generated ML-KEM keys and the model's caps. In this setting, a classical forger against machines that sign and reshare through the calls of graupel and of this crate yields a forger against the model. The model's bounds therefore hold at both moments, up to the error within which the engine is correct. |
| from_cca_and_lattices | In those bounds, four assumptions replace the terms for many capsules, the generator and key-only forgery: IND-CCA of one ML-KEM capsule, LWE modulo 769, MLWE and SelfTargetMSIS. The IND-CCA step holds under caps on capsules and three rates that are premises. The terms for the hash, the PRF, ring-LWE, circular security and the lock remain. |
| Raw.unforgeable (RawGame.lean) | The bounds of unforgeable hold, with (qH + 2^14 (M + 1)) 2^-359 more for qH calls and M messages, when the labelled oracles of both crates, the weights among them, are read from uniform bytes that the forger reads too. |
| Kmac.joined, Sha.joined | The same bounds hold with the five terms on the PRF read at KMACXOF256, under one independent key for each name and with 2^14 (M + 2) 2^-370 more for each term, and with the term on the hash read at SHA3-512. The second takes two laws on code that is not translated, on the digest of a block and on the hash of a table. These forms are not joined with Raw.unforgeable, from_cca_and_lattices or the folder Refused. |
| Pins.wonAfter, Pins.allowed | A forgery counts after any traffic, moves of the key among the committees of the line included, that leaves out one honest signer of each request for the message, if each committee has fewer corrupt machines than its threshold. The caps bar no step of a log with fewer than 2^32 events. |
| atRest, atRestOpens (MainStored.lean) | NewStored::sealed writes a name and the tags under the core's checksum. On strings of up to 2^24 bytes, unseal accepts exactly such a string under the name it is given, provided the name ends with the number of the record's party. No game runs these calls. |
| reaches, control | The premises can be met at 2 of 3 with the crate's hashes and a stand-in for ML-KEM. In that instance an old signer and a new party pass their rounds on messages constructed to pass. Under the name of its stored share, the new party refuses the same start and store, and the claim on round 7 fails on a false list of names. |
| gated, reached (Witness/Dealing.lean) | Round 4 returns a state only on the due tag of each old signer. With a stand-in for ML-KEM, some party that receives points passes round 4 on a reply constructed to pass, and two replies of one length that are equal after the tags reach both aborts. |

These theorems regard each call of ML-KEM as one that returns. ML-KEM's sampling loop is not translated and has no bound on its step count, so this enters as a premise, imposed on all seeds, valid keys and ciphertexts. A key is valid if it passes the checks of FIPS 203 and is not [blank](../../../specs/definitions.md#blank-keys). The bounds ask that every seed give a valid key ([bounds and premises](../../../lean/BOUNDS.md#s69)), which fails for at most [a share 2^-113](../../../proofs/varve-padding.md#6-how-ml-kem-spreads-its-coins) of the functions inside ML-KEM: d has 2^256 values, and each gives a blank key with a chance under 2^-369. In Raw.unforgeable, a coin of signing whose list of pieces is at least 2^61 bytes long keeps the model's answer, and no party forms a list that long ([the bound](../../../lean/BOUNDS.md#s97)).

### Scope of the game

Machines in the game:

- run one build;
- draw fresh seeds and ignore batch identifiers they have already seen;
- never restore a state or remove a share, and pass the name of the share they hold in the same step as the write;
- refuse a line of committees in which some ML-KEM key appears more than once;
- do not disclose the kind of an abort;
- never mark a stored share.

The last condition leaves a deployment that calls NewStored::finish outside this game, for ordinary messages as well as key files. Marked.unforgeable (Marked/Statement.lean) does without it: machines receive this call on any bytes and at any time, mark their share, and sign their key file from batches beginning after the mark. That bound counts a message at the first online round, holds record and mark in memory (graupel::mark and NewStored::sealed do not run), and lacks a form at the last message, from IND-CCA or for refused requests. No witness runs a machine from its initial state up to the mark.

### Loss of the key

When T - 1 old members are corrupt, any command, refused or not, to reshare toward a committee in which the corrupt parties reach its threshold causes the key to be treated as lost, and no later forgery counts. The bounds of unforgeable for a caller that checks each request against the line are in the folder [Refused](../../../lean/ties/Refine/GraupelReshare/Refused). There, an unanswered request is not consent. A request that an honest member acts on does count.

No Lean run on the calls of the crates extends to a signature across resharing.

### Components outside any proof

- ML-KEM (src/ext.rs, under five premises);
- the dealer and Committee::register;
- loading the table and the lock;
- the circuit, the compiler and the translators;
- the models of the standard library;
- timing and wiping.

### Features

The claims about the engine apply to graupel-fhe with all features off. The calls in this crate make no use of an engine and do not vary between builds. Its default features, `parallel` and `simd`, turn on threads and vector kernels in the signing engine, and their equality with the proved code is backed only by tests. The proved build is the one made with --no-default-features.

### Mutants

Any source change that mutants.tsv or mutants-stored.tsv marks kill breaks a proof, while a harmless change does not.

## Limits

- **False shares.** The check on shares is binding only if T' new parties are honest. N' - T' + 1 corrupt parties can therefore have false shares marked, and [two corrupt parties at 3 of 4](../../calc/security/attacks-graupel-reshare-shares.py) succeed in doing so.
- **Old shares.** Until their hosts erase them on a key file, old shares open the key ([two old shares give a forgery](../../calc/security/attacks-graupel-reshare-shares.py)). The erasing falls to the caller. One new party that stays silent blocks all marks.
- **Last tags.** They may come at any time and by any path, but all in one call of NewStored::finish.
- **Repeated keys.** The refusal of a key that appears in both committees looks no further back than one committee.
- **Tags on a dealing.** These tags name the run; they do not name the values. They stop a new party from forming a share while some honest dealer has yet to deal. This matters only to the proof under adaptive corruption, which Lean has in a coarser form on the model, with these tags. The theorem refines compares values, which is why it does not capture that the check precedes the sums.
- **Constant-time trace.** code/ct.sh traces one run on the engine in the clear, starting at the seed of the dealer and leaving out its main rows (examples/ct.rs).
- **Wiping.** Wiping is done on a best-effort basis, within [the limits common to all crates](../../README.md#security-considerations). tests/wipe.rs finds no seed, fresh string, key, last tag or share in freed heap or dead stack, in the test profile and in the release profile.
  - It looks for the shares of one old and one new party, and for the old one also under its weight. In dead stack it scans each run of eight bytes, and in freed heap some runs of 16.
  - tests/step_wipe.rs forms the coins and secrets of all capsules, the pair keys of the run, points, pads, blinds, phases and sums, and compares them against the messages. No match appears after any call of an honest run, or after thirty refused calls, for which the search extends to the expected tags. Each call, it finds, overwrote the stack below its own frames.
  - Neither test looks in freed heap for hash states, keys inside ML-KEM or values inside a transform.
  - Any change in tests/mutants.tsv makes the tests fail. Such a change leaves a secret behind, removes a stack wipe, or weakens a check of a party, the coordinator or the dealer.

**See also.** [Measured rows](../../../benchmarks/designs/graupel.md), [Lean model](../../../lean/Graupel/Statement/Resharing).
