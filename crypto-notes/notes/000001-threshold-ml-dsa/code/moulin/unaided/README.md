# moulin-unaided

The crate is an implementation of unaided Moulin. In a group of up to 128 parties, any $`T`$ of them sign under one ML-DSA-65 key that an unmodified FIPS 204 verifier accepts. The protocol tolerates a corrupt coordinator and up to $`T - 1`$ corrupt parties, and key generation is dealerless. While the message is still unknown, the parties use MPC to prepare a batch of attempts. An attempt pairs one nonce with one challenge. After that, four online rounds produce the signature.

The parties and the coordinator are all state machines that map bytes to bytes. The caller moves the messages between them, looks after the shares and gives each session a fresh secret seed. To open a session, call `Keygen::party` or `Keygen::coordinator`, or the matching entry points of `Batch` and `Reshare`. A party added by a resharing starts from `Join::party`.

## Specification and security model

The specification for this crate is [moulin-unaided.md](../../../specs/moulin-unaided.md). Beneath it lie the [signing layer](../../../specs/moulin-signing.md), which the crate [moulin-core](../core) implements, and the [preprocessing engine](../../../specs/moulin-unaided-engine.md), which the crate [moulin-mpc](../mpc) implements along with the channels, programs and MACs.

Section 1 of the specification defines the security model, in which the adversary controls:

- the coordinator;
- the network;
- fewer parties than the threshold in each committee that holds the key or has ever held it, or to which a threshold of holders, counting corrupt ones, agreed to move it.

[The main proof](../../../proofs/moulin-unaided.md) is for static corruption and [another](../../../proofs/adaptive-moulin-unaided.md) is for adaptive corruption. The adaptive proof and [the proof for a repeating source](../../../proofs/resets-moulin-unaided.md) depend on the pads labelled nonce-pad, check and reveal, and these pads are part of the code. Both proofs are in the random-oracle model and assume the problems they name. In the main and the adaptive proof, the bound on corrupt parties is assumed for each committee that is named to an honest party. [One more proof](../../../proofs/second-committees.md#4-unaided-moulin), about forgery under the standard key in four rounds, requires it only of the committees listed above. A binding call receives its message or committee from its caller and does not accept bytes from the coordinator that differ.

## Running

    cargo run --release -p moulin-unaided --example demo             # 17 of 25 sign under FIPS 204's key; "small" for 2 of 3
    cargo test -p moulin-unaided                                      # runs, cheating coordinators, hostile messages, vectors
    cargo test -p moulin-unaided --features carries                   # these, and runs, hostile messages, streams and pads by carries
    FULL=1 cargo test -p moulin-unaided --test provenance --test premises  # hidden and opened values against the clear layer, streams, pads
    cargo test --release -p moulin-unaided --test stats -- --ignored  # distributions of z and of the verdict, with controls
    bash check.sh reference moulin-runs                         # the second program; also -layouts, -programs, -sessions, -varied, -lattice and -carried
    cargo bench -p moulin-unaided --bench rows -- quick               # rows of bytes, rounds and time; cells by name in place of quick, e.g. 17-of-25
    cargo bench -p moulin-unaided --features carries --bench rows -- quick products=carries  # the same on engine::Carried
    cargo run --release -p moulin-unaided --example counts -- standard 2 3 1000 128 40  # public values of honest runs, for calc/security/statistics-crates.py
    bash ct.sh moulin-unaided                                         # timing in a key generation on engine::Lattice, and in the other sessions on the plain engine
    CT_EXAMPLE=ct_lattice bash ct.sh moulin-unaided                   # timing in a resharing and a batch on engine::Lattice
    CT_EXAMPLE=ct_carries CT_FEATURES=carries bash ct.sh moulin-unaided  # timing on engine::Carried

## Layout

The cover of section 8 is the mask, built from MACs, that vanishes when the test truly passes.

| Step of the specification | Code |
|-|-|
| 3.1 Rounds and the digest | moulin-mpc; `rounds` for the fields of these sessions |
| 3.2 Pairwise keys; ML-KEM on bytes | `deal::Encapsulated`, `ext` |
| 3.3 Commitments, tosses, the reference string | moulin-mpc; `prepare` |
| 4 Preprocessing: programs and their gadgets | moulin-mpc |
| 5 One-time MACs, Reveal and AssertZero | moulin-mpc |
| 6 Key generation: dealing, the program, share conversion | `keygen`, `deal`, `keygen::program`, `convert` |
| 7 A batch: its program, loading the key, fixing $`\mathbf{w}`$ | `batch`, `batch::program`, `placement`, `load`, `batch::lifting` |
| 8 Signing online, four rounds, the cover | `sign` (sessions), `online` (pure steps: `open_w`, `open_v`, `open_check`, `respond`, `assemble`) |
| 9 Resharing | `reshare` (old parties), `reshare::join` (new parties) |
| The mark; the consent to a move; the forms of $`M'`$ | `share::Mark`, `Keygen::round`, `Join::round`; `share::Consent`; `sign::framed` |
| 10 Checks | `Abort`, whose variants name the checks |
| The engine (its own specification) | moulin-mpc: `engine::Lattice`, and `engine::Plain` (feature `insecure-engine`, for tests only) |
| [Products by carries](../../../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional) and the name `moulin-c` (feature `carries`; [proofs](../../../proofs/engine-carries-forms.md#2-unaided-moulin)) | `labels::CARRIED`; moulin-mpc: `engine::Carried` |
| Committee, task, stored share, group key, appendix of bytes | `committee`, `share`, `binding`, `labels`; the task in moulin-mpc |
| Key sets 5 and 6, for keys that serve only [blocks](../block) | `committee::BLOCKS`, `Committee::key_params` |

## Obligations of the caller

The crate performs no disk I/O, which leaves the tests of C1 and the storage tests on a party's stored records with the caller. The authoritative wording is that of sections 1 and 9 of the specification.

The obligations below are phrased in the specification's terms:

- A machine holds places in committees, and each place comes with an `Identity`, a seed and, later on, a share.
- An order number is attached to each committee of a key.
- A key file names a committee and a sharing of the key.
- The mark of a share, `Mark`, is issued when the share's last echo has passed.

### Committees and identities

The caller must:

- receive each committee, along with anything a new party is told, through an authentic channel, in messages that include the committee's hash, and with confirmation of each key from its holder;
- for each committee a party joins, draw a fresh `Identity`, and at the start of its first session store the committee's hash (`Committee::hash`) and order number together with its seed; accept no other committee for that identity;
- name new committees for a key one at a time, giving each an order number greater than the numbers of all committees previously named for this key (failed committees count, refused numbers do not); to retry, use either the same committee again or a committee whose identities are fresh.

### Storing shares and marks

The caller is required to:

- during key generation, refuse if the identity was drawn to join a committee through resharing, or if the party stores any share for this committee, including a damaged one; at `Step::Store`, run that test again (two concurrent runs might both store), then durably write a hash of the key beside the identity, followed by the share, before the party sends the message of that step;
- as a new party of a resharing (`Join`), store a hash of the key it was told and then the committee's hash, in one act when its first session starts, and refuse any other key for this identity; refuse if the identity was drawn for a key generation, or if the party stores a share of another key for this committee; at `Step::Store`, run the last of these tests again, then durably write the share before the party sends the message of that step;
- run a key generation with `Keygen::round` and a `Join` with `Join::round`, which return the share's `Mark` after the last echo has passed; write the mark as a record of its own, and only at that point (never at `Step::Store`, and never on finding a share at a restart); read marks from its own disk alone, by `Mark::read` under the identity of the place, which refuses a record whose tag fails;
- call `Prepared::sign_key_file` (which tests the mark) only when its application has consented to this file, because a key file on an unmarked sharing can lose the key;
- at `Step::Store`, refuse any share for a place whose identity is no longer on disk;
- obey rules S0, S1 and S2 of the [erasure proof](../../../proofs/moulin-unaided-erasure.md#1-the-text-in-the-terms-of-the-frame), (sections 1 and 9 of the specification, in its terms), on durable writes, on stored parts that fail and on how a key file is written;
- store shares and marks by place and by name; erase or replace a stored share, marked or not, only through the step on a key file below, never at `Step::Store`; and serve a share even if its last echo failed.

### Key files and order numbers

Section 9 of the specification sets out these obligations. It also lists [three more rules](../../../specs/moulin-unaided.md#keeping-a-key-movable), K1, K2 and K4, for groups that are to move a key again. The three come as a set, because K2 is unsafe without K4. Where they are taken, K2 replaces the wait for $`T'`$ new parties below, and K4 the applications' tests on the numbers that they name, accept and are told. The refusal of committees and shares of a lower order and the step on a key file stay. The caller must:

- give a machine valid key files only from its own application, for each key of which a place stores a share or a hash or which the application otherwise knows, including where the machine holds no place of that key (`GroupKey::accepts_key_file` reads only the key, so the public part of any sharing suffices, and `write` and `read` preserve it);
- give a file to a machine with an old place and no place in the file's committee only with confirmation from $`T'`$ new parties, over the authentic channel, that their machines hold it, where $`T'`$ is the threshold of the file's committee;
- keep the highest file of each key;
- on such a file, refuse from then on committees of this key with a lower order, and at `Step::Store`, shares of this key with a lower order;
- then, in one step, end all sessions and batches of its places of this key with a lower order, drop their unspent consents, clear the memory that these and earlier sessions held, and erase their identities with the seeds, then under each name the mark and after it the share, and finally the hashes and the order number stored beside them;
- repeat this step first at every start (a place belongs to a key by its stored share or, while it stores no share that reads whole, by the hash of the key beside its identity);
- approve no resharing before it has seen a valid key file under the key;
- as a new party, take the key from $`T`$ parties of the old committee, in messages that name both committees and the share, with a valid key file under this key that names the old committee, on any name of a share, and accept an order number only if each of them has accepted it for the new committee, or has accepted a highest number a small step below it;
- agree on each target and its number with the key's other applications before any consent;
- keep across restarts the highest number agreed or told for a key, with its committee's hash;
- name, agree on or consent to only a number a small step above it (one bound for all applications of the key, such as $`2^{32}`$), or that number for that committee;
- count no number that is only proposed or that is refused;
- announce each new number to all machines with a place of the key;
- when told a number, take the least answer of $`T`$ parties of one committee that has shown a valid key file of this key, where the file names that committee and $`T`$ is that committee's threshold, counting no message or answer about a number from a committee of lower order than the highest file of this key that the machine holds.

### Reporting the key to verifiers

The caller is obliged to:

- report a key only if its party has output it;
- have each verifier obtain the key from matching reports by $`T`$ distinct parties of the committee, none of which has given up or retired its place, sent over channels that authenticate the sender and bypass the coordinator, in messages that name the committee's hash and say the key was generated there, or, after the first move, from a record written before that move (section 6.3; the crate does not build reports);
- have each verifier also ask each reporter for a key file that is valid under the reported key and names this committee, so that an honest party holds one; if verifiers skip this, one cheater and $`T - 1`$ honest reports can leave in use a key that has no key file and never moves.

### State and memory

The caller must:

- make these four operations atomic with respect to all sessions on a machine:
  - the start of each session, including a batch's, with the checks that precede it;
  - the check for a stored share, with the act of storing;
  - all of a step on a key file;
  - the clearing of an unused place: check that no share, damaged or intact, is stored there, end its sessions, and erase its seed before its identity;
- drop without delay any `Party` or `Prepared` that it abandons, for dropping wipes it (a `Party` that aborts or ends drops its session unaided, but a round refused because the session's parts are absent from the `Crs` keeps it, as described below);
- run each step whole, once and in order;
- at no time clone, resume or restore a `Party`, a `Coordinator` or a `Prepared`, or any earlier image of its storage;
- keep the `Share` on which a session starts in memory, and not reload it from disk during that session;
- cap the number of live batches, which need no consent, and keep their memory from reaching disk;
- pass each call a fresh seed, and after the call wipe the copy it keeps;
- keep a `Crs` in memory, fill it only through `Prepare`, and share it only among places whose corruption counts together;
- for the claims on old shares, observe [the duties on words, copies and the source](../../../specs/moulin-unaided.md#duties-under-mobile-corruption): a link key drawn with each place, no secret in any backup, journal or swap page, and a source whose earlier and later states betray no seed.

### Sessions and consent

It is the caller's duty to:

- call `crs.prepare_keygen`, `prepare_batch` or `prepare_reshare` (trait `Prepare`) prior to a session; the signers and the attempts come from `Task::read` on `NAME`, or on `CARRIED` for the engine `Carried`;
- following a round that returns `Abort::Task` with nothing changed, prepare and call again; a round of that kind is one whose `Crs` does not have the session's parts, as is the case after `forget_parties`;
- regard each start of a key generation or resharing, retries included, as its consent to that session; at an old party this consent names the share and the hash of the new committee (`Consent`, which `Reshare::party` checks); drop the record of a consent once its start has passed, since that start spends it and the crate keeps no record of this;
- take each call of `Prepared::sign` as its consent to that message on a sharing, in this batch and with these signers (`Prepared::sid` and `signers` identify the last two); a consent covers one request, so a call that passes spends it and a retry needs a new one;
- log each consent with the sharing it was given for (`Share::key_file`), adding, for a signature, the message, the batch and the signers (`Prepared::sid`, `signers`) and, for a move, the index and the target (`Share::index`, `Committee::hash`);
- call `Prepared::sign` and `sign_key_file` only on the batch that the record identifies by its `sid` and signers, since the crate cannot test this, and a consent that names no batch and no signer set earns level 1, not level 4;
- pass the sharing and, for a move, the index and the target from the consent's record, never from the batch, the share or the task;
- build the message with `formatted`, or with some hash that `framed` accepts;
- consider spent any attempt whose first message has been sent;
- give each round of a request the batch it came from: a round on any other batch is refused and, in this crate, ends the request.

## Verification

Charon and Aeneas translate the crate into Lean, and the translation lives in `lean/ties/Rust/MoulinUnaided`. It takes in the calls that the feature `internals` adds, and it omits from the crate only the three calls into ML-KEM in `ext.rs`. At build time the flag `lean` withholds one test from the translators. That test bars a new party of a resharing from the long engine.

The refinement proofs, from code to model, are under `lean/ties/Refine/MoulinUnaided`. They are proved from Lean's three standard axioms, and `TOPS.txt`, in that folder, pairs each theorem with its premises. For 64-bit words, they cover key set 0, plus key sets 5 and 6 in key generation and resharing.

- Subject to bounds on dithers and masks, the online rounds, loading, lifting, conversion and the tests of a new key compute the values of the model (`rounds_refine`, `loading_refines`, `keying_refines`). The three programs open the model's forms, in the order the model uses (`programs_refine`).
- For all incoming bytes, signing returns the reply or the abort that the folder's specification of the bytes dictates (`sessions_refine`). For key generation, batches and resharing the statement is the same, relative to an engine, programs and a reference string that satisfy stated laws (`preparing_refines`). Under that specification, a round has no effect when its reference string does not contain the session's parts, and an old party starts a resharing only upon a `Consent` that names its share and the new committee. The specification sends the model's shares in signing, and in the other sessions after the final check, each step considered in isolation (`joined_to_model`).
- A share names its key file, and `Keygen::round` and `Join::round` issue the mark only together with the share. In that same specification, a signer starts only on a framed message for the sharing of its batch, up to a collision of Hash, and starts on its key file only with the mark of its index (`consenting`). Marks are read back only from bytes that end in the party's tag, and the tag is not claimed to be hard to forge. The games never read marks or records of consent, and the forgery bound holds without them.
- In the random-oracle model, with static corruption, one key, one attempt per request, and ideal preprocessing and channels, a classical forger gives rise to solvers for MLWE and SelfTargetMSIS with the model's loss (`carries`, unrelated to the feature of that name). The game the forger plays is the one in which the code assembles the messages, and its value is the model's (`same_game`). The theorem has a second bound, from key-only forgery and key recovery with $`\mathbf{t}`$ shown. Both hold for up to $`2^{60}`$ attempts and $`2^{61}`$ batches. The model's bounds with the lattice engine, pair keys from a KEM and an active network transfer the same way (`Strict.Main.carries`, `Strict.screened`), with their own premises: among them one try of key generation past the engine's final check, a cap on the encapsulations to each KEM key, messages that fit a slice, and a list of committees that is fixed before the game, each with fewer corrupt parties than its threshold. In `Strict.Main.carries` a read under a missing pair key, which one message on the network can cause, voids the win. `Strict.screened` gives the bound in numbers without this clause, behind an ideal screen that refuses such messages, and a relay signs and a forger wins there along one path (`Strict.passes`). In both games the code assembles the messages after the final check, while the engine, pads and tags stay the model's.
- The calls to SHAKE256, G and SHAKE128 are chosen fresh at each step of that game so that they answer as the oracles do. Over ideal preprocessing, the model takes over on values that the code does not take. On the engine such values do not turn up if each message to be signed fits a slice (`Strict.Main.same_game`). Kept in the model are the order of rounds, the spent attempts, the consent, the verifier, the stored key and sums, the Lagrange weights, the pad on the share of $`\mathbf{s}_1`$ and the test that check shares sum to zero.
- Going by the folder's specification of the bytes, an attempt is spent once (`Spent.Main.once`), and each check, tag, pad and stream is in place, in the order the rounds run (`Guards.Main`). No two draws in one session of one party share a byte of G (`Apart.Main`).
- A message is deemed signed from round 1.
- When $`T - 1`$ parties are corrupt, a single command to move the key to a committee that does not tolerate its corrupt parties is enough for the key to be deemed lost, even if the command is refused. `Refused.carries` lifts this loss under a premise that the caller is responsible for upholding: no honest party deals toward such a committee or runs a session on it.
- Assuming ideal preprocessing and channels, and without falling back on the model, an honest relay guides the code, with positive probability, through key generation, a resharing, a batch and four rounds to a valid signature (`delivers`). The witness is a single path: it has a key, a matrix and a nonzero nonce, but its MAC keys and wide masks are set to 0. It therefore indicates nothing about how often this happens. The message it signs is the empty one, which `Prepared::sign` refuses.
- For each of the two crates, the proofs reject the harmful changes in its `mutants.tsv` (in the same folder as `Cargo.toml`) and accept the harmless one.
- Of the [seeded edits](../../tools/mutant-lists.tsv) (`tools/mutants.py --auto 30` on each crate), all but four break a proof or fail to compile. Two keep all values, and two sit in calls that only tests use.

The theorems do not extend the bound to the sessions on bytes, nor do they state that draws from streams are distributed as in the model, or that an honest batch or key generation on bytes passes its tests. The lattice engine and the crate's programs satisfy the laws stated earlier (`fitted`). Calls to Hash, G, PRF, SHAKE and ML-KEM are external. The proofs take it as given that ML-KEM returns values of its sizes and that SHAKE128 expands each seed within $`2^{20}`$ candidates per entry ([bounds](../../../lean/BOUNDS.md#s28)), and they treat the wiped box of moulin-mpc as `Box`. Erasure, timing, the compiler and the translators are not part of what is proved.

## Testing

The crate is tested with:

- runs to completion, checked by the three public verifiers of [the harness](../../common/harness/README.md);
- coordinators that cheat at each opening;
- one altered message at a time on the plain engine (`tests/hostile.rs`, [all cases](runs/hostile.txt));
- statistical tests with planted controls;
- known-answer files written by this crate from the inputs given in `vectors/README.md`.

[A second program](reference/check.py), written in Python from the specifications, arrives at all the same known-answer files, and its header marks what was taken from elsewhere. [pins.py](reference/pins.py) reproduces the values that unit tests hard-code (`bash check.sh reference moulin-core-pins moulin-layout-pins moulin-rate-pins`). `tests/faults.tsv` lists faults that leave signatures valid while violating a premise on secret randomness, and the files in [runs](runs) note which tests catch them, each under its command. `tests/transcript.rs` checks the runs on the lattice engine, which `tools/compilers.sh` executes only in its optimized builds. The compiled translation replays, line by line, the standard run of `vectors/runs.txt` and `vectors/lattice-run.txt` all the way to a signature that the translated verifier accepts (`lean/ties/test/moulin/whole.sh`).

## Limitations

- Identifiable abort is not provided, and a cheater can spoil any session that it joins.
- The crate counts no sessions, attempts or ciphertexts. The proofs take caps on them as premises.
- The crate keeps no clock. No step ends a session that gets no reply, and from the loading on a resharing holds a share of the key in memory, so sessions that the caller abandons are for the caller to drop. A caller that abandons a new committee should, at each machine, old or new, drop its sessions and withdraw unspent consents before it names another committee, and should send these machines any key files that come later.
- The feature `insecure-engine` (the plain engine, with `Prepared::public_nonce` and `carried`) puts every value in the clear. It is for tests only, and nothing in the build stops a caller from enabling it.
- The feature `internals` adds hidden accessors for moulin-block, which read and build shares and ready batches and read the secret of an identity, under which marks are tagged. Because moulin-block switches it on across the build, shares are readable by any crate in that build. Two of its accessors, `Committee::key` and `Share::keys_for`, take their indices on trust.
- Pairwise keys are 32 bytes, and the ciphertexts that produced them go unnamed in their inputs, so under cloning the bound gets larger as clones are added.
- Wiping is done where possible and is not guaranteed. Attempts are boxed, so that no old stack bytes are left where a void or spent attempt is stored.
  - In one session of each kind on the plain engine, `tests/leftover.rs` paints the stack each time before a party is called. It detects no run of 8 painted bytes in any freed heap block. The paint lasts only through the first steps of a call, so the test sees little of what a round computes.
  - `tests/places.rs` paints nothing and runs on that engine too. At a party, the session's fields that can be empty are inside the block that holds its state. Whenever that block is freed, whether after any round, at an abort or at the end, the test finds it all zeros. The boxes where a batch keeps replies show the same result, and a spent attempt is found to keep one word.
  - `tests/freed.rs` works without paint. Its sessions are of each kind, at three parties: run to completion on both engines (a new party and a request on the plain one), and stopped after each third round on the plain one. When a party frees a block without wiping it, each sampled word or run of small numbers in that block appears in a message or in blocks freed by the coordinator or two other parties.
- Timing: on x86-64 and x86-64-v3, the ring and the engine do not branch or index on secrets in the code that `ct.sh` examines. By default `ct.sh` puts only a key generation on the lattice engine, and a resharing and batches on the plain engine. The two commands with `CT_EXAMPLE` above, run on either processor, cover two cases and find no branch or index on secrets in either: a resharing and a batch of four at two signers on the lattice engine, online rounds included, and a key generation of three parties on `engine::Carried`. Nothing is claimed for other compilers or targets.
- Key sets 5 and 6 of [moulin-block.md](../../../specs/moulin-block.md) are accepted by key generation and resharing too, while batches of each kind refuse them.
- The feature `carries` adds sessions on `engine::Carried`. Their tasks start with `CARRIED` instead of `NAME`. For each session the caller chooses the engine through the type, to match what its application serves, and a party refuses tasks of the other kind. Any key works for both kinds. This optional feature is not part of the translation, which is why no theorem covers a build that enables it, sessions on `Lattice` included. Any crate in a build enables it for all.
- The Lean statement does not cover two variants: the lopsided key (key sets 1 and 2) and the narrow dithers (key set 3).
- Memory: while it prepares a batch of 32 attempts, a party needs 0.53 GB for 2 signers, 0.57 GB for 17 and 0.74 GB for 67. These figures count the heap with the message read and the reply, and exclude stacks. The session's heap peaks at 426 to 432 MB (253 to 259 MB between rounds). Tables of roots occupy 4 MB, and the reference string occupies 96 MB plus 3.1 MB for each further signer. Extrapolated from the growth between 17 and 67 signers (3.15 MB per signer for the string, 0.10 MB for the session), the figure for 128 signers is an estimated 0.94 GB ([program](../../experiments/party-heap/examples/unaided.rs), [runs](../../experiments/party-heap/runs/unaided.txt)).

## See also

- [Page](../../../ideas/test-hidden/moulin-unaided.md)
- [Measured rows](../../../benchmarks/designs/moulin-unaided.md)
- [Lean model](../../../lean/MoulinUnaided)
- [Translation](../../../lean/ties/Rust/MoulinUnaided)
- [Refinement proofs](../../../lean/ties/Refine/MoulinUnaided)
