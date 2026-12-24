# glaze-lasting

This crate implements the lasting form of Glaze, in which the engine key is long-lived, as defined in [the specification](../../../specs/glaze-lasting.md). Without a dealer, all $`N`$ parties of a key in [the joined form](../joined) create a *store* together, and they do this only once. From then on, any listed set of $`T`$ parties or more can produce ML-DSA-87 or ML-DSA-65 signatures that an unmodified FIPS 204 verifier accepts. Each signature is made with a small *pool* of coins, which the set generates as the message comes in. The design tolerates up to $`T - 1`$ corrupt parties and an untrusted coordinator, and it involves no helpers.

The store contains shares of the lasting engine key and of that key's square. The lasting engine key is a module-LWE key, used for as long as the store exists. The store also keeps, for each partner, commitments on punctured seeds. A partner that opens one of these commitments falsely is entered in the party's *records*, and the party refuses it thereafter.

Only one form of the design is implemented, the one in which:

- coins are checked only at the moment they are called (the *late check*, `Form::LATE`)
- degree 256 is used
- the key test is included in each proof of a score (a *merged block*)

The proofs extend to options this crate does not implement: a check at the close of each session, degree 1,024, a proof on the key for each pool, and tags derived from seeds. The crate accepts keys of the plain or tossed kind at level 192 and refuses keys of the bound or late kind. [The page](../../../ideas/test-hidden/glaze-lasting-pool.md) describes the design, whose proofs cover [sessions](../../../proofs/glaze-lasting-pool.md) and [the set-up](../../../proofs/glaze-lasting-pool-setup.md).

## Assumptions and duties of the caller

The joined form's assumptions apply, for keys from that form's deal, from [key generation](../keygen) or from [small groups](../groups). The store adds to them:

- module-LWE with one secret over the life of a store
- the engine's premises at each set-up
- KMAC
- TurboSHAKE256 modelled as a random oracle

The *host* of a party is the machine that runs it, with its disk and all processes that use its store. Where code and host honour the [seven duties on disk, (D1) to (D7)](../../../proofs/glaze-lasting-marks.md#3-crashes), corruption is static, or else adaptive with the loss of [a guess](../../../proofs/glaze-lasting-adaptive.md) (21 bits at 17 of 25).

Much of the security is in the hands of the host. In particular, a store and its records must never be cloned or rolled back, not even by a backup or snapshot; no live process may be cloned, and no start may come twice. The caller is bound by the duties of [glaze-joined](../joined) and by those in section 11 of the specification:

- When listing the signer sets, put each of the $`N`$ parties in one of them, as a `Member` comes from a loaded key. All entries for a party must hold the same $`N`$ keys. Keep the duties of key generation and of keys on groups as well, and let the long-term seeds behind a generated key serve no deal. All set-ups, loads and pools of one party under one key use one place for store, records and counts, under one lock. On a new disk both counts come from a place that outlasts the disk.
- No set-up may start while a store exists, and set-ups must never run concurrently. The first step is to increment the set-up count on disk, under a lock that survives the loss of any file. A start ends each older run, and both tests, that no store exists and that the run has not been ended, are made again at the write. Start no set-up once that count has reached $`2^{10}`$, and keep the count through any drop of a store or key and any loss of its name. Make the records durable before the store is written, and write the store durably too. The last write and its two tests are one call, and a failed write or erasure ends the set-up or the drop.
- Leave the public key unused until all $`N`$ parties have reported a written store with the same name, and a trial pool has signed, through a relay that the group trusts, a fixed string that each party forms itself and that no application accepts as a message. Each report must arrive over an authenticated channel, in answer to a fresh string from the reader, and not be taken on the coordinator's say-so. Once a party has made its own report, to any reader, it must drop nothing because of a word or the silence of the coordinator.
- Use a store from one process and one `Loaded` only, under the one lock of the process that holds the store, which no loss of a file voids; set-up, loaded store and drop hold this lock one at a time. Write each list of records durably, changed or not, before `Loaded::written` is called. As the bytes of the list recur after a pass, store it in the same disk block as bytes that no other write shares. Neither the timing of any write of the list nor whether it fails may reveal a verdict. A crash or failure in the middle of such a write must leave either the old list or the new one. Once a write fails, stop. At load, read the list with the lock held and write back the list that `store::load` returns. Records and counts must never go backwards, not even inside one opening. A count that decreases within an opening repeats a start if the source of bytes is stuck or chosen. Attach a digest to the files of counts and of the number of openings, and forbid any opening on a damaged file.
- The store must be kept secret and unmodified. Its secrecy must also outlive a drop for as long as recordings matter, since $`T`$ stores of one set-up, dropped ones included, reveal the engine key (section 12 of the specification). No other program may write the store, the records, the counts or the number of openings.
- Drop a store only under a rule that is based on public values and records. Wait until every signer on it has finished, drop the records last, and complete the drop before the signing key is dropped, moved or refreshed. Before taking any of these actions, end all open set-ups in all processes, even if no store exists. Do not begin a set-up, also after a restart, before the action has completed or been abandoned.
- Approve the family of each pool. These pools and those of glaze-joined under the same key must share one count of starts, one count of attempts and one list of stops. After a restart, resume nothing.
- Every decision of the host other than its bytes, and the moment it acts, must depend only on public values, approvals and reported records ([premise P2](../../../proofs/glaze-lasting-calls.md)). The rule applies to a start, a load or its end, Keys, Install, a taking, a report, a resume, an approval, the last write of a set-up, a retirement, an end, a restart and a drop.
- Approve each `Request`, and increment the count prior to each start. With no count of attempts, each party starts at most $`2^{55}`$ pools and set-ups over all records of its description, and the key runs pools on the store alone.
- Give each start 64 fresh bytes, and give Commit, Score, Prove and Fix 32 fresh bytes.
- The calls must run on a 1 MB stack.

`support/host.rs` is a sample calling program, which:

- locks its folder and syncs its writes
- puts 32 bytes in front of the list in its records file, made up of the number of the opening, the number of the write and 16 fresh bytes
- holds the counts and the number of openings in files that each carry a digest, does not accept a count lower than one already seen in the same opening, and will not open on a damaged file until the operator deletes the folder and supplies the kept counts, at the cost of the store
- lets only one set-up be open at any time
- observes the drop order

The sample compares no store names, runs no trial pool, counts no attempts and writes the store in the clear, and it neither keeps stops nor shares its count. Whatever program calls the sample must hold both counts in storage that outlives the disk. Prior to any start that it counts, it must lift each count above the sample's, and at each opening it must pass both counts to `Disk::folder`, which brings lower counts up to them.

## Running

    cargo run --release -p glaze-lasting --example demo     # 7 of 10: key generation, set-up, two sets sign, a partner recorded
    cargo run --release -p glaze-lasting --example leaves   # the time of the leaves; arithmetic times the ring
    cargo run --release -p glaze-lasting --example share    # the share of the leaves in a first signature (20 min on 8 cores)
    cargo test -p glaze-lasting
    cargo bench -p glaze-lasting --bench rows -- quick
    cargo bench -p glaze-lasting --bench rows -- rows=142 kind=4 setup=1   # 17 of 25 on groups of four, tossed proof
    cargo bench -p glaze-lasting --bench rows -- rows=147                  # 13 of 19; rows=211 is 7 of 10 on ML-DSA-65
    python3 tools/test-mutants.py glaze/lasting --skip the_copies_differ

Benchmark rows for a first signature do not include the set-up, which is timed in other rows. The measured rows can be found in [benchmarks](../../../benchmarks/designs/glaze-lasting.md).

## Code layout

| Step | Code |
|-|-|
| Constants, residues modulo $`Q`$, the ring, draws, the matrix of the early test | `params`, `zq`, `ring`, `draws`, `matrix` |
| Keys of pairs, tags and pads | `member`, `pairs` |
| Trees, rows, columns on punctured seeds | `lanes`, `trees`, `code`, `columns` |
| Store, load and records | `Store::write`, `store::load`, `Loaded::written` |
| Set-up: rounds; engine; hand over, lift, deal; transfers; rows, claims, tie | `setup::Party`, `Coordinator`; `program`; `share`; `links`, `transfers`; `rows` |
| Upload, Project, the early test, Multiply; Check | `Session::upload` to `multiplied`; `check`, `test`, `accept` |
| Slots, the program of a coin, the claims of a call | `layout`, `program`, `claims` |
| The merged block | `relation`, `relation::tossed` |
| A pool | `pool::Request`, `Signer::start`, `round`, `resume`, `coordinator::Pool` |
| Commit to Answer | `Signer::commit`, `reveal`, `score`, `prove`, `weigh`, `answer`; tossed: `fix`, `call`, `open`; `coordinator::Block` |

## Formal verification

The refinement proofs are written in Lean, in the modules Refine.GlazeLasting.Main and Loading. They relate the code to a byte-level text of the specification. That text has no security game: these theorems establish that the code computes the specification, and not that the design is secure. The proofs concern the translation of the default build, whose only form is the late one, and assume words of 64 bits. A call never panics on the inputs that its theorem names. A call may run forever in the same places, and only those, where a rejection-sampling draw may.

| Theorem | What it states |
|-|-|
| field, streamed, ringed, projected | residues, packing, sponges, pairs, tags, pads, draws, transforms, rows and the matrix compute the text; pads cancel on equal pair keys, a matrix that passes K2 has its bound, and the table of sizes is that of its Gaussian |
| planted, stored, owes | trees, columns, load (on all bytes), write and records compute the text; a load owes the write of its list; honest trees pass, a written store of the member loads, and neither recording nor `written` clears a record; a load takes each list with a true tag, an older one too |
| coined, modelled | layout, program and lanes compute the text; in the text, on true squares of sources that are not zero and of masks, with true openings, the last opening of a coin is $`E - u`$; keys on honest trees, column tests, records and lanes meet single definitions of the model Glaze.Lasting, and no bound of that model reaches the code |
| argued, complete, twins | both verifiers give the text's verdict on all strings (tossed: under $`2^{32}`$ bytes, on a root, coefficients and positions of the due shape), and both provers its bytes; in the text a verifier accepts what a prover gives; 426 of the 1,844 laws are those of glaze-joined; nothing is claimed of soundness or of what a proof hides |
| checked, pooled | on the party's own store, each step of a session on replies with its fields, each call of Check, and each due round of a pool on all replies compute the text, and the rounds do if five calls of the tossed form are those of the further translation of glaze-joined |
| keyed, signed, ruled, histories | group, load and checked of glaze-joined give built groups and tested keys in both kinds, on tables from install, at level 192; on these and the same five calls, each of the 14 calls of a signer computes the text at each state, on the party's own store, for requests in the ranges of `Request::new` (with the attempts of the row if they bear the group's steering name) and strings under $`2^{32}`$ bytes; between starts each step of a block and its response pass at most once and in order, a group serves one call, and a response has its gates, Check and the proofs before it |
| coordinated, joined | each call of the coordinator computes the text; in the texts its requests from Prove to Answer, on replies of the right lengths, have the form that signers read, and masks cancel on equal pair keys; if the group holds the matrix of its key, Verify of FIPS 204 with the empty context rejects no signature that is combined on a pick of steering for its message |
| arranged, stepped, formed, staged, onLattice, fitted | request, coordinator, links, transfers, steps and rounds of a party in a set-up compute the text on all replies, for an engine that meets the laws of moulin-unaided, as the lattice engine does, and rounds on an expanded reference string; in the text, on equal pair keys and if all parties follow steps 1 to 3, covers and pads cancel and the deal gives shares of degree below $`T`$ (no claim that its sum does not wrap), lengths meet, a pair of transfers on values with $`z = K + aD`$ passes, and a store that ends a run has a form that loads |

Not covered by the proofs:

- the compiler and the translators, with their models;
- the hashes of the channel of the engine, of tosses and of chains (moulin-core calls that have no law);
- the supplied maps of moulin-mpc;
- debug assertions and the allocator;
- timing, and how the stack and dropped values are wiped;
- the sample calling program and the `lab` feature.

The translation reads an edited copy (`translate/shared.py`) in which the five files of glaze-joined become modules of glaze-joined itself. It takes `error::Wiped` to be `Box` and `error::WipedVec` to be `Vec`, so their calls, like the items listed above, are not covered by the proofs. Other wiping holders are read as the values inside them, and the calls that allocate room for lists do not appear in the translation. The name of a load is treated as a number that an external call supplies, and so no theorem states that names differ.

Nothing in the proofs concerns secrecy, records that the host rolls back, or whether names and fresh bytes are new. The theorems do not establish termination of a rejection-sampling draw or of an honest pool or set-up, nor that honest members pass K3, K4 or K9. FIPS 204 defines the challenge draw as a rejection loop that places no bound on how many bytes it reads. The code limits it to 256 bytes of its stream and, past that limit, proceeds with a lighter challenge, as the text does. If the draw goes past 256 bytes or an entry of ExpandA goes past 336 candidates, the claim on Verify does not apply ([bounds](../../../lean/BOUNDS.md#s4)). The theorems signed and histories apply to tasks, requests, replies and approved messages of fewer than $`2^{32}`$ bytes. For a call on a longer string, and for signer and load after it, they give no guarantee ([bounds](../../../lean/BOUNDS.md#s93)). The text reproduces the internals of the commitment and the sampler tables from the code. On chosen keys, the witnesses reach only the start of a pool or a set-up, and none of them finishes one.

Written from the specification, [a second program](reference) replays all vectors on honest messages. Its inputs are 22 lines of session.txt and coins.txt (`bash check.sh reference lasting-setup` and seven more), and its page says what it takes from the code. The files `mutants*.tsv` record two kinds of change to this source: those that each break a proof, and those that break no proof and keep all results.

## Tests

| Claim | Test |
|-|-|
| Arithmetic meets big integers, trees and columns meet plain forms, coins meet their formula, and tables and orders of openings meet those of glaze-joined | `arithmetic`, `columns`, `coins` |
| Tested rows of the tables of inputs are refused, most beside a twin that passes, and formed values are formed again from the specification or pinned | `session`, `coins`, `setup-engine`, `setup-transfers`, `relation`, `signing`, `vectors` |
| A set-up gives shares of degree below $`T`$ and true keys; on the lattice engine a run passes, and false replies fail its tests on key, projections, responses, claims, links and openings; the other refusals in `setup-engine` are tested on the plain engine, and run on the lattice engine in a build with `SETUP_LATTICE=1` (about 40 minutes of processor time), where [all 24 pass](runs/setup-lattice.txt); `hostile`, `host`, `boxes`, `setup_freed` and the tests named `wipe` refuse on the plain engine alone, except for a few refusals in `setup_freed` | `setup-engine`, `dual` |
| A false opening under a valid tag puts its prover in the records; no step runs while a write is owed or on another load; records and counts outlast a restart; a drop takes the name of a store before it overwrites the file; the sample calling program syncs each file before it takes its name and the folder after, and sends nothing after a failed sync | `signing`, `host`, `synced`, `cut` |
| Stock verifiers accept the signatures: at small sizes on a form of small rank for tests, and on `Form::LATE` at 7 of 10, 13 of 19 and 17 of 25, also on stores from a set-up | `signing`; demo and benchmark |
| Altered messages of a plain pool, a tossed pool and a set-up cause no panic, no false signature and no untied share, in [all 46,212 cases of the plain pool and the set-up](runs/hostile.txt) (`HOSTILE_SECONDS=0`, about 6 processor-hours) and in the cases that a sample tries on the tossed pool; a plain run takes a sample of 20 seconds each | `hostile` |
| The boxes, and the lists with empty places, that hold the state of a set-up (but for those inside the engine and its program) and of a signer are overwritten when freed; no freed block up to 1 MB holds over 8 bytes in a row of a stack painted up to the first wipe of a call, nor does the box of a new signer, or of a new sample calling program on files in memory | `boxes` |
| Each call of member, store, signer and set-up leaves in its dead frames under 1 kB, and no 24 bytes in a row of a key, digest or stream and no residue modulo $`Q`$, and takes under 1 MB of stack, on both engines and in both kinds, on x86-64 and AArch64 | `stack` |
| The copies differ from their sources in glaze-joined only at the pinned places; the list below runs without this test | `shared` |
| Each change in the list fails a test | `tests/mutants.tsv` |

## Limitations

### One secret protects all coins

All coins are hidden by a single secret, the engine key. $`T`$ stores from one set-up, counting dropped ones, reveal it. The following also reveal it, each alongside $`T - 1`$ cheaters:

- for $`N \gt T`$, a recording of the set-up with the pair keys of one more party, which outlast a drop of its store ([proof](../../../proofs/glaze-lasting-pool-setup.md#6-rules-and-limits));
- a clone of a live process;
- a repeat of one party's bytes and count. [One repeat in a set-up](../../experiments/attacks-glaze/tests/lasting_rows.rs) shows the party's share of the engine key to one corrupt partner. [One repeat](../../experiments/attacks-glaze/tests/lasting_pool.rs) at the only honest signer of a pool with 32 samples on coins exposes the key, and 24 starts on pools of four do the same. [A few repeats](../../../proofs/glaze-lasting-repeats.md#4-attacks) suffice alongside honest signers ([computed on a model](../../calc/variants/glaze_lasting_repeats.py));
- [16 faults in a loaded share](../../experiments/attacks-glaze/variants/lasting-fault.toml). One fault leaked no element of the key, 13 leaked 13 of its 32, and 16 leaked all of it ([output](../../experiments/attacks-glaze/variants/lasting-fault.out)).

Once the engine key is known, recordings and the shares of $`T - 1`$ cheaters give the signing key: [after 73,000 releases at 5 of 5](../../calc/security/attacks-glaze-lasting-known-coins.py), and $`2^{24.6}`$ at 17 of 25 (scaled). Without a share, $`2^{20.8}`$ releases are needed at 5 of 5 (scaled).

Weak bytes in starts and calls are [tolerated](../../../proofs/glaze-lasting-repeats.md#2-chosen-bytes) under a secret own key and a count that never repeats, provided the bytes before the records stay new. A party whose start is repeated or whose process is cloned is treated as corrupt, so alongside $`T - 1`$ cheaters no bound bears even one such event. Long-term seeds, a dealer's draws and the other draws with no hedge need a sound source.

### Faults at the response

At the response, the nonce, the share, the scale, the pair keys and the label are each read one time, and no fault test guards them. In concert with $`T - 1`$ cheaters, one fault at that point can disclose the share and enable a forgery ([output](../../experiments/attacks-glaze/variants/answer-faults.out), run on glaze and glaze-lasting-levers). The crate does not perform the test that [the page on faults](../../../proofs/glaze-faults.md) describes.

### Tests run an insecure form

Most tests use an insecure form, with small rank and short digits. The `lab` feature gates this form, along with a dealer of stores, cheating parties and the inner modules. The `insecure-engine` feature unlocks an engine that reveals the key to the coordinator. The crate's tests, examples and benchmarks all enable both features, and nothing in the build stops a caller from doing so. Tests and the quick benchmark put keys under the matrix of a fixed file with no test of the file, and tests and benchmarks deal keys on rows with no groups from one byte, which no real key may do. [A separate crate](../../experiments/lasting-without-lab) runs set-ups, signatures and a few refusals at 5 of 5 with neither feature.

### Records

The library has no means of detecting a rollback of records, or a false report that a list was written. [Duties (D1) to (D7)](../../../proofs/glaze-lasting-marks.md#3-crashes) specify what the library and the sample calling program keep of each. A restart following a false report loads the older list, and [8,558 such restores brought the nine digits of a pair to light](../../experiments/attacks-glaze/tests/lasting_marks.rs).

An honest prover whose tags are faulty is put in the records, and the entry is never removed. A fault in a verifier's keys, digits, paths or weights has the same result. A fault in a verifier puts the prover in that verifier's records alone, faulty tags do so at each verifier that they serve, and a fault in the prover's share or own weight does so at all verifiers. The entries remain after a restart ([faults](../../experiments/attacks-glaze/variants/lasting-faults.toml), [two builds](../../experiments/attacks-glaze/variants/lasting-two-builds.toml)). When two builds differ in a formed value, each can record the other ([three of three cases](../../experiments/attacks-glaze/variants/lasting-two-builds.toml)).

A load tests tags under the own key only, and not under the pair keys of the set-up.

### Stopping a key

Each set-up can be stopped by one cheater, or by the coordinator, until the cap of 1,024 puts an end to this form for the key. Either of them can also keep a veto by way of the square of the key, a value that the set-up leaves untested and a trial pool can overlook. The runs on the lattice engine with the form for use exhibit stops up to 1,024, both vetoes and three ways around a trial pool ([stops](../../experiments/attacks-glaze/variants/lasting-stops.toml), [veto](../../experiments/attacks-glaze/variants/lasting-veto.toml), [veto with a dealer](../../experiments/attacks-glaze/variants/lasting-veto-dealer.toml)). Absent another family of pools, a key in use can be ended by the cap, a veto, a record or a lost store.

A set-up may leave stores at some parties and not at others ([one cheater leaves stores at 2 of 10 and the coordinator at 1 of 5, after which the next start is refused](../../experiments/attacks-glaze/variants/lasting-stops.toml)). The next set-up then waits for the callers of those parties to drop their stores, and no call informs them that the other parties hold none. A coordinator is able to spend blocks and groups ([one false call spends both](../../experiments/attacks-glaze/variants/lasting-stops.toml)). No party is ever identified as a cheater except a prover whose column test fails, and only that prover's verifier is told.

### Size

The capacity of a pool is 16,384 slots, and at 17 of 25 this leaves ML-DSA-65 with none. The crate offers no refresh, refill or move of a store. For 25 parties, a loaded store occupies about 32 MB of memory.<sup>[measured](runs/loaded.txt)</sup>

### Timing

For a load, a pool of two signers, a call and a failed column test, `bash ct.sh glaze-lasting` finds no branch, index or division on a secret. The result is the same in both kinds, on x86-64 and on x86-64-v3, at the small form and, when `CT_FORM=full` is set, at the full one.

`CT_EXAMPLE=ct-session` applies the same check to one session and one Check, and `CT_EXAMPLE=ct-setup`, in both forms, to a set-up at 3 of 4. Adding `CT_SETUP=wide` runs it at 6 of 7 on the plain engine. In the full form these runs last from one to three and a half hours.

The first run handles the list of records as secret up to the report of its write. Nothing tests the timing of a disk write.

### Wiping

Wiping is a best effort, and so is the erasure of files. A failed allocation ends the process with no wipe. These tests check wiping:

- The tests named `wipe` look through freed blocks for listed secrets.
- `setup_freed` and `pool_freed` check that each block freed by one party is zero or public, in complete, ended and refused runs. Short blocks and lists of small numbers are exempt.
- `erased` scans live blocks for values that outlive their last use.
- `stack` inspects the dead frames of each call.

No such test covers refusals inside the lattice engine, except for a few in `setup_freed`, or refusals on a rare draw (K2, the trials, the positions). Data that a party sends, or has prepared for sending, is not wiped before it is freed, and neither are hashed challenges or the weights of proofs.

### The sample calling program

The sample calling program assumes Unix with /dev/urandom, and a folder whose parent directories are writable by no other user. It handles one signer at a time and no other family of pools. Links and safekeeping of the signing key are the caller's responsibility.

### Copies of glaze-joined

This crate reads five files of glaze-joined by path. An edit to those files is an edit to this crate. These parts are copied from glaze-joined with changes:

- the steps from Commit to Prove;
- the tossed steps;
- the tests of proofs and of the response;
- the strings of List;
- two thirds of the relation;
- parts of `pool`, `setup`, `coordinator`, `program` and `lanes`.

The test `shared` pins down where the copies diverge from their sources. It does not evaluate those divergences.
