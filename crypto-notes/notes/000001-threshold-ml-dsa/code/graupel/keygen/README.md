# graupel-keygen

Dealerless key generation for Graupel is implemented in this crate. Over 33 rounds, N parties that communicate through an untrusted coordinator generate the table, the public key and Shamir shares of the opening key. For multiparty computation the crate uses [moulin-mpc](../../moulin/mpc/README.md), which is also the engine of unaided Moulin (the crate moulin-unaided).

Terms used here are defined in the [specification](../../../specs/graupel-keygen.md), and the security argument is in [its proof](../../../proofs/graupel-keygen.md). For the design, see [the page](../../../ideas/test-hidden/graupel-keys.md). Signing is implemented in [the core](../core/README.md).

## Running

Run the commands from code/. With 12 cores, the demo needs roughly two minutes and 6 GB, and the tests need roughly thirteen minutes and 11 GB.

```sh
cargo run --release -p graupel-keygen --example demo  # a key of 2 of 3, then a signature
cargo test -p graupel-keygen                          # parts, honest runs, and cheats on the plain engine
cargo test -p graupel-keygen -- --ignored             # more cheats, and altered messages from round 23 on
cargo test -p graupel-keygen --no-default-features --test run  # both whole runs with no threads and no vector kernel, half an hour on two cores
python3 tools/test-mutants.py graupel/keygen --test freed --only ^freed  # rows are named by the file of tests that catches them
bash check.sh reference graupel-keygen                # the Python program in reference/, on the vectors of the parts
bash ct.sh graupel-keygen                             # secrets in one run of 2 of 2, for two processors
bash bench.sh graupel-keygen                          # one run a cell up to 17 of 25, which needs 19 GB
bash bench.sh graupel-keygen 67-of-100                # runs only when named; an hour on eight cores and 70 GB
```

On each processor, ct.sh runs for one to two hours, within a six-hour limit. Set CT_CPUS to choose one processor and CT_SECONDS to change the limit.

## Code map

Each group of rounds and checks appears below beside the code that implements it.

| Rounds and checks | Code |
|-|-|
| Admission | Party::start, Coordinator::start |
| 0 to 3 and 18 to 22: pair keys, engine, final check | Early::step |
| 4 to 17: the program, its layout and its products | Secrets::stage; layout, placement, slots |
| Table 3: an uploader's draws | masks, row_errors |
| 23, 24: mask, upload, dealing, trial block | Late::begin, upload, deal, assemble; trial_block |
| 25, 26: K1 to K3 | Late::project, test_lengths; projection |
| 27 to 29: K4, K5 | Late::sum_digits, list, commit; claims, with graupel_fhe::adjoint |
| 30 to 32: K6, the stored share, the mark, t0 | Late::commit, store; Stored::admit; NewStored::finish; low_part |
| Fields of rounds 23 to 32, and their sums | rounds, Coordinator::take, close |
| Calls that are not translated | ext |

## Assumptions and obligations of the caller

The proof covers static corruption by a classical adversary, in which the coordinator and fewer than T parties are corrupt and that set is fixed before the run. Its assumptions are those of signing (with ring-LWE under the opening key at error width 3.2 rather than 4.53), plus those of the engine and of ML-KEM-1024. Hash modules in this crate, the engine, the core and graupel-reshare are modelled as oracles and pseudorandom functions.

The caller's obligations are given below, and the [tables of the proof](../../../proofs/graupel-keygen.md#13-hosts-operators-and-readers) state them as steps. The caller and its operators also keep rules N0 to N3 and M of [the specification](../../../specs/graupel-keygen.md#9-the-key-file-and-old-shares), on storage, tables and key files. In this section, a host is the machine that runs a party and stores its shares, and a duty of the host covers all programs, places and sessions on it. Place and the other terms have the meanings given in the [specification](../../../specs/graupel-keygen.md).

**Engine and committee.**

- The engine E is engine::Lattice. The plain engine of the tests hides nothing.
- The committee is delivered over an authentic channel, on which no secret that the machine held earlier lets anyone speak ([the specification](../../../specs/graupel-keygen.md) gives two ways), each operator confirms it, and the caller passes it to Party::start. The channel avoids the coordinator, and the operator takes the public key of the place from its host on such a channel too. The caller uses a committee for one key and a small number of runs, because one bit is lost each time the number of runs doubles. Each telling of the committee to the party admits one start. Runs are not counted by the code.
- Each Identity is drawn for a single committee of this design, is never used for another design, and is erased along with the share. The host draws its ML-KEM seed and its secret from a sound source, independently of each other; no call hedges these draws, so a place whose draw is known or repeated counts as corrupt. Both are durable and authenticated at rest, with the binding of the place to key generation, before the public key leaves.

**Messages and sessions.**

- Every call to Party::start is given 64 fresh secret bytes, and the caller erases its own copy of them. A retransmitted message carries the same bytes.
- Because replies carry no round and a refused reply ends the run, the caller's framing names round and run as in [graupel-reshare](../reshare/README.md), and the caller drops messages that arrive out of order. That page's rule for the coordinator's caller holds for this crate: a party that ran on the start of an earlier run of the coordinator must be given the committee again for a later run.
- A session is never copied or restored. One restored copy of the sole honest uploader can reveal s1 if its list of names lacks the share of the first run ([measured](../../experiments/attacks-graupel/tests/keygen_copy.rs) on the lattice engine at 2 of 3). When that name is present in the list, Party::start refuses ([tests](tests/cheating.rs)). The rule is needed regardless, because a session snapshot, or a disk that predates the store, passes that test anyway.
- Before round 24 (the 24th call of Party::round), the caller makes a durable record that a run has got this far, in one step with the test that no other run is recorded at this place, and ends or refuses every other key generation on the committee. Retrying past that point needs a new committee.

**Storing the share.**

- Party::start receives the names (graupel::mark::name) of every record held at the host, whether damaged or intact, and refuses if any of them has this committee and number ([tests](tests/cheating.rs)). A place bound to a key, from the draw of its keys for a resharing, refuses key generation at both the start and the write; this test is the host's, and neither Party::start nor Stored::admit makes it.
- At the store, the caller first writes Stored::table under Stored::table_hash. Next, in a single atomic step across all sessions of the host, it lists the names again; calls Stored::admit, which repeats the test and returns an Admitted holding the share and tags; and writes the share, the committee and tags.sealed under the name of the share. These are kept, authenticated at rest, regardless of the outcome. In the same step the host itself also refuses the write when the Identity has been erased, or when a key file of this key has a higher order or fails (rule N3); admit tests none of these.
- The table becomes durable before the share does, and every write of a share begins by making the binding of its place durable. The caller writes the bytes that KeyShare::sealed and NewStored::sealed return, loads the share through KeyShare::unseal and never through decode, and loads the tags through NewStored::unseal under the name of the loaded share. The handle and number are contained in the tags, and finish compares them with the share.
- Once both writes are durable, the caller ends every other run on this committee. The party then sends tags.sent() and nothing else, and sends the same bytes again to whoever asks. These tags stay secret until then, because the other parties expect them. If admit refuses, it erases the share and tags itself; a caller that refuses on its own tests, or whose write fails, drops the Stored or the Admitted and keeps no copy in memory, and anything the write left in the store stays there. The sealed tags also contain the expected tags, which are secret. The last reply goes to tags.finish after the party has sent its tags.
- A share stands, damaged or intact, from the start of its write, and no timer or operator erases a standing share. Before a secret byte is written, the name of the record is durable with all space that record, tags and mark will take. The name goes only once this space is durably cleared, and a name that fails counts as a share that stands. The share sends tags, takes a mark, signs and deals only while it is durable and reads intact.
- Since a run produces no key before its store, a host matches no key file against an open run.

**The mark** (graupel::mark).

- The mark is kept apart from the share, authenticated at rest, and never rewrites the share. Because KeyShare::encode ends with a byte for the mark, the caller writes the share once, unmarked, stores the bytes of graupel::mark::to_store once the mark is set, and calls graupel::mark::restore after every load.
- A host with several places keeps every mark under the place it belongs to. A place that has been told of a run accepts no record from a dealer.
- These bytes name the group key, the committee and the party under the coin key, which set_mark does not check. If a mark were kept for the key only, a new share could sign a false key file, one that holds while an honest party has not stored ([measured](../../experiments/attacks-graupel/tests/reshare.rs) after a resharing).

**Erasure and atomic steps.**

- Before a run is abandoned, or before a host that has not stored is retired, the Identity is erased in a single step together with the test that no share stands.
- Admission and each of these tests make up one atomic step with the start or write they guard, and none of them overlaps an erasure on the same host. Abandoning ends every run and approval of the place.

Testing the stored bytes detects damage but does not stop a writer. The store must have no other writer, since a forged store can load, and blind writes combined with loads can read it, even under a MAC.

## Verification

The module Refine.GraupelKeygen.Main holds Lean proofs of the theorems below, about the translation of the build with no default feature.

| Theorem | What it states |
|-|-|
| refines | on words of 64 bits, if a shorter draw of a half or of a claim's weights is the start of a longer one on the same input, the calls of src/ext.rs and the hashes return vectors of the due lengths and ranges and the due rows and labels, the engine and the program of rounds 4 to 17 meet their laws, and a reference string with entries for the layout and the parties is ready for the engine, each call of a party and of the coordinator gives the bytes, the stored values or the abort of a reading of the specification on bytes, on any committee, names of records, task and incoming bytes and with no panic; a party starts, and gives its share and tags, only if no listed name has its committee and number |
| lattice | on words of 64 bits, the placement, the program and the lattice engine meet these laws, and the reference string is ready for the engine |
| program, means | in the reading, a place that masks an opening masks no other (the two tests masked by random bits are not covered), and the maps between 60 components and 119 points multiply; on true products and true openings that pass the tests, the rows carry small keys, products at the points, and the two bits, which compare values modulo P, under true MACs |
| honest | an uploader's points lie on one polynomial of degree below T, a party with the same pair key, sid and digest adds its point, its digit masks join to 0 on rows and on t, the shares of K6 sum to the keys times the errors of the returned forms and coins if the parties agree on the public values and their rows sum to rows under true MACs, and in rounds 23 to 32 both sides take the forms of each other's messages (the dealt points of round 24 by length alone) |
| tests, carried | on true openings and true lists of honest parties, and if pull_back weighs one fixed list of errors (a premise), K1 to K5 give the tests of Graupel.Keygen.Checks; so with the two hashes of the checks programmed as uniform coins, a reply to round 26 that reads the first coin alone and small secrets (both premises), a party takes the replies to rounds 25 to 29 on a false upload with chance at most 2^-136.26 + 2^-133.88, which counts no retries and leaves out K6 |
| hashes | the hashes of this crate, and those of the core and graupel-reshare that it calls outside src/ext.rs, are SHA3-512, cSHAKE256 and KMACXOF256 under their labels (ExpandA of FIPS 204 for the matrix, where its draws end); a dealt point is covered on each stream that holds enough values ([premise](../../../lean/BOUNDS.md#s52)) |
| met | the premises can be met with stand-ins for the outside calls, under which each party of 2 of 3 takes replies to rounds 23 to 31 that are made to pass, and stores; no run of rounds 1 to 22 is shown |

The refinement ties each call to the specification. The security argument for key generation overall is in [the proof](../../../proofs/graupel-keygen.md), none of whose games reaches the code. None of the theorems above speaks to secrecy, to whether two parties derive the same pair key, to whether the stored shares are a sharing of the opening key, to the probability that K6 passes a false opening, to whether an honest run passes its tests, to the distributions the keys are drawn from, to the products in the rings of the model, or to the rest of the conditions the engine's proof places on a layout.

Not one proof touches src/ext.rs (ML-KEM, the order of rows, the rows of the main ring and the lock rows, the terms of a claim, the loading of the table and the trial block), the fact that the errors the claims weigh belong to the table, the compiler, the translators, the models of the standard library, timing or wiping. The tests in [tests/laws.rs](tests/laws.rs) exercise the laws on these calls except ML-KEM and check that the errors are the table's; every change in tests/mutants-laws.tsv makes one fail ([record](runs/laws.txt)). The refinement views each call of ML-KEM as a law that returns. ML-KEM's sampling loop may iterate any number of times and is not translated, so this is a premise, demanded of all inputs ([premise](../../../lean/BOUNDS.md#s69)).

The translation treats threads as loops and includes no vector kernel. The build with no default feature also reproduces the vectors of end-to-end runs. Of these, check.sh runs the one for the plain engine, and the command above runs both. With the translation's flags, check.sh runs the vectors of the parts ([the set `lean:vectors`](tests/vectors.rs)); under the same flags both whole runs matched their vectors in 70 minutes on two cores ([runs](tests/run.rs)). Each change listed in [tests/mutants.tsv](tests/mutants.tsv) causes a test to fail. Each change marked kill in [mutants.tsv](mutants.tsv) breaks a proof, and the ones marked harmless leave the proofs passing.

## Limitations

- Any one party can end any run, as can the coordinator, and cheaters go unidentified. Honest runs can also end by chance: 0.8% of keys fail on the key bit alone ([computed](../../calc/graupel/keygen.py)). One bit is lost with each doubling of the number of runs.
- Without T honest parties the test of shares does not bind, and N - T + 1 cheaters can get false shares marked ([measured](../../calc/security/attacks-graupel-keygen.py) in a model of rounds 23 to 32). Apart from this, any stored key may sign badly: errors within the tested bounds can make blocks fail their noise test, at a rate with no known bound.
- The proof treats static corruption, where committees and corrupt parties are fixed from the start and all deployments share the engine's reference string. Committees named later are handled in [another proof](../../../proofs/adaptive-late-committees.md), which models the PRF as a random oracle and gives up bits on the ML-KEM term. [A further proof](../../../proofs/late-key-generation.md) covers them when the PRF is standard and corruption is static. It loses up to 2.3 bits on the escrow's module-LWE instance and holds under a cap, set before the key is shown, on the ciphertexts addressed to each ML-KEM key.
- A key is neither used nor moved before its first key file (rule N2), so one party that withholds its tags makes the run fail. With this rule gone, a party whose last reply is withheld may store its share after the others have reshared and erased, and its place counts as live until a key file reaches it after the store ([computed](../../calc/variants/graupel_hosts_inputs.py) on an ideal engine).
- Wiping is best effort. A round overwrites 512 kB of the caller's stack, which must have that room, and a job handed to rayon's pool overwrites 128 kB beneath itself ([code](src/parallel.rs)). A pool thread accordingly needs about 150 kB of stack. No job on the pool may wait for a message of the run, as a thread waiting inside a round may pick up another job from the pool.

  [code/README.md](../../README.md) deals with old stack bytes that padding carries along. The trial block frees stretches of up to 24 such bytes ([test](../fhe/tests/freed.rs)). [tests/freed.rs](tests/freed.rs) follows a run on the plain engine with one trial block and looks for its masks, errors, shares, points, pads and keys in each block that a thread frees from round 17 on, without finding any. It does not know MAC keys or MAC products, partial sums, or transforms in the main ring. Copies of what a party sends are freed unchanged.
- code/ct.sh traces one run on the plain engine, with no trial block. Uploaders build their rows through [graupel_fhe::dealer](../fhe/src/dealer.rs) on either the AVX2 kernel or the portable kernel.
- [The Python program](reference/check.py) checks the vectors of [the parts](vectors/README.md). For the vectors of whole runs, this crate is the only checker.
- The default features `parallel` and `simd` turn on threads and the vector kernels of graupel-fhe. The feature testing opens the parts to tests, which may modify or omit the trial block. Deployments must not enable it.
- Storage, erasure, the count of runs and retransmission of tags are specified, and the caller takes care of them. [graupel-reshare](../reshare/README.md) implements resharing, and the core owns the key file.

**See also.** [Measured rows](../../../benchmarks/designs/graupel.md).
