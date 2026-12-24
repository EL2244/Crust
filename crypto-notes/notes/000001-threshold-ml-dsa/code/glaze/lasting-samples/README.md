# glaze-lasting-samples

This crate holds the commitments of [Glaze with commitments by one sample](../../../ideas/test-hidden/glaze-lasting-samples.md), namely samples and their MACs, the member, the set-up, the store and the proof of a score, as written in sections 2 to 5 and 7 of [the specification](../../../specs/glaze-lasting-samples.md). [The proof](../../../proofs/glaze-lasting-samples.md) establishes their security. The design puts Glaze on a long-lived engine key, the same arrangement as [glaze-lasting](../lasting). The $`N`$ parties generate one *store* between them, with no dealer. Sessions, pools, the signer, the coordinator and a sample host live in [glaze-lasting-levers](../lasting-levers), which compiles the files of this crate.

## Commitments and marks

A party commits to its values with one module-LWE sample, and that sample does not vary from one verifier to another. Each pair of parties rounds that sample to MACs under the verifier's *digits*, which are 20 small secret numbers that the verifier keeps. If a prover's MAC fails in a session or a call, the verifier *marks* that prover and refuses it from then on. When the failure occurs in a set-up, it ends the run and no mark is left. The tests of a session and the proof of a score both work on these MACs.

## Assumptions

Security is argued from the assumptions of glaze-lasting, under the plain proof, whose challenges are hashed and not tossed, and from module-LWE at rank 39 and modulus $`PQ`$, with one secret for each party and set-up, on vectors expanded by TurboSHAKE256.

## Duties of the caller

The caller is bound by the duties of [glaze-lasting](../lasting) and by those of section 9 of the specification. [glaze-lasting-levers](../lasting-levers#assumptions) lists them, with a sample host that fulfils those on disk, counts and order. A caller links only that crate and uses it to make and load the store.

## Aborts

The aborts are those of glaze-lasting. Here `Abort::Column` reports a failed test on digits of any kind, or a long key too large for its bits.

## Running

    cargo test -p glaze-lasting-samples
    cargo run --release -p glaze-lasting-samples --example loaded        # the memory of a loaded store at 25 parties
    python3 tools/test-mutants.py glaze/lasting-samples --skip the_copies_differ

The benchmark of glaze-lasting-levers measures the set-up, in [the rows with setup = 1](../../../benchmarks/designs/glaze-lasting-levers.md).

## Layout

| Step | Code |
|-|-|
| Constants, residues modulo $`Q_2`$, labels and inner products, the field of degree 5 | `params`, `wide`, `inner`, `field` |
| Commit, counters, tags, keys, column test, joined digits; frames | `samples::commit`, `tags`, `keys`, `Table::sums`, `join_q`, `join_k`; `beside` |
| The member, with the test on the form of a key; store, load and marks | `Member::of`; `Store::write`, `store::load`, `Loaded::written` |
| Set-up: rounds; trees, differences and samples; claims and tie | `setup::Party`, `Coordinator`; `keys`, `leaves`, `hash`; `tie` |
| The proof of a score | `relation::leaves`, `prove`, `read`, `test` |
| Residues modulo $`Q`$, ring, draws, trees, transfers, lift and deal | files of glaze-lasting, glaze-joined and moulin-core |

## Verification

The refinement proofs are written in Lean, in the modules Refine.GlazeSamples.Main and Loading. They connect the code with a byte-level text of the specification, a text that is silent on games and probabilities. Their subject is the translation of the default build, with 64-bit words. A call does not panic on the inputs its theorem names, and it fails to halt precisely where a draw by rejection does.

| Theorem | What it states |
|-|-|
| computed, expanded, multiplied | residues modulo $`Q_2`$, $`P`$ and $`Q`$, constants, streams, the scan, vectors, inner products with them and frames beside the channel compute the text |
| committed, tagged, joined | Commit, the bytes of samples and counters, counters, tags, keys, sums of a column test and joins compute the text; in the text, on what Commit gives, a key is tag plus digit times value, where [lk] is digit times [os] less [lt], the digit is at most 1,024 in size, and digit times noise less dither lies within $`\mathsf{wd}`$ |
| stored, owes | load (on all bytes, and it owes the write of its list), write and the calls on marks compute the text; in the text no call clears a mark, a failed test sets one, and the test that opens a step refuses another load, an owed write and a marked member; a load takes each list of marks with a true tag, an older one too |
| argued, solves, few, witnessed, accepted | leaves, prove, read (on all bytes under $`2^{32}`$) and the digit test compute the text, on rotations whose rows have sums of sizes at most $`2^{19}`$; in the text, a witness that passes meets all constraints, what prove gives is read and passes on true keys, and on true keys and values with a weighted sum that is not zero, each choice of $`U_0`$ to $`U_3`$ is solved at four joined digits in $`\mathbb{K}`$ at most; nothing is claimed of soundness or of what a proof hides |
| membered | `Member::of` gives the member or the refusal of the text on a built group in the plain form, and refuses each other form where the call `serves` returns |
| shaped, shared, staged, grown, tied, transferred, keyed, arranged, formed, onLattice, fitted, framed | steps, transfers, request, coordinator and rounds of a party in a set-up compute the text on all replies, for an engine that meets the laws of moulin-unaided (as the lattice engine does), and rounds on an expanded reference string; in the text, a pair of transfers on values with $`z = K + aD`$ agrees, lengths meet, on transfers that agree and a message that the prover sends, a key on a place is tag plus digit times value where digit times noise less dither lies within $`\mathsf{wd}`$, and a store that ends a run has a form that loads |

The proofs leave out the compiler, the translators and their models (including [this crate's model of `Vec::reserve_exact`](../../../lean/ties/Rust/GlazeSamples/Models.lean)), the hashes of the engine's channel, of tosses and of chains (moulin-core calls that have no law), the maps supplied by moulin-mpc, the allocator, debug assertions, timing, wiping of the stack and of dropped values and the `lab` feature. The translation takes as input an edited copy (`translate/shared.py`), in which each file included by path is a module of the crate it belongs to, save `setup/program`, `setup/share` and the scan's type. In the copy, `Member::of` becomes a free function, and the remainder of `member` is read as glaze-lasting's, under a test of its text. The script is driven by pattern matching on the text. It maps `error::Wiped` to `Box` and `error::WipedVec` to `Vec`, which puts calls to them outside the proofs too, and it reads any other wiping holder as the value it holds. The remaining files fall under the theorems of [glaze-lasting](../lasting) and [glaze-joined](../joined), on the inputs those theorems name.

The name of a load comes from a number supplied by an outside call. Hence all loads share one name in the theorems, while the code names each load separately. No claim is made about secrecy, about marks rolled back by the host, or about the novelty of names and fresh bytes. The theorems do not prove that a rejection-sampled draw terminates, that honest parties pass the tests of a set-up, or that an honest set-up terminates. The tables in the text for samplers, for shells and for the signed test are copies of those in the code. The witnesses stop at the start of a set-up (round 1 in the text) and run on chosen keys. The theorems on sessions, pools, coordinator and signer are those of [glaze-lasting-levers](../lasting-levers).

The changes marked kill in `mutants.tsv` and `mutants-load.tsv` each break a proof, and the harmless ones break none.

## Tests

[A second program](reference) is written from the specification. The exceptions are the order of the draws a prover makes for itself, the insecure engine and what the tests add (keys, dealt stores, small forms and seeds). It replays all vectors on honest messages and uses the inputs in [vectors/relation.txt](vectors/relation.txt) unchanged (`bash check.sh reference samples-arithmetic samples-samples samples-setup samples-relation`). The tests of glaze-lasting-levers run these files in sessions and calls, under the sample host and on the stack.

| Claim | Test |
|-|-|
| Arithmetic meets big integers, and a key is the tag plus digit times value up to the margin | `arithmetic`, `samples` |
| Tested rows of the tables of inputs are refused beside a twin that passes, and formed values are formed again from the specification or pinned | `samples`, `setup`, `relation`, `vectors` |
| Each limb, bit and equation of the relation refuses alone, and fractions keep their true score | `relation` |
| A set-up gives shares of degree below $`T`$ and true long and joined keys; on the lattice engine a run passes, and false replies fail its tests on key, projections, responses, claims, links and openings; the other refusals in `setup` are tested on the plain engine, and on the lattice engine in a build with `SETUP_LATTICE=1`; `hostile-setup`, `boxes`, `setup_freed` and the tests named `wipe` test refusals on the plain engine alone, except for a few refusals in `setup_freed` | `setup`, `dual` |
| Altered messages of a set-up cause no panic and no untied share; a plain run takes a sample of 20 seconds, and `HOSTILE_SECONDS=0` takes all cases | `hostile-setup` |
| The boxes, and the lists with empty places, that hold the state of a set-up (except those inside the engine and its program) are overwritten when they are freed; no freed block up to 1 MB holds over 8 bytes in a row of a stack that is painted up to the first wipe of a call | `boxes` |
| A proof whose trials are all dropped overwrites its last matrix | `relation_wipe` |
| The code of the member differs from its source in the named places alone, and that of the other copies in the pinned places; the list below runs without these tests | `shared` |
| Each listed change fails a test; some are caught by pinned vectors alone; changes that only a session, a call or the stack shows are in the list of glaze-lasting-levers | `tests/mutants.tsv` |

## Limits

The limits listed for [glaze-lasting](../lasting) on the one secret, marks, set-ups, features and wiping hold for this crate, which adds the ones below.

- One store lays bare its holder's past ([demonstrated](../../experiments/attacks-glaze/tests/lasting_samples.rs)). Add recordings, and the store's own secret is enough to compute $`\kappa`$, the directions, radii and shares in all opened leaves, and the share of the engine key.
- No check in the steps tells a key for this crate from a plain key made for glaze-joined or glaze-lasting, and the check of the form looks at the name in the row and entry. As no other form is allowed to use the key, a veto, a mark ([both demonstrated](../../experiments/attacks-glaze/tests/lasting_samples.rs)), a lost party or the cap on set-ups can put an end to a key in use.
- [Losing one mark](../../../proofs/glaze-lasting-samples-state.md#2-lost-marks) raises the bound on a guess of a pair's digits from $`2^{-100}`$ to $`2^{-90.6}`$. With 20 lost marks, all 20 digits can be read ([played](../../calc/security/randomness-glaze-samples-restores.py) in about 20,000 sessions, or 113 lost marks in 220), and with $`T - 1`$ cheaters those digits are enough to compute both keys. An honest prover can be marked without being at fault. Per call, the chance is below $`2^{-41}`$ if $`N = T`$. If $`N \gt T`$, with a dealt key or after one run of key generation, missed keys add less than $`2^{-54}`$ per call on top of the other terms of [the theorem](../../../proofs/glaze-lasting-samples-state.md#5-false-marks-and-progress). The figures for a session are in glaze-lasting-levers.
- A proof convinces one verifier, and so no third party is able to check it.
- At 25 parties, an honest set-up ends early with probability close to 0.5%.<sup>[computed](../../calc/moulin/engine_layouts.py)</sup> The engine's checks cause nearly all of these early ends (the path through a difference that passes its bits has probability near $`2^{-19}`$), and each one uses a start.
- With 25 parties, a loaded store fills about 55 MB of memory.<sup>[measured](runs/loaded.txt)</sup>
- Most tests run on an insecure small form with low ranks and shallow trees. The feature `lab` includes this form along with a dealer of stores and hooks for cheating parties, while `insecure-engine` allows an engine that reveals the key. The tests and examples here run with both features on. Without either, [a separate crate](../../experiments/lasting-without-lab) runs a set-up, signatures and a few refusals at 5 of 5, on these files as glaze-lasting-levers compiles them.
- Timing: on x86-64 and x86-64-v3, `CT_EXAMPLE=ct-relation bash ct.sh glaze-lasting-samples` finds no branch, index or division that depends on a secret in a proof at rank 1, and `CT_EXAMPLE=ct-setup` none in a set-up, at the small form and, with `CT_FORM=full`, at the full one (four parties on the lattice engine, or seven on the plain one with `CT_SETUP=wide`). In ct-relation $`\kappa`$ is drawn, and the true score is formed from the witness, in floating point, before the witness is marked as secret. A set-up at the full form runs one to five hours.
- This crate includes files of glaze-lasting, glaze-joined and moulin-core by path, and any change to those files is a change to this crate. The constants, member, store and set-up of this crate start from copies of glaze-lasting's; the coins of the signed test start from copies of glaze-joined's. Changing the code of any of these sources alone makes the tests on copies here fail, subject to [the limits stated there](../lasting).

[Page](../../../ideas/test-hidden/glaze-lasting-samples.md) · [Proof](../../../proofs/glaze-lasting-samples.md) · [Specification](../../../specs/glaze-lasting-samples.md)
