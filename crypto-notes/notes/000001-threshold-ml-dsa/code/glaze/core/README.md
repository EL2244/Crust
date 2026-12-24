# glaze

This crate is an implementation of Glaze, whose specification is [specs/glaze.md](../../../specs/glaze.md). With Glaze, T of N parties sign under one ML-DSA-65 or ML-DSA-87 key that the stock (unmodified FIPS 204) verifier accepts. It tolerates up to T - 1 corrupt parties and does not trust the coordinator. Keys for this crate and its rows come from a trusted dealer. [glaze-keygen](../keygen) handles dealerless key generation at N > T, for lists with a centred row. See [the page](../../../ideas/test-hidden/glaze.md) and [the page on ML-DSA-87](../../../ideas/test-hidden/glaze-87.md) for the design, and [the proof](../../../proofs/glaze.md) for the security argument. Code for the argument that a signer makes lives in the crate [glaze-proof](../proof).

## Overview

Signers each hold an individual nonce and a padded score. They add their scores to a shared secret exponential. An attempt passes when the opened sum is inside a public window. Before its response leaves, each signer proves that its score was computed honestly.

As with Rime (specs/rime.md, section 5), all of t = A s1 + s2 is public. Steering works from t0, and t1 is in the stock public key. The coins in a pool are the shares of each attempt's exponential, with masks and MACs. The source of the coins is [glaze-engine](../engine), or a dealer in tests.

## Security model

Assumptions of the proof:

- static corruption of up to T - 1 signers, and of the coordinator;
- a classical adversary;
- the random oracle model;
- key generation by a trusted dealer.

## Running

- `cargo run --release -p glaze --example demo [T [87]]` runs a demo at T = 8, 12, 16 or 20, and with 87 added, at T = 5, 8 or 17.
- `--example format` measures what fraction of formats pass on each plain row.
- `--example window` counts the formats that pass in complete sessions with 18 signers.
- `--example commit` prints the memory that Commit costs a signer for each attempt, and `--example key_check` the rates and margins of the key check in integers. `runs/` holds the four reports.
- `cargo test -p glaze` runs the tests. Adding `--features lab` brings a cheating signer into them.
- `--features lab --example toy` outputs rates.
- `cargo bench -p glaze --bench rows [-- quick]` benchmarks the rows. Passing `13-of-19` or `17-of-25` (and `format=65` or `format=87`) makes it run the rows twice on rime-wider's big keys, once with T signing (18 at 17 of 25 on ML-DSA-65) and once with all N signing.
- glaze-engine's bench `signing` covers the same cells with coins from the engine.

## Tests

- Complete runs end with a check by the stock verifiers.
- `tests/refusals.rs` and `tests/blocks.rs` trip each of a signer's checks, and pair each case with an unaltered request that passes. `tests/blocks.rs` reaches a void attempt with a fixed message on which one attempt has no admissible challenge.
- `tests/keys.rs` goes through each test of the key check and through the redraw at q - 1. It tests K1 with a row's parameters altered, as K3 implies K1 when the parameters are the row's. It also checks that omega^2 above 1/8 and a scale above 2,520 are refused.
- `tests/start.rs` checks the initial values of the Newton iterations.
- The other signers check the proof of a signer with a false score and refuse that signer.
- `tests/messages.rs` recomputes the messages of one party from the specification's streams and hashes. It verifies the proof, uses glaze-proof for block commitments and leaves, and uses functions of this crate for samplers, steering and sums.
- `tests/ties.rs` checks the ties between nonce, latent, score and challenge that the proof builds on.
- `tests/hostile.rs` injects altered messages.
- `vectors/exact.txt` compares the samplers with mpmath. The comparison covers the moments of the radius and the time spent in each shell.
- `tests/lines` and `tests/centred.rs` reproduce the vectors from the specification of the centred row, as far as its section 9 gives them. `tests/listed.rs` runs some rows of that specification from start to finish and exercises each refusal the specification lists. In [reference](reference), two programs in C build these vectors a second time (`bash check.sh reference centred-c`), and `printed.py` checks them against the output of the reference program of the specification (`bash check.sh reference glaze-centred`).
- `tests/precision.rs` and `tests/precision.py` measure the path from the normal values to the score and the centres, with mpmath as the reference. [`check.sh`](../../check.sh) runs them with the crate, in its `precision` step, and compares what they report with the figures in section 2 of the specification.
- Three cases make up `tests/rules.rs`. One covers the redraw of a short vector in a rotation, one the rule that takes the first admissible challenge, and one the edge of the box in a trial of Rate.
- `tests/failed_draws.rs` tries out how failed draws get discarded in the Gaussian sampler, on a stand-in for it, and in Sample1.
- `tests/stack.rs` examines the stack after a deal, a load, the key check, `from_dealer` and `List::seed`.
- `tests/mutants.tsv` lists changes confined to one place. The test file whose name ends in the first word of a change's id catches that change (`python3 tools/test-mutants.py glaze/core --only '^rules-' --test rules`).

## Code layout

| Step of the specification | Code |
|-|-|
| Parameters, formats, rows | `params` (`Format`; `ROWS`, Table 1 on ML-DSA-65; `ROWS_87` and `ROWS_65_GROUPS`, with cells of 11 bits), `tables` (from `code/calc/variants/glaze_tables.py`) |
| A signer set of T' > T parties, with Lambda and the window for T' scores | `params::Row::signers`; each pool takes a set of that size |
| A recentred key: the coordinator takes c u_0 off the summed response | `session::Group::centre`, `session::combine` |
| The deal; the key check on a party's rest (the part of its share that it tests), kappa, the nonce's shape | `dealer`, `key`, `check` |
| Rotation from the toss | `rotation`, `quick` |
| Latent: direction, shells, radius | `latent`, `normal` |
| Nonce: y = X kappa^-1 g_0 + n, rounding | `nonce`, `ring` |
| Score and its dither | `score` |
| The exponential K ln 2 + e_J, with K from a chain of fair bits and e_J from a table of 128 points (the comb), or the value far outside the window if all bits are one; coins, links and their MAC check | `comb`, `session::Coins`, `link` |
| Steering and admissible challenges | `steer` |
| A centred row: rows, list and entries; file, Centre, Rate and Install; SteerC; the third variance; the name in coins, toss and view | `list`, `centred`, `steer::Table::centred`, `nonce`, `session`; the maker is [glaze-centred](../centred) |
| Pool, toss, Commit, Reveal, Score, Prove, Answer; sums, window and Combine | `session`, `tree` |
| The coordinator's requests and its choice of the attempt; the dealer of coins | `tests/common/mod.rs`, outside the library |

## Verification

The source is translated to Lean except for three parts:

- the features `lab` and `testing`, which exist for tests and offer writes to a group's parts and deals on other rows;
- three helpers that the library never calls;
- `wiped.rs`, the wiped box for a signer's pool and coins, which the translation models as `Box`.

The theorems are in lean/ties/Refine/Glaze, those for the dealer are in Refine/GlazeDealer, and those for keys with a list are in Refine/GlazeNamed. None of them gives a bound for an adversary that attacks the code as written.

| Rust | Theorem | What it says |
|-|-|-|
| `Signer`, sums, `combine` | session | With words of 64 bits, a group and a key in stated ranges, and samplers, steering and argument that compute functions of the right shape, each call of a signer, on any bytes under 2^32 and in any order, never panics and gives the reply, refusal and state of a Lean text of section 9, with the list, steering name and view of a centred row. The sums and Combine compute their functions. |
| the same calls, over histories | rules | Between two starts of a pool each step replies at most once and in turn, and one delivery of coins starts at most one pool. A response leaves only on an approved message, after the checks of the rule OneView in `lean/Glaze`, in that model's form, with masks of 80 bits modulo q where the model's are uniform. Under that rule's premises, and if each cheater's accepted proof has a witness, the total has the form of ProvedTotal. |
| the same calls, beside the game | plays, onStreams | At ML-DSA-65 with cells of 10 bits, on rows that are not centred, all replies of one signer are replies of the program of the game's party with the crate's samplers, if no pool id starts twice, the prover refuses a direction past four digits (Laws.prover shows this of the crate's prover), coins may take any value and the board is read from the prover and `verify`. On uniform bytes the value of each draw of an attempt has the law of the game's routine in fixed point, and the counts of tries are geometric. |
| the Lean text of the calls, on random tables | carried, secure, closed, inBytes | At the 12 rows of Table 1 and level 192, an adversary that sends bytes to signers running this text with the crate's samplers forges no more often than a reduction does in the game of `lean/Glaze/Game`, so its bound in print holds under the premise on `key::shape`. Proofs have the bytes of glaze-proof, and the verifier gives the verdict of its text. Dealer, matrix, coins, steering, prover and the verifier of signatures are the game's, masks are uniform, the test of pair keys in Pool1 is left out, and the adversary sees replies and reasons of refusals but no time or count of tries. |
| the same, on streams of bytes | onTapes, secureCrate, closedCrate, asCode | The bound holds under a power and a factor (below 1 + 2^-22 at 2^64 answered blocks), with the term 403 (q + 2^10)/2^256 for a count q of calls that holds 2^23 + 38 for each move, where the hash is a table of uniform streams, masks have 80 bits, and the signers steer, digest leaves and verify by the texts of this crate and of glaze-proof. A call for the check's coefficients counts once for each 96 bytes that it reads. Prover, SHAKE256 as an oracle, pads, dealer and coins stay the game's, and the solver makes draws for which no program is given. The matrix is apart from its seed, keys hold no list or file, and the key's secrecy rests on the game's prover. asCode shows that the code, on pair keys that are not zero and differ, replies as this text at cSHAKE256 with its own prover, which carries no bound. |
| the Lean text of the calls, for a dealt key with a list | Named.carried, secure, closed, besideCode | At the 36 numbered rows for ML-DSA-65 and level 192, the classical bound of the game on the centred row holds for this text on random tables, less the test of pair keys, with a factor for the key check that no claim bounds, if kappa^-1 and phi have the errors that the game asks (in closed, from starting values of 21 bits). Proofs have the bytes of glaze-proof, and the verifier gives the verdict of its text. Dealer, matrix, coins, the test of files, steering, prover and the verifier of signatures are the game's, so the bound is not one for the crate or a real hash. Corruption is static, masks are uniform, no state is restored, and the adversary sees no reason of a refusal, no time and no count of tries. The hedge, Load, stored keys, key generation and the translated calls are not carried. Rows, keys, samplers, steering, the key check and Install of the text are set beside the crate's part by part, with no bound. |
| the five calls that draw, `hedge`, `own_apart` | hedged, unhedged, closedHedged | Each hashes the caller's bytes and the request (at Prove, zeros and the 36 bytes that name pool, block and attempt) with the own key, and then makes the call that the other rows describe; Pool1 first tests the own key. In the game on streams, under secret uniform own keys drawn apart from the deal and a random table for this hash, a classical adversary that chooses these bytes gains at most n/2^256 for n calls of the table, if no party takes one request with the same bytes twice in a step that takes bytes, also after a refusal (the host refuses such a repeat, which the code does not), or takes a Prove on a pool, block and attempt that has already reached its prover (the host of the game refuses this too, no duty below asks it of a caller, and a coordinator can send it at will; [the proof](../../../proofs/glaze.md) shows, and no claim here does, that it draws nothing, since a block proves once and the maker of coins repeats no id). The engine's draw, copies of a state and own keys that show beside a sound source (they give the seed of Prove, and the proof's Corollary 4 (a) covers them) are outside. |
| an honest run | honest, hedged | If keys have the row's scale, an own key that passes its test and pair keys that are not zero and differ, and `verify` refuses no proof of the prover on true links, no step refuses unless the prover does or kappa c is too long, the masks cancel, and combine assembles on the sum of the responses. No signature is claimed. |
| `steer`, `Public::from_parts` | steering | Steering computes section 8 and SteerC on each file, its challenges are admissible in the model's sense where SampleInBall ends, and FIPS 204 rejects no signature that combine gives on a pick. |
| `rotation`, `quick` | rotations | They compute section 4 on each seed with no panic. The rounded matrix stretches no vector by more than 1.02 * 2^14, as the relation needs. |
| `normal`, `latent`, `nonce` | sampling | They compute the integer programs of section 6, with two or three variances, on each stream with no panic, for keys in stated ranges, which `tests/ranges.rs` pins at 16 rows. |
| the same, against real numbers | precision, tablesHold, sharpSeries | For normal vectors of length at least 6, the latent lies within 2^-64.96 of the real one at the values drawn (2^-63.3 at exact draws), and the score lies within 2^-65 of its value at exact draws. For a key that passes the model's check on a scale up to 2^12, the centres lie within 2^-46 + 2^26 e of theirs, where e bounds the relative error of kappa^-1 and Gamma times the error of phi at each root. That is at most 2^-44 for e up to 3 * 2^-72, which some short rests that pass the check exceed; the row on `key::shape` has the bounds with no premise on e. At a row with no number a checked key lies in the ranges if its values are near kappa^-1 and phi. The normal value, the radius and the rounder's tables are proved near their functions, so the samplers meet the game's table of precisions if the key's values have the relative errors that the game asks. |
| `score` | scoring | The padded score is the model's within 2^-80 nat, and the sent score is within half a unit and 2^-56 of its exact value. |
| rows, `params::derive`, `comb` | numbers | The 31 rows are those of the specification, their numbers lie in the ranges that these theorems ask, the ends of the shells are those of the radius, and the comb is the model's. |
| `from_dealer`, `passes`, `of_key` | taken, keyCheck | All compute their functions in stated ranges. At the 31 rows with no number `from_dealer` never panics and gives what `test` gives. K3 is the fourth clause of the model's check, and a kappa that passes K1 and K3 has room for the pad at each admissible challenge. |
| `key::shape`, `test` | starts, startsServe, shaped, inGame, centresNear, centresAll, Named.Laws.sharp, Named.checking | The starts have 21 bits in stated ranges, and shape never panics on a rest that passed and gives the values of the game's text. A rest that passes the code's check passes the game's at its 12 rows (no rate shown, no centred row), so the values meet the premise of sharpSeries. At the 36 numbered rows for ML-DSA-65 they are the values of the centred game's text, which have the errors that this game asks. With these values and normal vectors of length at least 6, the centres lie within 2^-38.7 of exact ones on all draws, and within 2^-44 on regular draws if the scale is at most lcm(1, ..., N - T + 1), at all 81 rows. |
| `list`, `check`, `key::design` | numbered, listedCheck, loadedParts | The 50 numbered rows are those of the centred specification. The key check in integers, the list, its seed and load compute their parts of section 3, and at all 81 rows a pass meets the model's whole check. load never panics, and its keys meet the premises of session. Nothing in `load` ties a share to the public key. |
| `centred` | installing, thirdDraw | The file, Centre, Rate, the names and Install compute their parts of sections 4 to 7 with no panic. The third draw is Rime's rule, within 2^-81.4 in all at order 2^14 on uniform bytes. Make, the request and (B0) are outside. |
| `dealer` | groups, calls, keys, signing, besideGame | For a public part as `of_key` makes it, or `from_parts` from a t1 with entries of 10 bits (which no call tests), the calls compute a Lean text of the deal at N = T, with or without a list, and of the tests on one set, with no panic, and `assemble` and `deal_for` refuse rows outside the 31. Groups and keys meet the premises of session and the clauses of honest on set, keys and pairs, and pass the tests of Pool1; entries load, and the sum of the shares less D u_0 has the image D t mod q, which shares made from t alone can have too. At N > T nothing ties a rest to its share, except that a zero rest has a zero share. At the four rows of Table 1 with T = N and level 192, a deal of `deal_for` holds what the game deals on its pieces. No rate is shown, no bound carries, and no witness shows that a deal from a seed ends or passes. The big deal for N > T, the loop over listed sets and erasure are outside. |
| all of these, with `verify` of glaze-proof | ownParts, listedParts, gates | On a group made on any of the 81 rows, a key in range and a prover that does not panic, the crate's own parts meet the premises of session and rules. Laws.prover shows that the prover of glaze-proof does not panic on inputs in range. No theorem binds the list or a kept pass, and the name binds a file unless a collision of cSHAKE256 is found. |

The theorems in this table are proved under certain limits on steps and bytes, listed in [lean/BOUNDS.md](../../../lean/BOUNDS.md#s4). For each commitment hash, SampleInBall takes at most 256 bytes from its stream. After those bytes the code, its Lean text and the games continue with a lighter challenge, and the bounds on forgery hold whether or not SampleInBall ends within those bytes ([details](../../../lean/BOUNDS.md#s3)). The claims about the weight of a challenge, about Verify and about steering beside the game's hold in the cases where SampleInBall ends within these bytes. The claim about Install beside the game's also asks that no pass be kept and that the draws of Rate come to an end, though it puts no bound on how many there are ([details](../../../lean/BOUNDS.md#s19)). The prover in the game tries at most 2^20 times, and after that it outputs a proof that reveals no position ([details](../../../lean/BOUNDS.md#s5)).

These theorems leave out the following:

- No theorem connects a call's seed to uniform bytes.
- None of the games on the translated calls covers a centred row.
- The values that the prover gives, the engine, the compiler, the translators, their models of the standard library, allocation, timing and wiping are not covered.
- Debug assertions are dropped.

The script lean/ties/test/glaze-run.sh replays recorded sessions on the translation all the way to signatures, a centred row among them.

mutants.tsv holds small changes to be fed to ../../tools/mutants.py. Every one of these changes makes a proof under one of the theorems of Refine.Glaze fail (witnesses left out), while the harmless edits in the file leave every proof intact. A break establishes no more than that some proof depends on the line. Further changes for Refine.GlazeDealer.Main are in mutants-dealer.tsv. Each of them breaks a proof, except the single harmless edit among them.

## Requirements on the caller

As in section 11 of the specification, the calling program of a party stands here for its whole host: the machine with one store, with all parties and processes that use this store. All duties of that section bind the caller, and the lists below set them beside the calls of this crate.

### Taking a key from the dealer

- Obtain the key from the dealer, never from the coordinator. When the key has no list, the group must also come from the dealer.
- A key is bound to its group by its public key and by nothing else. No signer step compares t0, u_0 or the argument's parameters between members. Consequently, reject a dealt key under a public key that the calling program already holds, for any of its parties, from another deal, a key generation or a recovery. Perform the check and the write as one atomic operation, under a single lock that covers every process on the machine.
- From the dealer, receive the share, the rest, kappa, the scale D, the set, the party's index, the pair keys (in which the party's position holds its own key) and the parameters of the row that tested the rest. All of these must arrive secret and unaltered, under one tag with a secret key. In the channel and in the store this tag also covers the group's name g, the version, the dealer's string below, t0, u_0 and the argument's parameters, and the holder tests it at every load (section 11 of the specification). Pool1 rejects any scale that is not the row's, any share of 2^40 or more, a zero rest together with a share, and, at N = T, a share not equal to the rest. For N > T, nothing checks a share against its rest or against the public key, and a tampered share exposes the key.
- If the key has no list, construct the group with `dealer::group_plain` and the key with `key::from_dealer`, passing the version (`list::VERSION`) of the dealer's build as it is stored with the key (0 if none is stored), never the constant of the holder's build. `key::from_dealer` rejects a different version and a zero rest, repeats the key check, and accepts only the kappa that this check produces. If that final test is skipped, a key [signs under a false kappa](../../experiments/attacks-glaze/variants/loads-kappa.out), and the line of the rest can be read from its releases. A small rest paired with the kappa from its own check does load. At N = T, however, [Pool1 rejects it](../../experiments/attacks-glaze/variants/loads-share.out). Without the test on kappa, a kappa from another party exposes the line of the rest at some of the roots ([39 of 128 roots from 2,000 releases](../../experiments/attacks-glaze/variants/loads-kappa.out)), and a small kappa or rest [reveals the share over many releases](../../calc/security/attacks-glaze-bent-nonces.py).
- Run no other key check on a key in use, and no late one: such a check reveals its verdict on a rest, and the proof does not cover it (section 11 of the specification, limit 3).
- Give `Public::from_parts` a t1 with entries of 10 bits. No call tests this range.
- The share, rest, kappa and pair keys must stay secret throughout the key's lifetime.

### The public description of a deal

- The dealer provides outsiders with a single string that it authenticates, containing the public key with the list of holders, the thresholds and the listed sets and rows. A dealt key names no holder, which is why this string is needed.
- A holder receives the same string and stores it under the tag. The holder relies on this string and nothing else to tell which holder an index denotes.
- Refuse a string that names a different public key, T, N, set or row from the entries, or that assigns the holder's index to another holder.

### Dealing

- The dealer draws pieces at the widths and variances of a row of `params`. `deal_for` and `assemble` refuse other rows (without this test, a deal at widths (0.5, 0.5) [signs at 8 of 8](../../experiments/attacks-glaze/variants/loads-widths.toml)). Neither `assemble` nor `entries` sees how wide the pieces are, which lets narrow pieces through `assemble`.
- Draw 32 fresh secret bytes per pair key, and per own key when N > T. The dealer's calls refuse zero keys, mismatched keys at the two ends of a pair, and any other key that occurs twice among the keys of one set's members (if this test is removed, such a repeat [reveals 3,840 of 3,840 values modulo 6](../../experiments/attacks-glaze/variants/loads-paired.toml)). Hence a repeat between parties that share no set is accepted. A signer refuses zero and repeated keys within the set. Keys derived from public bytes, the way the tests derive theirs, give correct signatures, yet [one release at 5 of 7 reveals 6,400 of 6,400 values modulo 6](../../experiments/attacks-glaze/tests/loads_keys.rs).
- Reserve the key at each holder's calling program before it is revealed to anybody. Give these programs a fixed deadline and wait no longer.
- Send entries without a ciphertext only if each holder gets one entry. Before each send, take the holder for whom the keys of this handing were drawn, whatever index the entry holds: drop the send if this holder is already marked, and otherwise mark it and send. Compute each ciphertext of an entry again, using the number and key that the caller recorded, before its coins are erased (section 11 of the specification).
- Erase the seed of the deal, with every copy of the pair keys, own keys, shares, rests and kappa, as listed in section 5 of the specification. Retain nothing beyond what that section retains for distribution.
- Erase before the first entry or the public key leaves, following the order in Table D of the proof, or as soon as the deal is dropped, regardless of what holders report (section 11 of the specification). None of the functions carries out this erasure.

### The reservation at a holder

A holder's calling program carries out its part of the reservation described in that section and in [Table D of the proof](../../../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator):

- Store digests under the dealer's name, and signed keys under name, digest and holder.
- Refuse a new digest whose second time has come, and cap the number of digests and entries per dealer.
- Accept a key only from the dealer of the oldest stored digest that hashes this key and the stored name.
- For a name and digest, have each of its holders sign one key from a sound source, using that holder's signing key.
- Hold one string under the name of a deal: refuse a string that differs from that of an entry held under this name, since a corrupted dealer could otherwise add a set to a live key (section 5 of the specification).
- Refuse an entry whose tag covers a different digest, since a second dealer can send a recorded ciphertext on its own link. With listed keys, this leads to [a signature on an approval for another deal](../../calc/variants/glaze_deal_inputs.py).

### Keys with a list of rows

For a key with a list of rows ([a centred row](../../../specs/glaze-centred.md), section 8), obtain the list, public key, t0, u_0 and the argument's parameters from the dealer. Store entries under a tag with a secret key.

- Keep with each entry the version that the dealer gave, and load the entry with `list::load` at this version, or at 0 if the entry names none. A key of another version is used on its own build or is dealt again. A key from a build without an own key is dealt again.
- If `load` refuses an entry that the dealer gave, stop signing. Then run `load` again, this time on the name and list under the entry's tag, as a wrong name or list is refused identically. Should this second run confirm the refusal, drop all pools.
- Write to disk only this confirmed stop, only after `Load::Faulty`, and under the party's index together with the name of the deal. Never write it under the public key only or after a failed tag.
- Load no entry under a written stop; `load` does not read stops.
- Approve every `centred::install` and install only under the dealer's t0. Drop each `Installed` with the key (`group_listed` compares tr and t0). Store a `Passed` with the key, for the build and kernel that ran the test only. It does not name them, so keep their name beside it.
- Build the group with `dealer::group_listed`, giving every set, row and file a separate `Signer`. A `Signer` refuses the last pool id only within itself. For this reason a maker of coins must never repeat an id under a key.
- Let nobody else write to the store, for a key with a list or with none. A forged store can load, and blind writes combined with loads can read it, even under a tag.

The dealer of such a key at N > T:

- fixes the list first and seeds the big deal with `List::seed`;
- draws pair keys and own keys from fresh bytes;
- withholds all entries until every listed set has passed at each row of its size, and upon a failure deals again from a fresh seed;
- adds no set later.

For N = T as for N > T, a poor or missing file is replaced by another file, never by a new deal.

### Loading and dropping deals

At every load, test that the calling program holds the public key under the name stored with the entry under its tag. Run this test while holding one lock across all processes of the machine, because a false deal can be accepted during a load, and such a race leads to [a forgery once the comparison at Reveal and the ending of what is left are also removed](../../calc/security/attacks-glaze-host-races.py). Each taking of a key, and each other write of a name under g, ends in every process all approvals, pools, coins, sessions and loaded keys that a lost name or entry has left under g. A drop removes, in every process, the key's pools, coins, approvals and installed tables and all that was loaded or formed from the key, ends each session of the engine under the key, and keeps these rules:

- It ends every load already begun.
- Its start runs under this lock and writes a record under g holding the dropped name and 32 fresh bytes. The bytes let a process clear this record and no later one. Until all that the drop covers is gone, in every process and on disk, no load and no taking under g passes, also after a restart. A record that cannot be read refuses each load and taking and is never read as absent.
- After a crash it resumes, on this name only.
- Every erasure on disk happens under this lock, and only while the record remains.

Section 11 of the specification sets out these rules. No function carries out this test or this drop.

### Signer state

Keep a signer's state in memory only and never copy or resume it. Copies reveal shares of E, the witness and the key ([pool](../../experiments/attacks-glaze/tests/copies_pool.rs), [uses](../../experiments/attacks-glaze/tests/copies_uses.rs), [proofs](../../experiments/attacks-glaze/tests/copies_proofs.rs)).

- With only one pool per `Signer`, a successful `pool_start` drops the previous pool along with all its blocks. A spare pool requires a second `Signer` on the stored key.
- Because each `Signer` knows only its own last pool id, give neither of the two signers coins under the id of the other's last pool, or under the id of coins that the other holds (`Coins::pool`).
- Record both ids of a signer, since no function returns either. Keep the id of coins on record until other coins replace them, including after a refused `pool_start`. Perform the test and the hand-over as a single atomic operation.
- Drop a key at both signers.
- End an approval by retiring, in each signer, the blocks that are bound under it there.

### Seeds

Supply each call that takes a seed with a fresh secret one (`prove` takes none), since two releases on one nonce [leak the share and enable a forgery](../../experiments/attacks-glaze/tests/copies_uses.rs).

- Each call hashes its seed along with the own key and the request (`session::hedge`). With this hashing, a known seed is harmless provided the own key stays secret and the pool's id is new. If the source is known, anyone who reads the own key learns all draws, and [12 releases produce the share and a forgery](../../experiments/attacks-glaze/tests/sources_known.rs).
- Once a step has refused, never pass it the same request with the same seed again. No function checks for this.
- Draw the dealer's seed, its keys and the coins of its ciphertexts from a sound source, since the dealer's calls do no hedging. In an optimized build they need 1 MB of stack, like `group_plain` and `group_listed`.
- A key that has no list and comes from a build with no own key is re-dealt.

### Coins

Hand coins on untouched, as their maker returns them. `Coins` identifies its pool, set, party, key and row. With the feature `lab` off it cannot be copied or read, and the pool's first step consumes it.

### Approving messages

Call `Signer::reveal` only with a message that the application approved for this signer's key and set. The call compares nothing but the message (the context string is empty).

- An approval applies to one party and serves no other party that the calling program runs.
- An approval carries the dealer and list of its deal. Its validity lasts only while the calling program holds this deal under the key: file it under the deal's name, or under kid or gid for a generated key, and at each call check that name against the one under which the signer's key was loaded.
- Dropping a key names its deal and deletes that deal's approvals, per section 11 of the specification.
- Where no approval stands, make no call, as empty bytes approve the empty message ([three signatures on it](../../experiments/attacks-glaze/tests/copies_names.rs)).
- Approvals are never consumed by a step, and later steps do not ask for them. That leaves `Signer::retire` as the way to withdraw an approval. It works on the pool the signer holds at the moment of the call.

### Identifying cheaters

Rely on a name in `Abort::Party` only if the channel binds each reply, and separately each commitment, to sender, position, pool, block and step. Without that binding, a replayed reply or an altered commitment [blames an honest party, at each of four steps](../../experiments/attacks-glaze/tests/copies_names.rs).

- A coordinator that joins replies without testing the length of each has the same effect, [at the four lists of openings](../../experiments/attacks-glaze/tests/copies_names.rs). A doubled value with an empty one beside it moves the positions of the others.
- `tests/common` contains a coordinator that runs this test.

## Limitations

### Loading entries

There are three stages at which `list::load` refuses an entry. They test:

- the version, list, set, lengths and scale (`Load::Unlisted`);
- the digest (`Load::Damaged`);
- the size of the share, that the share equals the rest when N = T, the key check and kappa (`Load::Faulty`).

Of these refusals, only the last leads to a stop on disk, and only when a second run confirms it. Under the same `list::VERSION`, a build with a false check confirms its own failure. The stop is undone by a crash before this write, by a restore of older bytes, or by a new disk.

With N > T, nothing links the share's values to the rest. The tag that the caller puts on the store protects against a damaged entry but not against [a writer](../../experiments/attacks-glaze/tests/loads_store.rs). No safeguard exists against a dealer that hands out a false share or a short false rest. The dealer's calls and Pool1 refuse one case only, a rest of exactly zero next to a share; that rest passes the key check, and [it signs if this test is left out](../../experiments/attacks-glaze/variants/loads-bare.out). For N = T, a false share loads alongside a false rest equal to it, provided that this rest passes the key check with the entry's kappa.

A load computes the inverse of kappa and phi just once, and a group builds its samplers just once. No step makes any of them a second time to compare with. A transient fault at either point skews every nonce after it, and with enough releases the rest is exposed: one flipped bit (105 of a word of the inverse, or 112 of a word of phi) [showed the line of the rest at all 128 roots from 16 releases](../../experiments/attacks-glaze/tests/loads_groups.rs). In the same way a group computes the numbers of the score, its level and its window once, so a fault there can distort each later test.

### Faults in signing

No step after Pool1 tests the share or its scale a second time, and between the checks of Answer and the response, the nonce, the challenge and the masks go untested. Combined with T − 1 cheaters, one fault there can yield the share and a forgery ([output](../../experiments/attacks-glaze/variants/answer-faults.out)). As an example, a signer holds the coefficients of c in 64-bit words all the way from Score to Answer. Prove and the checks of Answer look at 8 bits of each (`challenge_i8` in `session.rs`), while the product takes all 64, so one flipped high bit clears every step. The crate does not carry out [the test against faults](../../../proofs/glaze-faults.md).

### Groups and rows

Outside the feature `testing` the fields of `Group` cannot change, and each function that builds a group accepts rows from this crate only, since with other samplers a group signs and [reveals the line of the rest at all 128 roots from 2,000 releases](../../experiments/attacks-glaze/tests/loads_groups.rs). Block sizes that do not match [end at the first step of a pool, or at Answer with no name](../../experiments/attacks-glaze/tests/copies_names.rs).

Corollary 3 of the proof holds for every row of Table 3 in the specification: ML-DSA-87, cells of 11 bits, and more signers than T. For ML-DSA-87 the rows use narrower keys, below the width of ML-DSA-87 proper, and these keys are not category 5 keys. No key tested under one row signs under another. Coins name their key, chain and far (`Abort::Key`).

### Dealt keys

Keys are dealt: at T of T by this crate's dealer, and at T of N by rime-wider's big deal, which the tests and benches call and which recentres the key from 13 of 19 on. A `Key` is made for one signer set, and each set larger than T needs its own row, fixed before the deal.

- With one set checked per call of `dealer::assemble`, its caller withholds all keys until each listed set has passed.
- In the specification, the dealer checks the rests of every listed set (`key::passes`). The tests check all sets at 5 of 7 (all sizes), 6 of 9 and 7 of 10. The benches do so up to 11 of 15 and, with the option `check=all`, at 13 of 19 and 17 of 25 (tests/common/sets.rs forms these rests). In those runs the check takes in all sets of 13, of 18 (ML-DSA-65) and of 17 (ML-DSA-87). Every other run checks the signing set only.
- Signing runs under each row of the specification's Tables 1 and 3, in a test or in a bench (16 of 16 and 20 of 20 in glaze-engine's bench). For some rows, signing happens only in the ignored tests of `tests/wider.rs` (`-- --ignored`, about ten minutes on 8 cores): 13 of 19 and 14 of 20 from Table 1, and from Table 3 both rows with widths (1.0, 1.0), 17 of 17 and four of the six rows at 5 of 7.
- A centred row is not the same as a recentred key. Its theorem takes a dealt key or, on all rows with N = T, a key from [Rime's key generation with a list](../../../proofs/glaze-keygen-all.md#4-the-theorem), which this crate does not implement. When N > T, [another proof](../../../proofs/glaze-keygen.md) extends it to a key generation in five rounds. On ML-DSA-87 the key check keeps the deviation 1,200 in omega^2, in agreement with the proof's Table 3c.

### Commitments

With no approval needed for Commit, the coordinator can make a signer commit its whole pool ([16 of 16 blocks](../../experiments/attacks-glaze/tests/copies_names.rs)), at about 30 kB of memory per attempt (39 kB on ML-DSA-87). The caller sets the pool's bound and retires blocks with no pass (`Signer::retire`), using public values only, as for each act of the calling program that section 11 of the specification lists.

### Timing

On x86-64 and x86-64-v3, with the feature `lab` off, `bash ct.sh glaze` runs every step and turns up no branch, index or division on a secret. It does so in each of these cases: at 8 of 8 on ML-DSA-65, on a plain row and on a centred row, and with five signers on a scale on ML-DSA-87 (`examples/ct.rs`: the dealer, the key check, `from_dealer`, one block of two attempts (one on the centred row), real proofs). Section 11 of the specification enumerates what `ct::open` opens: the seed of A and t (marked open when drawn, while for a dealt key the rule opens them only once the deal proceeds, so no test exercises this rule), the values that get sent, verdicts that end a step, counts of tries, which the proof takes into account, and the beginning of the argument's proof of work.

The same run passes on AArch64. Without the first flag in `.cargo/config.toml`, a checked 128-bit product there [branches once on the size of its operands, and its wrapping form does not branch](../../experiments/attacks-general/compiled.out); on secrets, such products use the wrapping form `fixed::times` instead, within bounds stated in the comments.

### Wiping

Wiping is best effort; the proof does not depend on it (static corruption).

- Each step of a signer that computes on secrets overwrites 128 kB of stack once it finishes. Prove also wipes what the block fixed before the toss.
- A leaf whose proof fails is wiped (`tests/wiped_leaves.rs`).
- Because a group is formed in frames that were overwritten beforehand, an optimized build leaves it holding fewer than 40 leftover stack bytes, which arrive with its arguments (`tests/wiped_groups.rs`).
- A signer holds the fields of its pool and of its coins in two blocks. Freeing a block wipes it in full, and before that its unset bytes retain leftover stack bytes (`tests/wiped_signers.rs`).
- Moving a `Key` makes no copy of kappa, its inverse or phi, because the three are boxed. In the blocks freed by a deal, a load and a hand-over to signers, `tests/wiped_keys.rs` finds none of the three, and in the padding of the box it finds nothing. `key::test` hands back a `Box<Tested>`. A caller that moves the values out of that box frees the box without wiping it, so it falls to that caller to wipe the values. `key::design` and `check::run` return kappa and Gamma by value, and wiping both is their caller's duty. `key::passes` returns only the verdict.
- In the blocks freed by a deal with a list, by a load, by each kind of refusal and by a drop, `tests/wiped_entries.rs` finds no share, rest, pair key, kappa or digest of an entry. It also finds no value of a boxed `Steps` once that `Steps` has been dropped.
- No pick has an unset byte, and blocks store every pick in a box. As a result, the slot of a void attempt has no room for kappa c (`tests/wiped_picks.rs` checks the size and the boxes, including in blocks voided by a table for another format).

## See also

[Rows of glaze](../../../benchmarks/designs/glaze.md), [translation](../../../lean/ties/Rust/Glaze).
