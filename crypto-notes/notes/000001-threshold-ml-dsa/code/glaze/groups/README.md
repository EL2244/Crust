# glaze-groups

This crate implements [Glaze group keys](../../../specs/glaze-groups.md), a long-term key for [the joined form of Glaze](../joined) whose seeds are held in common by small groups of parties. Any $`T`$ of $`N`$ parties sign for an unmodified FIPS 204 ML-DSA-87 verifier even with as many as $`T - 1`$ of them corrupt. The module `deal` is a trusted dealer, and the tests sign with its keys. [glaze-keygen](../keygen) makes keys of this kind without a dealer. [The page](../../../ideas/test-hidden/glaze-group-keys.md) lays out the idea, and [the proof](../../../proofs/glaze-groups.md) gives the bound for the specified steps, under static corruption and a classical adversary.

## Terms

Parties answer with Shamir shares. A party's *rest* is the short vector it masks with its nonce. The rest is a weighted sum of the *copies*, random vectors that the party draws from its seeds. Apart from its secrets, a party holds the public *record* of the key, the steering file and its pools. A *row* is a numbered parameter set, and a *job* is a portion of the check on all rests.

## Assumptions

The crate assumes what the joined form assumes, plain or [tossed](../../../specs/glaze-tossed.md) according to the key's list. For the key there is one more, MLWE with continuous errors, which at both widths is a separate assumption. Rows 140 to 148 work with the narrower key, which the ML-DSA-87 verifier accepts and whose level is estimated as that of ML-DSA-65.

## Obligations of the caller

The caller is bound by the obligations of [glaze-joined](../joined) and by [section 6 of the specification](../../../specs/glaze-groups.md#6-what-the-caller-must-ensure). Among other duties there, it must:

- deal honestly, starting from 64 fresh secret bytes; run `Table::check` on all `rests::jobs` of all parties, hand the passes to `Deal::finish`, and until then let nothing, the record included, leave the dealer; following a failure, deal again from new bytes (`Fail::Memory` is not one); reserve the public key the way Glaze's dealer does; prior to the hand-out, test on the packed stores that each pair key and common seed is equal at its holders and that all others differ, and form each seal a second time from the caller's own record of position and key (no call does either); then, before the first seal or the record leaves, erase the fresh bytes, the deal and its copies of the stores;
- test that all identity and encapsulation keys are valid and pairwise distinct, and seal store $`i`$ to position $`i`$;
- send and keep each store in secret, with its record, under one keyed tag that names the run or the deal; give nobody else write access to it, for a store's tag is unkeyed and can do no more than detect faults, and no other test bounds a share, so a changed share under a valid tag loads;
- compose the name did from the committee, list and class approved by the application itself; test that the identity keys are distinct, that none is [blank](../../../specs/definitions.md#blank-keys) and that position $`i`$ holds the party's own; test that the list and [the digest cd](../../../specs/glaze-groups.md#2-rows-and-classes) of the record are those of the description, which no call does; use each description for one key only; let each approval name $`g`$, [the hash of the public key](../../../specs/glaze.md#approvals-and-names); approve a description for runs or for one named dealer, and never for both; accept the reservation, [the record's name kid](../../../specs/glaze-groups.md#5-record-store-and-keys) and the hand-out of a deal under did only when they come from that dealer; hand did and kid to `Record::read`, never reading them (or $`i`$) off the bytes; and set up the group using the record of the party's own store;
- approve each row and set in advance of `Drawn::key`; on `Faulty`, throw away all pools, and do not sign again until a sound copy loads on a sound build; on `Check`, cease work, get rid of the table, keys and pools, and write a durable marker before any refusal leaves; do not end the key permanently unless the build that ran the check confirms it on the same row and set, which the marker records and which are the only ones to run under it (`Form` does not count);
- run only builds that pass the test vectors;
- give the calls 1 MB of stack.

## Running

```
cargo run --release -p glaze-groups --example demo   # 7 of 10 on triples: a key, its check, a pool, a signature
cargo test -p glaze-groups
cargo run --release -p glaze-groups --example check -- 142 0 3 8 1   # one party on all sets: row, party, depth, threads, key
# party 99 checks all parties and ends the deal; threads 0 runs the largest job alone; a sixth word widens the copies as a control; reports go to runs/
```

## Code layout

| Step | Code |
|-|-|
| Classes, weights, variances | `class` |
| Sets, windows | `sets` |
| Roots, copies, parts, sums | `copies` |
| One rest, the walk over all sets, the check | `rests` |
| Shares, the dealer | `shamir`, `deal` |
| Record, store, keys | `store` |

## Verification

The crate is tested and has no refinement proof, so no bound reaches the code. That a build returns the integers of the specification is a premise of [Theorem H](../../../proofs/glaze-groups.md#4-the-theorem). As a defence against transient faults, `Drawn::key` runs the key check twice, forms the scaled share twice and compares $`\kappa`$, its inverse, $`\varphi`$, the numbers of the row and the share. That tables, passes, stores and `Drawn` are produced only by their own calls depends on private fields. That `Deal::finish` takes no pass of another deal depends on the absence of collisions in H_source and H_class.

## Tests

[A second program](../../../specs/reference/glaze_groups.py), written from the specification, replays the vectors (`bash check.sh reference glaze-groups`). The tests check the following:

- Rests equal the plain formula, the walk produces each rest once, and a shift of the inner copies moves a rest by the shift divided by $`t`$ (`tests/rests.rs`).
- Altered records, stores and seeds, values of $`\mathbf{t}`$ out of range, shares beyond the prime, missing or repeated passes, foreign sets, and share polynomials and seeds left at zero are refused (`tests/store.rs`). One test shows that an own seed of zeros passes the check, `Drawn` and `Keys`, so only this refusal stops it.
- A fault planted in one run of the check or in one formation of the share yields no key (`src/store.rs`).
- At 7 of 10, no load accepts a record or store with one bit of any single byte flipped, truncated, or extended by up to 64 bytes. With the names and tag recomputed, no load or key panics on the further changes the test makes (`tests/hostile.rs`).
- At 7 of 10, each failed draw ends the call that made it (in `finish`, every seventh draw was tried), as does a store that refuses its share in `finish` (`tests/draws.rs`). In the same file, the walk draws as many copies as the example check counts: all jobs of one listed set at 7 of 10, and the first job at 13 of 19 and 17 of 25. Failed draws are tested on a stand-in for the sampler.
- Unmodified verifiers accept signatures at 7 of 10, 13 of 19 and 17 of 25, and with all 25 on the same key, on blocks of two attempts and coins that pass, and on the lattice engine at 7 of 10. A share for another set yields no signature (`tests/session.rs`).
- Each change of `tests/mutants.tsv` that [the report](runs/test-mutants.txt) lists fails the test named there. A further one, marked as a comment in the list, fails none, since `Store::open` compares the tag a second time.

## Limits

- Keys are dealt by this crate or come from version 3 of [key generation](../keygen). The code does not identify a cheating party, and if an own seed is lost it cannot be refilled.
- One leaked pair key or seed, or one share modified under a valid tag, can be combined with $`T - 1`$ stores to recover the key.<sup>measured: [fractions](../../experiments/attacks-glaze/tests/groups_fractions.rs), [seeds](../../experiments/attacks-glaze/tests/groups_seeds.rs)</sup>
- Faults: a group forms the nonce samplers once and nothing compares them with the row, so a fault there distorts every nonce that follows, and [enough releases reveal the rest](../../experiments/attacks-glaze/tests/loads_groups.rs). The numbers of the score are also formed once by a group, and of them a signer compares only $`m_0`$ and $`b`$ with its key. Because of this, all later tests are distorted by a fault that shifts the score and the relation in the same way, or that shifts only the level or only the window. `Store::drawn` tests the table once for many sets, using four rests and some copies, and `Drawn::key` forms a rest once. A fault elsewhere in the table, which lasts for all its keys, or in that rest can thus get through both runs of the check. `Drawn::key` compares neither the copy of the rest that the key keeps nor the party, the pair keys, the own key and $`g`$ of the key ([section 6 of the specification](../../../specs/glaze-groups.md#6-what-the-caller-must-ensure) lists what the comparisons miss). From the comparisons in the key it is visible whether a fault changed a value, and a fault that can be aimed therefore discloses one secret bit on each call.
- `Record::read` is used only for deals. A store from a run is loaded through `run::groups::load` with the certificate in full. `Body`, `Store::new`, `Record::of_run` and the calls of `Source` are used by [key generation](../keygen), which holds the passes of the check and the certificate itself: none of them runs the check on rests, so an application must not call them itself. A zero polynomial in the share, an own seed of zeros and, when the record is that of a deal, a shared seed of zeros are refused by `Store::new`, `Deal::finish` and every load ([store.rs](src/store.rs)). No load tests a pair key, and `keys::checked` of glaze-joined tests only those of the set, so no call refuses zero pair keys outside it.
- Checking across all sets is slow. For 17 of 25, a party's check goes through 735,471 rests. With groups of 3, 4 and 5, one party spends 1.3, 1.4 and 2.2 core-hours on it (medians across five parties at depth 2 on eight threads, with the flags set in bench.sh; [times](runs/times.txt), [all parties](runs/check.txt), [counts](../../calc/variants/glaze_groups_check_work.py)). Drawing copies accounts for seven tenths of this or more, and without a processor flag the draws take a quarter longer (0.33 ms, compared with 0.27). Deeper runs draw copies over again and hold less. On groups of 4, depths 1, 2 and 3 draw 6.5, 13.3 and 27.2 million copies and hold 18, 8.8 and 2.4 GB on eight threads. From the measured rates, depth 1 comes out at close to 0.8 core-hours and depth 3 at close to 2.4. Because the first job at depth 1 has a third of the rests, eight threads needed 18 minutes at that depth and 10 at depth 2. The check command listed under Running uses depth 3 and no processor flag, and at these rates it needs an estimated 2.9 core-hours. Virtually all of a job's memory is taken by one line of the walk, and the memory each thread uses shrinks as the depth goes from 1 up to 4 (`examples/check.rs`). If the allocation of such a line fails, the job exits with `Fail::Memory` and may be run again (`tests/memory.rs`). Any other block that cannot be allocated, for instance a party's table or a sum or rest of a job, ends the process with nothing wiped, and a system that overcommits memory can kill it too. The jobs of a party must all run at one depth.
- Timing: `bash ct.sh glaze-groups` examines a deal, one job of the walk, a whole check on one listed set with `finish`, a store and a key at 7 of 10, on pairs and on triples. On x86-64 and x86-64-v3 it finds no branch, index or division that depends on a secret (`examples/ct.rs`). The run exercises refusals of missing passes, damaged stores, zero seeds and false pair keys and, on triples, refusals of zero bytes and of rests that are too long or too short. A second run (`CT_EXAMPLE=ct-faults`, [examples/ct-faults.rs](examples/ct-faults.rs)) uses the source with mocks that inject faults. It tests failed draws, both tests of the dealer's shares, a store that refuses in `finish`, and two runs or formations that differ, and it passes on both targets. Refused blocks appear in neither run, because whether a block is refused depends only on public sizes.
- Wiping is done on a best-effort basis. `tests/wipe.rs` scans the heap blocks that a deal, a check, a store and a key free, at 7 of 10 with one party running all of its jobs. The tests for the working memory of the sampler are in [gauss](../../common/gauss).
- [`tests/padding.rs`](tests/padding.rs) runs three deals at 7 of 10 and follows one party through the deal, the check, the load and the key. It finds that any byte of a freed block that differs between the deals is a public value (record, t, public key, sid, salt, g). All three deals run in one arena, so their addresses match. The test catches one byte of a secret in padding, in any form, but not a value that is the same in all three deals. It passes under both the test and the release profile.
- The walk recurses. At 17 of 25 the frames of the deepest job take up 36 kB of the 262 kB that the check wipes (an ignored test of `tests/stack.rs`, in a release build on x86-64; another test projects this depth from 7 of 10).
- The `lab` feature is meant for tests. It offers a deal under a chosen matrix, stores built without a check and views of secrets. It turns on the `lab` feature of glaze-joined as well, with dealt coins and a deal on zero bytes. The tests put keys under the matrix of a fixed file and skip its test, which no real key may do. Every test and example in this crate turns `lab` on, and `insecure-engine` of glaze-joined with it. With both turned off, [joined-without-lab](../../experiments/joined-without-lab) passes all vectors and signs at 7 of 10.
