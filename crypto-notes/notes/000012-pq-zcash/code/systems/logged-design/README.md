# The logged design: a prototype chain, models and cost scripts

This is the code for [the logged design](../../../notes/systems/logged-design.md). Each `NAME.out` is the stored output of the program or part of that name.

The code has its own short names. `Q` is the first stage and `M` the second, which the scripts in `bytes/` write `N`. A *leaf* or *payment* proof is a group proof, a *node* is a merge proof, a *seal* is a block proof and a *closer* is a block prover. A block proof's *batched* items are its stacked ones. An *era* is an epoch, a *form* is a bundle, a *press* is an approval, *clear* means transparent, *taken* means accepted, and `m` is the txid.

## The prototype chain

`chain/` has a ledger, wallet, device, host, merger and miner in Python, over C++ libraries for the group, approval, merge and block proofs. It is not constant time and does not withstand faults.

| Command, in `chain/` | What it does |
| --- | --- |
| `bash build.sh base; bash run.sh stub` | Runs the suites with ideal tokens for all proofs |
| `bash build.sh; bash run.sh real` | Runs them on real proofs, and then compares the two validators (`compare.sh`) |
| `bash run.sh device` | Runs approvals on the emulated device |
| `bash run.sh sizes`, `bash run.sh times` | Measure the lengths of block proofs over all shapes, and the bytes and times of whole blocks |
| `bash times.sh [avx2]` | Measures the sizes, times and memory of the other three proofs, of merging, and of closing an epoch |
| `bash run.sh traffic` | Runs the second stage at twelve payments per simulated second |
| `bash compare_proofs.sh [mutants, times]` | Compares the validators on blocks with real proofs, switches off the second one's tests, or times it |
| `bash forged.sh` | Puts honest block proofs under other lists, covers and branches, forces proofs on false items, and runs provers that fail one test of Check alone |
| `python3 flips.py Q` or `M` | Flips a bit in every byte of a release and of a merged object (after `KS=128 bash build.sh`) |
| `mutants.py`, `mutants_text.py ledger` or `wallet`, `mutants_close.sh` | Alters the source in one place at a time. `LIVE` marks an alteration that the suites miss, and any failure or timeout counts as catching one. `mutants_kept.txt` says why each alteration marked so changes no verdict |

It needs g++, an OpenSSL with ML-KEM and SLH-DSA, and Python with numpy, blake3 and pycryptodome. The processor must be x86-64 with AVX-512, GFNI, VBMI and VPCLMULQDQ, or with AVX2 under `AVX2=1 bash build.sh`. The device needs what `shared/cortex-emulator` lists. Builds with `-DTEST` take statements as given and are not for use with secrets.

- `chain/payment/` is the group proof, a configuration of `shared/group-proof`, and `chain/approval/` is the approval proof. Each has a prover, Check, a second Check in Python, and tests (`bash test.sh`; the group proof's takes `Q` or `M`). `test_families.cpp` breaks each family of the group proof's constraints alone, and `reuse.cpp` recovers the key from two approval proofs on one tape.
- `chain/node/` is the merge proof. It and the group proof use `shared/tower-kernels`. `node/lying.cpp`, `payment/lying.cpp` and `approval/lying.sed` make the provers of `forged.sh`.
- `chain/seal/` is the block proof, and has [a README of its own](chain/seal/README.md).
- `chain/device/` is firmware that makes approval proofs on a Cortex-M4 (`LEAN=1` picks a smaller memory map). It knows one branch and takes no transparent input. It signs three malicious requests that the reference device in Python refuses. Those are the lines "equals the reference False" in `run_device.out`, and Appendix B of the design describes them. `python3 device_faults.py` injects faults into it.
- `chain/validator/` is a second implementation of the block rules, in C++, with a generator of random chains. With `FILES=build/files` it checks all proofs with its own code (`proofs/`), whose slots of merge proofs follow `chain/node/`. It tests the circuit files' digests and some of their ranges only (not the indices in the tables of approvals and payments), and the ranges of a branch record's constants. Without `FILES`, it takes proofs as passed. `test_proofs.cpp` runs its tests of proofs on inputs made for each, and all 52 are noticed when switched off. On the compared chains, 25 of 188 alterations of its rules go unnoticed; for each, `mutants_kept.txt` explains why no verdict changes. `compare.sh` generates a throwaway signing key on each run.

The group proof's tests report that a few flipped bits of a statement are "taken". These all lie in the fields `m` and `zid`, which Check does not read. They are bound elsewhere: a validator computes the txid from the bundle's core, the core and `zid` are both hashed into `nx`, from which the challenges derive, and the approval proof reads the txid.

The suites run on epochs of 16 blocks (`config.py`), and on real proofs nearly all at capacity 64. Runs with full-size epochs skip ahead on synthetic history. All seeds, keys and fresh bytes in these scripts are constants or come from a seeded generator (`SEED`). A host's coins also read a hash of its source and of the approval library, so some counts move with these. A case also counts as refused when the honest parts cannot build the hostile block, as when a block prover's own Derive fails.

## Cost scripts

These need Python with numpy (`checking-time/fit.py` also scipy), and use the byte model in `shared/logged-design`. That model fits the size of a block proof to the 445 lengths from `run.sh sizes`, with a root-mean-square error of 234 bytes.

- `bytes/tables.py` gives the on-chain bytes per payment, by stage, block size, merger size, fill, cuts and memos. Its rows `W` are a variant that checks a signature inside the group proof. `bytes/slot_calls.py` models the hash calls in a group proof's Check, with and without that signature, against the room in a merge proof's slot.
- `network/simulate.py [rate]` simulates Poisson blocks with rival miners, mergers, cuts and malicious miners. It has two rates, 910 payments per 75 s (written 12.13) and one per second. Proving times come from `chain/run_times.out` and `chain/times.out`. Proofs are ideal, there is no fee market, and the stored output is for one seed.
- `seal-shapes/rounds.py` bounds the error of each round of the block proof's opening. `search.py J` finds a shape for J hash calls (the stored output has 512, 1824, 4864, 131072 and 524288). `certify.py` checks that all 105 shapes meet $2^{-133}$. One round is budgeted at exactly that target, so every line prints 133.00.
- `scan/scan.py` gives the bytes that a stateless wallet reads, and times one memo part under eight ML-KEM-1024 keys (`scan.c`, with OpenSSL). `scan/past_reads.py` gives the bytes of the epoch trees' nodes, and estimates the time to rebuild a read from the time to close an epoch.
- `losses/losses.py` sets single terms of the bounds against the work: guessing among many keys, the KEM's advantage in the privacy sketch, and decryption failures for shared accounts.
- `checking-time/run.sh` times the validator's check of proofs on blocks of many shapes, on the chain with real proofs, and fits the charges of Appendix A to those times.

## Symbolic models

These run the design's rules at toy sizes, with ideal hashes and proofs, against random and aimed attackers. They need Python with numpy. Each can also delete one rule at a time, to see whether an attack then appears. If one does, the rule *falls*. Otherwise it *stands*; perhaps another rule covers it, or perhaps the runs missed the attack.

**`ledger-model/`** tests safety, on rings of up to seven actions. It has no byte layouts, and its transparent pool grants coins on request. `bash worlds.sh [K]` runs 80 times K malicious worlds, `bash deletions.sh` deletes rules, and `bash games.sh` plays the games for theft, freezing, lost outputs and restoring. `exhaustive.py` and `two_branches.py` check seats, sums and nullifier windows.

`aimed.py` directs one attack at all but six of the rules whose deletion the random worlds miss, running it with the rule off first and then on, and `aimed_kept.txt` records a reason for each rule that stands. Among the events it counts, `Slow`, `Bloat unpaid`, `Tr value` and `Key form` restate the deleted rule; `Dead` is an approved plan that no block includes, which leaves everyone's funds intact. Three fields of the statement (the branch, the expiry and the memo parts) fall only in the variant `P.SG=1` below, whose relation reads the txid. The grinding-bits attack lets a false proof through on one challenge in eight, and the attacker gets 16 tries.

In `worlds.out`, a counter such as `thf dm ok` counts blocks that the validator accepted from one attack script, whether or not anything was stolen. That script posts a dummy input on a victim's secrets, which is valid and spends nothing. Two settings let attacks succeed on purpose, to test that the reduction notices:

- `P.NMB=17` cuts names to 17 bits, so that the attacker can collide them (`thf name ok`). The model must then find the collision, which it counts as `Short`.
- `P.SG=1` is the variant with a signature inside the group proof, and in half of its worlds lets the attacker forge that signature (`thf sig ok`, `thf one ok`). The model must then read the forgery from the heads, which it counts as `Forge read`.

**`privacy-model/`** runs the real and ideal worlds of the privacy sketch side by side, under random scripts (`environment.py`). It has at most four groups per bundle, and leaves out joining, block proofs, stale wallets and founding. `bash views.sh` counts the scripts whose views differ; views are also treated as different if the attacker can compute the tape of an approval. `python3 cheating_simulator.py 500 [nofill]` runs the functionality under a lying simulator, and `python3 tree_observers.py 300` counts what merge trees show to the chain and to a relay pool.

`bash controls.sh` removes one leak item, test or rule at a time, and `bash mutants.sh` makes further alterations. At 40 scripts each (24 for three of them), 38 of these 115 changes show no difference. `python3 aimed.py` breaks 14 of the 38. Nine of its scripts are written for the change and five are random ones from chosen seeds; five grant the attacker a lucky guess, and two win through a halting event under sound proofs. `aimed_kept.txt` explains each of the other 24. For 14 of those, a script wins once the stand-in rule is also removed, in four of them by a test of the real world's hidden state.

**`game-model/`** plays the games for the ledger, founding, paying once and privacy, and the flat design's privacy game. `bash run.sh NAME` writes `NAME.out`, where `NAME` is `ledger`, `once`, `privacy`, `flat`, `founding`, `deletions_ledger`, `deletions_once`, `deletions_privacy` or `deletions_aimed`.

`deletions.py` skips a script that raises an exception, and does not count it as an attack. Its line `idle` lists the rules that change no game when deleted singly. `deletions_aimed` then plays 54 attacks, each targeting one of these rules or a set of rules that cover for one another, and fails if an attack also wins with fewer deletions. `deletions_kept.txt` records a reason for each of the 83 rules that still stand alone; 25 of them belong to such a set, while no attack is aimed at the rest.

Besides the events of Theorem A, the ledger's games score a mined payment that has expired or pays out more than the screen showed (`Dev.exp`, `Dev.unseen`), a transparent coin spent without approval for its account (`ThfT`), an address that needs no key (`Free`), an anchor where pruned and full validators would disagree (`Split`), and a merge proof that breaks what Theorem M's extractor relies on (`Ext.size`, `Ext.order`). `Dev.exp`, `Split` and `Ext.size` restate the rule they catch. Three of the device's tests fall solely because the ideal world makes the same test (`bit Plan`).

`python3 address_word.py` plays the script on disclosed keys twice, with and without the address's word `sa` in the digest `dg`. `Coin`, `Dname` and `Rebuild` are the answers of the move Peek, and `narrow=1` uses a plan's 16-byte randomness in place of the wider one.

The logged design's privacy games here differ from the design in two settings. They turn off `A.depkey`, the device's test that a deposit spends a coin of its own transparent key. They also set `sl=1`, which makes a block proof's length depend only on its number of items.
