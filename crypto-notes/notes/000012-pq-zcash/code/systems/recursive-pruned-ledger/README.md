# An executable model of the recursive pruned ledger

These scripts test the rules of [The recursive pruned shielded ledger](../../../notes/systems/recursive-pruned-ledger.md) at toy sizes, with an ideal hash, signatures, tokens, KEM and proofs. Each check and hash input has a named switch, and a *mutant* is the model with a switch off. An attack should fail on the intact model and win on the mutant that it targets. If it names several new switches, it must also fail when any one of them stays on.

They need only Python 3, and import `../hash-signature-ledger/model.py`. `sh run.sh` writes every `.out` file and shows each script's arguments.

The code says *cell* for a group of actions, *form* for a version of a transaction and *place* for a seat. The page's modes Qu, Sp, Cy and Eo are `qu`, `sp` or `spread`, `cy` or `cycle`, and `e` or `either`. A seed's children $s_1$ and $s_2$ are the hashes `base` and `eo`. The masks $\Pi_1$ to $\Pi_7$ are `pad` 0, 7, 6, 3, 1, 2 and 4, as in the specification, and `pad` 5 gives $\mu$. The hash `mkey` gives $\mathrm{ik}$, $\mathrm{ovk}$ and $\mathrm{xk}$ as roles 0, 1 and 2 under $\mathrm{vr}$. Under $\mathrm{ik}$, roles 3 and 4 give a KEM key, 5 picks it, 6 gives an index and 9 the address tag.

## The model

- `chain.py` has rows, items, caches, quorums and merging.
- `wallet.py` has devices, accounts, memos and co-payers.
- `alarms.py` has the monitors, which raise an alarm when a clause of a theorem fails.
- `figures.py` computes the page's figures at the real constants: the age bound, the heights at which a version can be mined, the bounds of a wide quorum, the privacy terms, also for the supplement's Theorem 14, the cost of searching for a KEM failure and the hashes in a scan.

## Integrity

- `base_attacks.py` and `rule_attacks.py` run scripted attacks on the base ledger's rules and on the new ones. `salts.py` repeats the latter with other hash values and lags. The last traces of `rule_attacks.py` send malformed witnesses, among them short lists and negative indices, which tests without a switch refuse.
- `aimed_attacks.py` targets the switches that those leave standing. It strips single keys, lets a device know only part of the table, and turns shares on.
- `walks.py` makes random malicious plays, and `authority.py` aims them at spend authority. Random plays are a weak search: short runs find 13 of the 220 mutants, and 47 of the 63 on spend authority. A walk holds back about three in ten due payments for later moves, so its count `prove owed` includes some that were proved and not mined.
- `mirror_keys.py` repeats these tests with foreign keys that accept honest signatures.
- `quorum_cases.py` tries all small cases of the modes.
- `cache_closure.py` applies cache steps over two forks until no new cache appears, and checks every fact. It skips updates whose children have unrelated anchors, which the check `upAn` refuses, unless a mutant weakens that check.

## Privacy and memos

- `memo_pairs.py` and `memo_frames.py` check that paired plays of the memo game give equal views. With payee keys whose ciphertexts repeat, they do so only if the mask `pad1` also reads the last descriptor. The plays have no Credit move, and `memo_pairs.py` turns off the device's cap on own notes when it checks that devices accept its plans.
- `memo_search.py` tries malicious memos against Scan. It catches five mutants of Scan that no scripted attack does.
- `address_tag.py` plays a sender against a reader who holds only the incoming viewing key, and against an address whose string the sender lacks. It catches the mutants `hr.at` and `seed.hr`, which the paired plays miss.
- `replay_bounds.py` replays a plan's fresh word under two sets of signers, with and without hashing the signers into it (`i_z_Q`). Without the hash and with different bounds, the two memos share 9 of their 19 words, against 1 with it.
- `node_table.py` checks [the supplement's](../../../notes/systems/recursive-pruned-ledger-privacy.md) table of what is shown and what opens, and `hop_graph.py` checks the order of its game hops.
- `bindings.py` computes which parameters each derived word reads. Its output lists, after `misses:`, those that the word does not read.

## Switches that stand alone

`tally.py` adds up the saved outputs. Of the 220 switches, 190 let an attack win when turned off alone; 183 fall to a scripted attack, five to `memo_search.py` and two to `quorum_cases.py`. Another 19 fall only together with a switch that backs them up. No attack here wins on the remaining 11. [`switches_kept.txt`](switches_kept.txt) gives a reason for every one of these 30. The switch `enThr` falls since `dShared` then refuses to sign for the account, stranding its funds.

In the paired plays, dropping the clause `ownacct` or `toldacct` alone shows nothing, and neither do the mutants `pad2.1 pad3.1 pad5.1 pad5.2 pad6.1 pad7.1 kc.1 kc.2 kc.3 fil.A i_mk_nk`.
