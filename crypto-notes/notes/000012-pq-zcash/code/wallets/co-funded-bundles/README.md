# Co-funded bundles: a model of the device's rules

The code here implements the model from Appendix B of [the co-funded bundles page](../../../notes/wallets/co-funded-bundles.md). Hashes, signatures and memo entries in this model are idealized, and there are no anchors, no nonce derivation and no hosts. Kept values do not appear on its screens. A holder with change rejects a bundle with transparent inputs unless asked to sign for them, whereas the device on the page signs and displays the change as not kept. All members of a shared account see the same marks. *Tile*, *holder*, *guest*, *put*, *mark* and *record* carry their meanings from Section 1 of the page. The code renames three things: an account's tile is a *seat*, an approval is a *press*, and the transparent pool is the *lane*.

- `seat_model.py` builds bundles, applies the device's rules and the user's comparison, and looks for a loss.
- `seat_tests.py` runs honest payments, attacks on our rules, probes for linking and a random search. `python3 seat_tests.py 10000` takes a few minutes and prints `seat_tests.out`.
- `costs.py` computes the page's sizes on chain, times, counts of hash calls on the device and the size of its requests, and prints `costs.out`. It reads the times from the outputs of [the design's prover](../../systems/build-timings) and [firmware](../../systems/recursive-design-specification/firmware.out).

## Reading the output

Each scenario is run with all checks on, and then with the checks after `off` deleted. The result is `invalid` (no witness satisfies the action statements), `refused`, `mined` (with no loss), or `LOSS` and its kinds:

| Kind | Meaning |
|-|-|
| `over` | An account loses more than its user meant. |
| `sink` | Approved value reaches something that was not shown. |
| `miss` | A payee does not find a note. |
| `screens` | One account approves different screens for one txid. |
| `twice by seed`, `twice by retry` | A user pays twice, from two accounts. |
| `unmeant joint` | A solo payment lands in a joint bundle. |
| `norow`, `false row` | A restored guest finds no unique record, or reads a wrong history. |

The attacks delete `net`, `tag`, `tmp` and `ahold` only together with other checks, so the `alone` lines delete each of them singly, on every scenario. Only `tag` then causes a loss, the same one as `K`, because that switch also takes $K$ out of $\gamma$.

The `probe` lines copy a group from an earlier bundle into a new one. They print whether the device refuses and whether its mark repeats, since either could link the account. The last shows why guests contribute a random word when there are three parties.

The `random` lines count the results of random bundles, with no check deleted and then one at a time. The search finds a loss for most of these deletions. `error` counts bundles on which the model raises an exception.

## Switches

| Switch | The check that it deletes | Rule |
|-|-|-|
| `open`, `gam` | Other accounts' descriptors are recomputed; so is their $\gamma$. | 1 |
| `tile`, `own` | The ranges tile the bundle; the signed range is a tile. | 1 |
| `K`, `tag` | $\gamma$ hashes $K$; it has its own tag and hashes $K$. | 1 |
| `neg`, `sum`, `net` | Puts are unsigned; they sum to at most $v(K)$; the signer's put matches its notes. | 2 |
| `mown`, `moth` | The signed guest tile has the mark; no other has. | 3 |
| `mrest`, `mD` | The mark reads its own group; it reads the last descriptor. | 3 |
| `dup`, `last` | Common outputs are distinct places of the bundle; they lie in the holder's tile. | 4 |
| `entry`, `rcm` | An output has a memo entry; its blinding word is correctly derived. | 4 |
| `lane`, `idn`, `tmp` | Only the holder signs transparent inputs; only it names `id`; no one-time key signs. | 5 |
| `name`, `each`, `one` | A guest leaves a record; it does so in each group with an input; other own texts are 0. | 6 |
| `rgrp`, `rrng` | A wallet seeks the record beside its own spend; it lists payments from that range only. | 6 |
| `range`, `unused`, `count` | Values are integers in range; unused slots hold none; a bundle has the stated number of groups, each of four actions. Without `range`, value is made from nothing and the result is `mined`. | |
| `aacct`, `ahold`, `aseats`, `akin` | The user compares the account; the role; the number of tiles; the marked accounts. | |
| `aput`, `acom`, `apriv`, `acap`, `asec` | The user compares the put; the common lines; the own lines; the fee cap; the transparent part. | |
