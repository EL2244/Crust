# The recursive wallet: models and simulations

These programs go with [the recursive wallet](../../../notes/wallets/stateful-light-wallet.md). They test its rules at toy sizes, with ideal proofs and signatures. Most can delete one rule at a time, to show what it prevents.

Run a script with `python3 NAME.py` in its folder. Its stored output is `NAME.out`. In `simulator/`, `sh run.sh` regenerates every output and shows each command.

## The believed tip (§4)

- `believed-tip/anchor.py` checks Lemma 4.1 on toy chains: what an anchor fixes, how one path renews the others, and spends in open blocks. It also illustrates ties, with a leaf that hashes note and memo standing in for the head word.
- `believed-tip/tip_bytes.py` computes the byte counts and waits that the section quotes.
- `believed-tip/servers.py` runs three servers, some of them lying, and prints how long rule H4 holds sends back (Theorem 4.2(b)).

## Bytes (§5)

`bytes/memo_model.py` implements addresses, channels, memos, the device, Rec and Scan. Its KEM is a toy with the lengths of ML-KEM-1024. It has 2^8 numbers per channel in place of 2^16, and does not check balance.

- `memo_tests.py` prints body sizes, and tests honest recovery, malicious memos and deleted rules.
- `splice_tests.py` tries memos spliced from two plans under a false anchor. With all rules on, one leak remains: flipping a byte of the tail shows the kind of text.

## History (§8)

- `history/real_ideal.py` runs a wallet against a simulator that has no keys, with nullifiers as symbols and small parameters: `python3 real_ideal.py [runs] [processes]`. Two of its 42 rule deletions show no fault in 100 runs.
- `history/ask_bytes.py` counts the bytes of a prefix ask. It needs numpy.
- `history/ask_check.c` builds an epoch tree, serves asks, and tests the wallet's check against tampering. The compile line is at the top. An answer that skips a prefix passes only if the leaves served for another prefix cover it, which happens once in the runs with 512 prefixes.

## Assumption (N) (§11)

`anchor-binding/moves.py` searches, on free terms, for a way to mine a payment on a chain that holds none of its released anchors. It does so with and without the bound signature and the planted key.

## The simulator (§13)

`simulator/` runs toy wallets on an ideal ledger, `ledger.py`. The sender and reader are in `payment_wallet.py`, and `joint_wallet.py` adds the rules for history and the tip. Every rule is a flag, which the environment can override, as in `SET='dict(bar=0)'`.

| Programs | What they do |
|-|-|
| `joint_runs.py`, `payment_runs.py` | Random runs with drops, forks, loans, lies, wipes and copies. They count notes missed, debts paid twice, and nullifiers that were both asked for and shown |
| `joint_table.py` | Sums `joint_runs.out` into the table of §13 |
| `daily_runs.py`, `credit_lag.py` | Runs at daily rates: refused sends, quotas, loans proved at home, waits under four loan rules, and blocks until a credit |
| `scenes.py`, `retries.py`, `late_numbers.py` | Scripted scenes, with single rules deleted |
| `reanchor.py` | Scenes that show what rests on (N) |
| `pairs.py`, `*_pairs.py`, `short_*.py`, `false_hit.py` | Two worlds that differ in one secret. `DIFF` marks a view that tells them apart. They sample the leaks, and do not list them all |

The toys have short epochs, one account, a stand-in KEM of the true sizes and lookups in the clear. Anyone can issue money, by a bundle with a fresh id. What two servers agree on is read off the true chain, in place of a second server's answer. Except in the runs with lies about the tip, a host refuses any server whose chain is no longer than the last that it saw and differs from it. A restore reads without quotas, and the random runs start every account at genesis. A running hash of the blocks' digests stands in for the digest tree, and posts hold the anchor at their cursor. After a wipe, a toy inverts the labels in the blocks that it reads, where the rule Wipe asks for those of $2^{18}$ addresses. After a noticed loss, the toy user marks the requests for a debt as doubted until one is recorded. It counts a debt as paid once a payment of it is final.

### Reading the outputs

- `UNPAID` counts debts that the chain has not paid when a run ends. Of these, `said_paid_not` had a final payment that a deeper fork removed, after which the user did not retry. The others were still waiting. The two `*_controls.out` files leave `UNPAID` out.
- `joint_runs_unbarred.out` (`bar=0`) holds credits back only as rule H2 does, without the toy's extra hold at the turn of an epoch.
- `scenes.out` comes from a run with `Wphi=0`. This setting removes the φ-block margin from the height W in the rule Wipe (§6), since that margin hides several of the rule's other clauses. Some scenes also switch off additional rules, to isolate the rule under test.
- In `history_pairs.out`, the pair `mined` differs for one seed in six, because the asks have size 16 in one world and 8 in the other. That size is the ω that §8 lists as a leak.
- `random_pairs.py` uses a wide window (g = 7), larger quotas and no wait on low numbers. Its worlds first differ in whether a new version shares a value with an earlier one (`new:share`), or waits on the rule Parent (`wait:P`).

In the code, a *form* is a version, a *press* is an approval, a *name* is a tag, a *cell* is a tracked nullifier, and a *file* is an epoch tree or a plan's record.
