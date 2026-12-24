# A model of joint payments with session memory

These scripts go with [Joint payments with session memory only](../../../notes/wallets/session-memory-joint-payments.md). They run the protocol in a small Python model, and show what goes wrong when one of its rules is removed. Run a script in this folder as in `python3 retry.py`. The `.out` file of the same name holds its output.

- `model.py` is the model: the cell relation on the path and the three rings, the session with its cache file, and the device with its tokens and seen lines.
- `attacks.py` makes honest runs and tampers with them. Next it tries malformed transactions, mixed rosters, rebuilds, cheating co-payers and lying hosts, against the protocol and against weakened variants.
- `hostile_peers.py` checks that a party holds valid witnesses when its peers lie (Lemma 4), and that each session name has a private point (Lemma 7). It also computes the fork depths that defeat a weaker retry rule, lets a relay open a link in open mode, and cancels a request under the right account and the wrong one.
- `retry.py` adds blocks, forks and a host with a log. It plays six weakened forms of the retry rule against the full rule (Proposition 3), two cases beyond the rule, three retries that the rule allows, and random histories.
- `memory.py` calls saved records and cache files with mixed messages (Lemma 6), and drops the tests of the session id, the parameters, the note format and the single reference one at a time.
- `double_pay.py` pays twice without any log, shows one output in two seen lines, under the same index or another, and repeats a cell by leaving a token out of the plan. It also counts how often twelve drafts show all of a party's real nullifiers, and finds the span of a token's deadlines.
- `tokens.py` covers repeated releases, cancels, stale anchors, and one request paid from two accounts.
- `counts.py` computes the bytes of versions, sessions and seen lines, the layouts that blind mode allows, the anchor windows and the probability 2/9 of Proposition 12. It also tests the proof seeds, and reads a net through masks that are not bound to the ciphertexts (Proposition 13).
- `bounds.py` needs no model. It computes the error terms for ideal functions, and the work at which they reach 1.
- `leakage_supply.py` has its own symbolic model. It compares the linear span of what an insider sees with the leakage that is allowed, and checks supply and the tiling of scopes exhaustively on small rings.

In the code, `press` is an approval, `rho` in a session is the roster, a layout's `run` is its list of segments, and `ver` is the string τ. A tuple such as `('nogate',)` names a weakened rule, and `()` is the protocol itself. Many of the scenarios are deterministic, and are repeated only with fresh keys and amounts, so their counts are all or nothing.

## Where the model is simpler than the page

The hashes are real. The signatures, the KEM and the proofs are ideal, and a proof is checked by running the relation on its witness.

The ledger has no mints or memos, and no transparent data beyond the net outflow. Notes enter the tree only as a script places them, and only `retry.py` has block hashes and forks. A party's plan has one account, one scope and one hedge key, the session does not check KEM keys, and requests overlap only by a payee's address. The device takes at most two references and has no dust threshold. With no memos and records, it tests rule T2 without the conditions on the text and the record.
