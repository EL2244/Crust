# The logged ledger in use: programs on pruning, upgrades and wallets

All but the last of these programs go with Sections S6 to S8 of [the logged ledger in use](../../../notes/systems/logged-ledger-theorems-pruning.md). Run the `.py` programs with `python3`. The output of each is in the `.out` file of the same name.

Two are exhaustive searches on small cases, and use only the standard library. Each checks a rule, then weakens it to see which of its clauses are needed.

`branch_pruning.py` goes with Lemma S6.4(b). It applies rules B1–B6 of [the list of assumptions](../../../notes/systems/logged-design-premises.md) to schedules of one or two upgrades, which move an anchor's lag, its lifetime, the note tree's depth or the ends of epochs. It counts the schedules on which a pruning validator lacks a `root` or a nullifier `set` that some block may read, has fixed an epoch `tree` at the wrong height, holds a root of the wrong `depth`, or lets a bundle be mined outside the `window` of epochs whose nullifiers it shows. Under the rules there are none, and each of five weakened rules fails on some schedules. The last two lines go with the further rule on anchors after the lemma. They count the schedules on which B1–B6 admit an anchor under an index other than the one in its header. It runs for about two minutes.

`coin_ids.py` goes with Proposition S6.7(a). It searches histories of up to three heights and six transactions for a transparent coin's id that is made or taken twice. Txids are symbolic, so they never collide. With all the tests there is no such history. There are some if ids have no date, or if the validator does not refuse an id that was already made in the same block.

The other three run on [the prototype chain](../logged-design/chain), after `bash build.sh base` there.

`pay_twice.py` goes with Theorem S7.4. A user pays a debt, the host loses its files, and the user pays again. Each line either keeps the rule for a stateless host, which the page states before the theorem, or breaks one of the duties that it leaves to the user or the device.

`route_bytes.py` gives the bytes of withdrawals and deposits, of the lane, of a payment buried under merge proofs, and of a wallet's own block proof. Its saved output is for real merge proofs (`bash build.sh`, `REAL=lan`).

`starvation.sh` runs three cases of [the relay policy's tests](../../wallets/pool-relay-flooding) for Appendix A of [the logged design](../../../notes/systems/logged-design.md). Each case runs with the whole policy, and then without its rules on the scarce places of a block, which the design's own relay rules do not have. Run it with `bash`. Each node draws a fresh key for its order of payments, so in the first two cases the counts without those rules vary from run to run.
