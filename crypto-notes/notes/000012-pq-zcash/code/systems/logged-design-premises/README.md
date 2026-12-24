# Upgrades that change timing

These simulations accompany Part 3 of [What the logged ledger's theorems assume, and how much of them Lean checks](../../../notes/systems/logged-design-premises.md). Each draws random toy schedules of 90 blocks, with up to three upgrades that may change the epochs, the lag and the life of anchors. They model heights and epochs only, with no proofs, hashes or wallets.

- `schedules.py` draws the schedules and lists the anchors that each block may cite, with and without a rule on anchors across upgrades (a stricter form of B4(b)). It counts anchors whose index differs from the one in their header, and blocks that fall outside the epochs for which a bundle shows names. With the rule there are none.
- `epoch_close.py` counts the schedules that leave room for a double spend when an epoch is closed by the calendar of the block just accepted (A), by that of the next block (B, which is rule B5), or with timing unchanged (C).
- `dropped_links.py` counts the schedules in which a header needs a link of the digest `zid` that a pruned validator has dropped.

`sizes.py` belongs to Part 2. It counts what a block and a chain contribute to hypothesis (4), compares the finders' work with the cost of a collision, evaluates the term for a query that holds a seed, and finds how many openings would break the bound on (Sc) if their calls were not charged.

`bash run.sh` writes these four `.out` files, and needs only plain Python.

`room_halt.py` belongs to Part 1. It runs on [the chain](../logged-design/chain) with ideal proofs. A block lists eight mints. If the branch can hold only eight notes, both validators reject every block at the height at which the mints fall due. To produce its output, run `bash build.sh base` in the chain's folder, then `bash room_halt.sh`.
