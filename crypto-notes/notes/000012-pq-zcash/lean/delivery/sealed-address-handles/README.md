# Sealed address handles: the combinatorial steps

These files check combinatorial steps in [Sealed address handles and a 25-byte scan record](../../../notes/delivery/sealed-address-handles.md). They model no game, reduction or probability over oracles. Try is abstracted to a set for each block: the pairs (epoch, counter) on which it passes for some record.

**The scan**

- `SealedHandleScan.scan_mono` is Lemma 5. A scan with an earlier start block, or with a larger gap, deadline or idle life, accepts a superset of the pairs in every block.
- `SealedHandleScan.scan_complete` is the induction in Theorem 3(iii). Suppose that each of the honest payer's notes lies at or after the start block, passes Try in its block, expires within the reach of that block's epoch, and meets conditions (1) and (2) of the payer's rule. The hypothesis places the notes that those conditions cite, which the payer knows to be final, in earlier blocks. Then the scan accepts each of them there, whatever further pairs the blocks hold.
- `SealedHandleScan.scan_gap` is Theorem 3(v). For each epoch, the counters that the scan accepts are all reached by probing the first $g$ counters and then the $g$ counters after each one found.
- `SealedHandleScan.scan_closed` shows that a channel with no open pair in some block has none later, so that dropping it changes nothing. It assumes a positive gap and epochs that do not decrease.
- `SealedHandleScan.scan_example` runs the scan at the page's constants. For the start block, the reach, the deadline, the idle life and the gap, it shows the last pair that is accepted and the first that is refused.

**The tree**

- `SealedHandleScan.path_extract` is the walk down a false path in Theorem 2, for a tree with four children to a node and with absent positions. If a path for a present leaf reaches the canonical value, then either its leaf hash is canonical, or at some level the path's own input is not canonical and has the canonical hash.
- `SealedHandleScan.path_complete` shows that the honest path reaches the canonical value.

**The barriers**

- `ScanCombinatorics.membership_bound` is a worst-case counting form of Proposition 2. Suppose that every $B$-tuple from $U$ has an encoding in $W$ that accepts each member at its position, and that no encoding accepts more than $a$ elements at any position. Then $|U|^B\le|W|\cdot a^B$.
- `ScanCombinatorics.missing_mass` and `ScanCombinatorics.missing_mass_sum` are a step of Theorem 5. For $0\le x\le 1$ and $m\ge 1$ we have $x(1-x)^m\le 1/(em)$, so a sum of at most $T$ such terms is at most $T/(2.7m)$.

`SealedHandleScan` is in `WindowScan.lean`, and `ScanCombinatorics` is in `Combinatorics/`.
