# What small models of the relations can output

`closure.py` tries the invariant of [the sixteen relations](../../../notes/recursion/self-verifying-proof-relations.md) on toy cases. It treats hashes as free symbols, applies small models of the relations until nothing new appears, and prints what it reached. Run it with `python3 closure.py`; its output is in `closure.out`.

The first part models `null`, `sgx`, `rl`, `mg` and `mv`, on trees of at most two leaves. At the anchor `a1`, only the spend `D0` and the approval `f0` are true, and only they are reached. The script then leaves out one condition at a time, and each time a false leaf gets through:

- `anchor`: a child may have any anchor.
- `n0`: `rl` does not wait for the quorum.
- `msg`: `rl` accepts signatures on another message.
- `samejoin`: `rl` may rebuild its join with different bits.

The second part models the four circuits that cache facts about history, `hs`, `hv`, `up` and `bd` (section 2 of the page), with two keys and five epochs. It reaches no false fact, unless `bd` may change its key where one of its lanes continues another, or `up` may skip an epoch.
