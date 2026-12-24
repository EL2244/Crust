# Two counting steps in the bound on forward-secure seeking

These files check the two counting arguments in Theorem 1 of [the trade-off between state and seek time](../../../notes/keys/forward-secure-seeking.md). They are steps 1 and 3 of its proof, and both are statements about sets. Probability, the random oracle and the seeds are not modeled, so steps 0, 2 and 4 are proved only on the page.

## Step 1: too many epochs force a long root list

`RootCount.step`, in [CountingStep.lean](CountingStep.lean), says that if event (V) fails, then event (R) occurs.

As on the page, `W t` is the set of points that the owner queries for epoch `t`, `Y t` holds the marked ones, `P e` is the set that the archive queries from the state of epoch `e`, and `J T P a` is the union of the `P e` with `a ≤ e < T`. A root list is a list of pairs of an epoch and a point, and `Roots T P K fst e l` says that `l` is a root list of epoch `e`. The learner is replaced by any map `K` from such lists to sets of queried points. "The first point of `W t` in `S`" is replaced by any relation `fst` that picks only elements of `W t ∩ S`, and picks one whenever there is one.

The hypotheses are:

- each `W t` with `t < T` has at most `h` elements;
- the scheme is correct: for `e ≤ t < T`, some point lies in `Y t`, `W t` and `P e`;
- (V) fails: if `t < T` and a root list `l` of length at most `p` has all its points in `J T P (t + 1)`, then no point of `Y t` lies in `K l`;
- `(p + h).choose h ≤ T`.

The conclusion is that some epoch `e < T` has a root list of length `p + 1`.

## Step 3: a list of bad values is short

`ListBound.lists`, in [ListBound.lean](ListBound.lean), takes sets `P i` of at most `n` elements and a finite set of indices `I`. Suppose that each `Y i` with `i` in `I` has at most `k` elements and misses `P i`, and that `Y j` meets `P i` whenever `i < j` in `I`. Then `I` has at most `(n + 1) ^ k` elements. Here `Y i` and `P i` are the proof's bad values $y_i$ and their witnesses $P^i$.
