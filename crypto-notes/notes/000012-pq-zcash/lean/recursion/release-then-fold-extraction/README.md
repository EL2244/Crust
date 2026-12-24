# Lean for "Extracting every leaf from a tree of lattice folds"

These files check the counting and the algebra behind [the extraction theorem](../../../notes/recursion/release-then-fold-extraction.md). The oracle model, the reductions, their running times and the norm bounds are treated on that page, and not in Lean.

**The race lemma (Lemma 1), in `RaceLemma.lean`.** A race for a value inspects trials until one shows that value with bit 1 (it *ends own*), or K other values have appeared. The trials are independent and identically distributed, and have finitely many outcomes. `Race.total` is the expected sum of a non-negative payment over the trials that a race inspects. It is defined as the supremum of the expectations over the first $n$ trials; when the value can be shown with bit 1, this supremum equals their limit (`Race.tendsto_total`). `Race.own_mass` is the lemma's first bound, and `Race.trials`, `Race.marked`, `Race.same_class` and `Race.payment` are parts (a) to (d), all for a finite set of values that can each be shown with bit 1. Since the events on which races are entered are independent of the trials, only their probabilities appear. `Race.wald` is Wald's identity for the first $n$ trials, and `Race.own_mass_eq` proves that the first bound is attained when only K values are ever shown, and each can be shown with bit 1.

**Truncation (Lemma 2), in `Truncation.lean`.** `Race.truncation` holds on any probability space. It takes as a hypothesis what the work factor gives for the algorithm halted at each time.

**Counting reruns (Lemma 5), in `LevelsAndOpenings.lean`.** `ExtractionCounting.unroll` takes the inequality between one level's cost and the next as a hypothesis, and derives the bound on reruns per query.

**Opening and binding (Lemma 8), in the same file.** `ExtractionCounting.open_rel` and `ExtractionCounting.open_view` open a column from two challenges that differ in one coordinate, by an invertible amount. `ExtractionCounting.bind` shows that cross-multiplying two different views of a column gives a nonzero kernel vector. These hold for any linear map over a commutative ring, and say nothing of the vector's length.
