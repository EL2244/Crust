# Lean proofs for extracting from deep merges

These files prove two arguments of [Extracting from deep merges with one kept symbol per node](../../../notes/recursion/kept-symbol-merge-node.md): the probability calculation behind Theorem 1, and the lower bound of Theorem 2. They import Mathlib.

## The failure bound of Theorem 1

The proof of Theorem 1 gathers every local failure into one event, Ev, and then bounds the probability that some needed body is not recovered by a multiple of the probability of Ev. That second step is proved in a finite abstract game, where probabilities are masses under non-negative weights. In the files, `g` is the descent depth $\phi$ and `al` is the threshold $\alpha$.

| File | Theorem | What it proves |
| --- | --- | --- |
| `PeelingError.lean` | `Depth.Game.peel` | The peeling step |
| | `Depth.Game.depth_bound_count` | The factor of the count form, Theorem 1(a), at $\phi\ge 1$ |
| | `Depth.Game.depth_bound_zero` | The sharper factor of the count form at $\phi=0$, which the table for the concrete node uses |
| | `Depth.Game.summary_factor` | The factor 2 of the summary form, which has $\phi=0$ and $\alpha=1/(2KD)$ |
| | `Depth.Game.depth_bound_prod` | The factor of the product form, Theorem 1(b) |
| | `Depth.average` | A bound for every fixed sequence of race trials holds on average |
| | `Depth.eta_ok` | The inequality that Lemma 8 needs for $`0<\eta\le 0.84`$ |
| `RaceErrorRecursion.lean` | `RaceRecursion.Game.needed_nodes`, `RaceRecursion.Game.path_error_bound_d` | Both factors at $\phi=0$, with the race trials as part of the game |
| | `RaceRecursion.race_own` | The counting step of Lemma 6(a): on one sequence of trials, at most $K$ races end with their own value |
| | `RaceRecursion.tight_spec` | An example with $K=1$ in which extraction always fails, although Ev has probability $1/(1+D\alpha)$ |
| `WaldRuns.lean` | `Wald.wald` | The sum in Lemma 6(c), for any finite number of trials. The theorem lets the trial that starts a race show up to `s` values, and Lemma 6 is the case `s = 1` |

The game in `PeelingError.lean` takes as a hypothesis, its field `det`, that a position fixes the positions and symbols below it. The oracle model, the decoders, the last step to the leaves, the bound on the probability of Ev and the running times are not formalized.

## The lower bound of Theorem 2

`RunCountFloor.lean` proves both bounds of Theorem 2, for deterministic adaptive extractors and any finite set of labels. Since the group is finite, that covers all labels. With leaks of $t$ bits and at most $`n<2^d`$ runs, an extractor guesses the hidden element of the group $G$ with probability at most $2^{(t+1)(2n-1)}/\vert G\vert$ (`RunCountFloor.leak_guess_bound`), or $2^{t(2n-1)}/\vert G\vert$ if the leaks are homomorphisms (`RunCountFloor.leak_guess_linear`). The first bound allows any bijections of $G$ as challenges, and the second takes automorphisms, as the page's game does.

## Instances

`Witness.lean` shows that these statements are not empty, and tests their definitions.

| Theorem | What it shows |
| --- | --- |
| `Witness.descent_instance` | A chain of three nodes meets the hypotheses of the count and product forms at $\phi=1$, `det` included. Extraction always fails, while Ev has probability $1-(1/5)^2$, so the factor on Ev is needed |
| `Witness.flat_instance`, `Witness.raced_instance` | A chain of four nodes at $\phi=0$, in each game. Extraction always fails, and Ev is only a false symbol at one light node, of probability $4/5$: a heavy node that is read and a node whose parent is missed do not count |
| `Witness.chain_instance` | A chain of any depth $D\ge 1$ at $\phi=0$, $K=1$ and $\alpha=y/D$, for any $`0<y<1`$, in which Ev has any positive probability $\varepsilon\le 1/2$. Extraction fails with probability $(1+y)\varepsilon$, and `depth_bound_zero` gives $\varepsilon/(1-y)$. `depth_bound_count` gives a larger factor there, or does not apply |
| `Witness.race_cases` | One sequence of trials on which $K=2$ races end with their own value, and a race that pays three trials |
| `Witness.four_runs_win` | Nesting always wins with $2^d$ runs at $d=2$, so Theorem 2 needs $`n<2^d`$ |
| `Witness.one_run_wins` | One run wins if a leak may be a whole group element |
