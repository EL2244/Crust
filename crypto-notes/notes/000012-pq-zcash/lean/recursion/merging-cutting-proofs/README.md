# Lean proofs for merging and cutting proofs

This folder accompanies [Merging and cutting proofs at any depth with no random oracle in any circuit](../../../notes/recursion/merging-cutting-proofs.md). It proves that page's extraction bound, for classical attackers and ideal oracles, and the soundness of one slot of its merge proof. The statements are collected in [`MainLines/Statements.lean`](MainLines/Statements.lean), and the model is in [`MainLines/Model.lean`](MainLines/Model.lean). The namespace `TapeTheorems.CompiledLine` holds the extractor, and `TapeTheorems.NodeRounds` the merge proof.

The folder imports modules from [the ledger theorem](../../systems/ledger-theorem-no-oracle) and [the polynomial-multiplier test](../../short-proofs/reed-solomon-polynomial-multipliers). [The Lean README](../../README.md) says how to build it.

## Extraction

The experiment is given as a finite tree of runs, with an infinite tape of reruns at each site, and a proof's first query holds its whole header. The hypotheses are (L), (N) with its field K of characteristic 2, (Wt), the work factors of three collision finders and the error κ of the final proof. The extractor, the finders and the hypothesis on them (`Work`) are defined in [`MainLines/Extractor.lean`](MainLines/Extractor.lean). Time is counted in draws, each of which costs T, and a draw with its point on a given line counts as one. Decoders and parsing have no cost model.

| Theorem | What it proves |
| --- | --- |
| `main_theorem_form` | Theorem 1: the probability of failure, and the mean numbers of draws for words and for witnesses |
| `simplest`, `simplest_time_closed` | The simplest case of Section 1: its error, and its draws when ℓ ≥ 1 and every leaf has v ≤ ℓ |
| `simplest_reader` | With that case's parameters and N ≥ 6, the constants of Lemma 4 (`reader_law`) have α ≤ 1/N, ζ ≤ 108N²/#K and n ≤ 12N(k₁+1)(k₂+1), for words of k₁ rows and k₂ columns. The fields `k1` and `k2` of `RP` are k₁ − 1 and k₂ − 1 |
| `no_integers` | The error with no declared integers, for the weight 1/(1 − αΔ) |
| `using_witnesses` | A joint bound on failure and on any event whose probability is at most the extractor's time, plus T, over a given work factor |
| `every_slot` | In a good run, every live slot of a fresh occurrence, in any object and under any cut, is a needed item with the same first query, type, header and content |
| `honest_model` | The extractor outputs a run of M, and the finders' weights are probabilities when N bounds the needed items |
| `trees`, `cut_keeps` | If the tops are accepted, every occurrence passes its local tests. A cut preserves the record and acceptance, for rules on headers and live slots |

With a compressing hash, some explanation exists for almost any run, so the content of Theorem 1 lies in how the extractor gets one. The statements in [`MainLines/Explained.lean`](MainLines/Explained.lean) fix this.

| Theorem | What it proves |
| --- | --- |
| `wins_explained`, `lost_le` | On success, the words and witnesses that the extractor outputs are an explanation in the sense of Definition 5, for all objects of the run. Failure covers every set of runs on which it cannot succeed |
| `word_read`, `words_time` | A word is the output of Read, which sees only whether a draw occupies the site, its point and its evaluation. T_N counts those draws |
| `opened_from`, `fill_paid` | An opened body is a top's or a slice of the parent's word. A witness is Dec on columns of bodies opened in probes, and T_L counts those probes |
| `dev_paid`, `col_paid` | The first two finders win only with a collision between the main run and a probe, and their time includes that probe |
| `two_ports` | In a run where the bodies of all tops pass their tests, an attacker that shows one first query with two ports in its tops defeats the extractor, and gives the third finder its collision |
| `fork_law` | At a site, the query passed its grinding with probability 2^(−b), and its link is uniform and independent of its challenge |

The theorem `toy` shows that all hypotheses hold together in an experiment that shows an object: a node over a fresh or simulated leaf, with injective hashes, over any finite field of characteristic 2. For this toy, [`toy_128`](MainLines/ToyAtSizes.lean) fixes a field of 2^128 elements, links of 256 bits, work factors 2^128 and five queries, where the bound is at most 2^(−115), and [`cut_node`](MainLines/CutInstances.lean) cuts the node's live slot and keeps the tree accepted. Types that meet (L), (N) and (Wt) at the page's parameters are in [`nesting`](nesting).

## The merge proof

| Theorem | What it proves |
| --- | --- |
| `node_one_slot_sound` | Theorem 2, the soundness of one slot, including round 1 |
| `node_complete` | Honest provers pass |
| `six_has_node`, `six_cov`, `six_has_leaf` | A type that runs the six rounds meets (N), or as a leaf (L), under the hypotheses below |
| `check_closure` | Theorem 3(i), in another layout: the word of every bit solution parses to strings that pass a hash-linear test, and passing strings extend to a solution |
| `check_encoding` | Theorem 3(ii): the node's checks, on messages read from symbols, are equivalent to a hash-linear test |

`six_has_node` and `six_has_leaf` take as hypotheses how the type reads its challenges and messages, and that bit solutions give valid words or witnesses. `check_closure` assumes that the gates hold the permutation and that the shape fits, and it concludes the test on symbols. The subfolder [`nesting`](nesting), which builds separately, joins these pieces. It defines a node that checks its own kind and the small leaf, proves that they meet (N) and (L), builds them on Keccak, and proves the figure of setting 1.

The decoder of `six_has_leaf` is defined by the axiom of choice, as some solution of a linear system on the given columns. The finders of `main_theorem_form` never read it, but a work factor given to `using_witnesses` must read it as an explicit solver.

The final proof, payments, the four-slot node, the formats of Part 6 of [the instance](../../../notes/recursion/merging-cutting-proofs-instance.md), long oracle answers and the figures of settings 2 to 6 are outside the model.
