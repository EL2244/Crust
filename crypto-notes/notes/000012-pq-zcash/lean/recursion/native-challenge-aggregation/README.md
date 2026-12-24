# Lean proofs for aggregation with native challenges

This folder proves the probability bound of Proposition 5 in [Aggregating hash-based proofs with challenges computed outside the circuit](../../../notes/recursion/native-challenge-aggregation.md), in an abstract model of runs and forks. That is the bound on the failure of the rewinding extractor, for any number of rounds and proofs, against a classical attacker. All names below are in the namespace `ChallengeRewinding`.

## The model

A `Model` is a finite weighted set of runs, with fork states. Rounds are numbered from 0, and `posns i` is the set of positions of message `i`. The model's hypotheses are that each challenge is fresh at its fork state, that the fork states of a proof are consistent with each other, that the verifier reads only opened positions, that a used proof opens at least one in each message, and that the three conditions of first-message round-by-round knowledge soundness hold. `fresh_of_coins` derives the first of these for independently drawn challenges. A useful sample is a run conditioned on being useful. The written proof builds the model from an oracle machine, and adds up the running times of the three algorithms.

## The theorem

`Model.extraction_prob'`, in `NativeChallenges/MerklePaths.lean`, assumes `4·K·|posns 0| ≤ N`, and `8(r−1)·K·|posns i| ≤ M i + 1` for every later round `i`. It bounds the probability that some loop of at most `N` samples ends without a witness by the sum of four terms:

- `4K` times the expected sum of the round errors over the fork states visited;
- `exp(−N/8)` times the expected number of used states;
- the probability that some loop stops on `Model.Coll`;
- 8 times `Model.late_pair_mass`, the probability that the page's finder B₂ sees `Model.Coll` in a later round.

The last two terms are not bounded here. `Model.coll_collision` says what they measure. If useful runs open one digest to their roots, and their positions by salted leaves and binary Merkle paths, then a table with `Model.Coll` holds more than `K` inputs with that digest, or a collision among the hash calls of two of its runs.

| Step of the written proof | In Lean |
|-|-|
| Claim 1: large tables saturate | `Model.fresh_sample_bound` |
| Claim 2: runs are rarely stale in every round | `Model.stale_tables_bound` |
| One step of the loop | `Model.one_step` |
| The loop at a strong state | `Model.tail`, `tail_num` |
| States with frequent later collisions are rarely used | `Model.rare_use_bound` |
| The bound before the sample counts are fixed | `Model.extraction_prob` |
| Lemma 2 for binary trees | `path_collision` |

The bound on the expected cost of collecting useful samples is `total_cost`, in [the shared folder](../../shared/rerun-probability/).

## Instances

`SpotCheck.model` meets all the hypotheses. It is a toy IOP of two rounds, whose verifier checks random positions of a string of any length, with a prover that commits to any string. At the length of the prototype's first message and a round error of 2^-130, the theorem bounds the failure by 2^-128 + exp(−102400) (`SpotCheck.bound_at_parameters`). The honest prover's proof is used in every run (`SpotCheck.always_used`).

Two cases show what the bound has to pay for. A prover whose string just fails to decode defeats the extractor with probability equal to the round error, whatever the number of samples (`SpotCheck.half_true`). And the extractor decodes only what its samples open (`Model.loop_wit`, `Model.look_cases`), so with too few samples it always fails on the honest prover (`SpotCheck.few_samples`).
