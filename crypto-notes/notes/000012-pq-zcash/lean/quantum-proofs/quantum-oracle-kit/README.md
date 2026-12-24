# Lean for the oracle lemmas

This folder proves Lemmas K1 to K5, (U), (L), (C), (W), (F) and (F\*) of [the oracle lemmas](../../../notes/quantum-proofs/quantum-oracle-kit.md), with their constants and classical forms, together with S1, S2, S4, S5 and S7(iv). It also proves Lemma K3c of [the page on atomic runs](../../../notes/quantum-proofs/closing-atomic-runs.md). The statements are in `KitStatements.lean`, and the runs that pin the model in `KitInstances.lean`. Each names the files of definitions under it. Norms, tensor products and the compressed state come from [the depth bound's folder](../depth-bounded-quantum-soundness/README.md).

## The model

**Runs.** A run is the tree of histories (`Prog`). Each node holds a step (`Op`), and each entry that the step can append has its own subtree. A basis state consists of the counter, a finite memory and $n$ response registers. A unitary is controlled by the counter. In a round, the memory names an input or a dummy for each response register, so inputs and widths are in superposition. A refusal is an entry of the history. The run starts in a basis state, from which a unitary prepares any pure state. An open call is a round between two copies of a response register (`Prog.ask`).

**Oracles.** A node carries its branch of the state for every pair $(H,H')$. Rounds go to $H'$ on $\mathsf{Rel}$ and to $H$ elsewhere, and closed calls go to $H'$, so world L is the pair $(H,H)$. K1, K2 and K4 hold for any fixed $H'$, which covers world R and left-out cells. All values lie in one finite abelian group $Y$. A run that sees only a part $\pi_x(H(x))$ of each value is a run against $H$ with the same budget and depth (`widths`), and its database is that of the whole values. That run is quantum, so the classical forms are for one range. The hypotheses on views and on atomic runs are stated for the run against $H$.

**Histories.** Events and bad sets read a label, which the challenger sets. Depth, the number of uncoined Closes and the sum of the $p_r$ are bounded on every branch of the tree, and $T$ is the whole budget. A classical run is one whose unitaries permute the basis, and its randomness is drawn by steps of the tree.

**Keys.** In K3a and K5 the run depends on the tables $f_u$ in any way, and on the keys in no other way. This covers closed calls at $(k_u,m)$, and also an attacker that holds the tables. K3a is then a case of K1.

**Views.** A view lists the unitaries, rounds and copied messages with their entries, and $\mathsf{Rel}$ and $H'$ on $\mathsf{Rel}$ at each. `Hidden` and `Unguessed` are the two hypotheses on $e$ and $e'$, as ratios of probabilities in world R. The part $w$ is a function of the label and of $H'$.

**Atomic runs.** A run draws its randomness and then follows a tree of layers and calls (`Lay`). It ends where a layer would meet $\mathsf{Cl}$, and anything may follow. `Paid` bounds the sum of the $p_r$ and of the masses $P=\sum_{i\le j}\sqrt{p_ip_j}$ on each branch, so runs and coined Closes share one square root.

**Parties.** For S4, a predicate marks the attacker's rounds, each party numbers its own, and the budgets bound the mean number of inputs. Where K4c and K4d are mixed, the challenger's rounds have a fixed width and both counts are bounded on every branch that occurs.

**Links.** The links that an input names depend on the input alone, and the event may also read the label.

**Walks.** In (F\*), $G$ is any set of complete walks, which is the case of diagonal $P_\pi$. A walk reads only inputs, the values may have bits beyond the digest, and a digest may be named twice.

## The theorems

| Name | Statement |
| --- | --- |
| `k1`, `k1_hidden`, `k2` | K1 and K2, with $\min(D,T)$ for $D$ |
| `k3`, `k3_distance` | K3 for any schedule (S1), with $\min(D,T)$ |
| `k3_views` | $\sum\alpha_s\le Te$, $\beta_r\le Te'$, and $\beta_r=0$ before the first round |
| `k3a`, `k3a_rows`, `k3b`, `k3c`, `run_mass` | K3a, K3b and K3c |
| `k5` | K5, with $4T^2/m_0$ |
| `halting`, `halting_union`, `halting_ideal`, `halting_lowers` | S2, with the probability of a halt for that of $\mathsf{bad}$ |
| `k3_one_party`, `halting_party` | The first term $2\sqrt{D_AT_Ae}$, if only the attacker's rounds can meet $\mathsf{Cl}\setminus\mathsf{Rel}$ (`Misses`, asked of the halted run), with $e$ taken in the ideal run. There $l$ open calls meet $\mathsf{Cl}\setminus\mathsf{Rel}$ with probability at most $le$ |
| `compressed_run` | Compression leaves the run unchanged, and a step acts as $SOS$ |
| `k4a`, `k4b`, `k4c`, `k4d` | K4a to K4d. K4c holds at any depth and width (S5) |
| `k4e`, `k4e_part`, `read_out`, `call_logged` | K4e, also for calls that read part of a cell, and that an open call logs a pair of the oracle |
| `world_R` | The mean over $H'$ |
| `collision_in_database`, `collision_in_oracle` | $12DT^2p$ and $\frac83T^3p$, and, for a collision of $H$ itself in a run without closed calls, uncoined Closes or Releases (`Plain`), the same with $D+2$ and $4/\lvert Y\rvert$ more, where $T$ includes two queries to check it |
| `one_cell`, `few_cells`, `collisions` | (U), (L) and (C) |
| `links_defaults`, `full_openings`, `walks`, `squares` | (W), (F), (F\*) and their squares |
| `class_price`, `links_in_run`, `walks_in_run`, `walks_from_cells` | S7(iv), and K4d for events that follow links, or walks from roots in the label or in cells |
| `budgets`, `budgets_mixed`, `whole_block`, `k1_parties`, `k1_hidden_party`, `k2_parties` | S4 for K4d, for K4c beside K4d, and for K1 and K2 |
| `k1_classical`, `k3_classical`, `k3c_classical`, `k4c_classical`, `collision_in_list`, and the second parts of `k2` and `k3a` | The classical forms |
| `widths`, `widths_fit`, `widths_uniform`, `k2_widths` | Cells of different widths |

The lift and Zhandry's theorem in K6 are in [a folder of their own](../one-run-lift/README.md). S3, S6, the reduction after K1, opened keys in K3a, derived strings in K3b, the move of closed calls to the start of a run, the bound $\beta_r\le Te'$ for the list of queries, and the combination of K3 with K4 in one statement are argued on paper.

## Instances

| Name | Statement |
| --- | --- |
| `total`, `query_form`, `refused`, `deutsch_wins` | Probabilities add up to 1. What a round does, that it is refused beyond the budget, and that Deutsch's algorithm succeeds with one query |
| `classic_steps` | A run that permutes its registers between rounds is classical, and Deutsch's algorithm is not |
| `guess` | K2 is an equality without queries |
| `alpha_needed`, `beta_needed`, `coined_needed`, `legal_needed` | One query tells the worlds apart at a closed point, before an uncoined Close, and, with probability about $p$, before a coined one. A call at an open point does so with none |
| `release_serves`, `closed_again`, `resampling`, `early_counts`, `lists` | A Release removes the difference, and a second Close of a point costs nothing. Resampling shows at a point that was asked. What the counts and the list of queries give in these runs |
| `commitment`, `commitment_hides`, `late_close`, `salt_told` | The page's commitment meets the hypothesis on $e$ and hides its message. A salt drawn early meets the hypothesis on $e'$, and one that is shown has $\alpha=1$ |
| `two_layer_runs`, `two_layer_runs_classical`, `two_layer_runs_met` | $N$ runs of two layers cost $2\sqrt{3TN/\lvert Y\rvert}$, or $2TN/\lvert Y\rvert$ against a classical attacker, such as one that permutes its registers |
| `halting_pays`, `not_missed`, `halting_beside_attacker` | A bad step of probability $1/\lvert X\rvert$ costs that, and not its square root. A commitment, a round of the attacker and an open call at a point that it names meet the hypotheses of S2 together |
| `key_told`, `key_guessed` | A run that is told the key wins, and one that guesses has advantage about $1/\lvert K\rvert$ |
| `two_inputs_collide`, `asked_empty`, `empty_cell`, `eta_needed`, `eta_zero`, `collision_flips`, `collision_reads` | Queries fill the database, and one query leaves it empty with probability $1/\lvert Y\rvert$. The empty cell enters a set with probability equal to its density. What $\eta$ and the flip density are in the extreme cases. Collisions inside a component read only that component |
| `digest_bits`, `slots_Q`, `all_filled`, `chain_walk`, `ladder_links`, `lucky_links` | Digests, slots, and a hash chain as a walk and as links, with $m=m^*=1$. A lucky value for what an extractor reads below an entry, gaps included, is an event for (W) |
| `one_party`, `two_parties`, `round_then_call`, `collisions_two_parties` | Runs that meet the hypotheses of S4, with the bound at the page's budget for honest verifiers |
| `first_bits`, `cut_answer` | Values cut to their first bits |
| `keys_256`, `digests`, `digests_found`, `commitment_256`, `runs_256` | The page's figures for $2^{40}$ keys. The database holds a collision with probability at most $2^{-30}$ at PD and $2^{-62}$ at P1, and at PD the attacker outputs one with probability at most $2^{-30}$ |

## The proofs

They follow the page. One lemma on trees (`Prog.groups`) plays the part of (G). For the coined Closes, the potential $(x+3y)/(1-Tb)-3y$ takes the place of the integral in S1, where $x$ and $y$ are the squared norms of the error and the state at a node, and $b$ is what remains of the bound on $\sum p_r$.
