# Lean for the quantum indifferentiability of the sponge

This folder proves Theorems 1, 4 and 25, Corollary 2 and the advantage bound of Corollary 23 in [the page on quantum indifferentiability](../../../notes/quantum-proofs/sponge-quantum-indifferentiability.md), with their constants. The statements are collected in `SpongeIndiffStatements.lean` and `ChainIndiffStatements.lean`. The two worlds and the simulator are defined in `Model.lean` and `Plan.lean`, under `Indifferentiability/` and under `Chains/`. The proofs import modules from the folders listed for this one in [builds.txt](../../builds.txt).

## The model

A distinguisher has finite registers and starts in a pure state. A general distinguisher is a `Plan`: a finite tree. At each step it either makes a query or applies any Kraus operators to the registers and branches on the outcome. A plan can therefore mix, measure, and base both the kind of its next query and the length $k$ of a construction query on what it has seen. The cost of a plan is the cost of its most expensive run. A `Dist` is the plan that makes a fixed sequence of queries, each followed by a unitary.

The control bit, the direction, the point, the string and the set $\Sigma$ are read from the work register, in superposition. A construction query with empty $\Sigma$ does nothing, which takes the place of its control bit. A step whose kind is chosen in superposition is therefore two queries, at cost $2k$. Strings list their blocks last first.

One function, `world`, executes a plan in both worlds. It sends primitive queries to an oracle that acts on the output register and its own memory, and sees only the address of the query. Construction queries leave that memory alone. The final state is the density matrix of the registers, averaged over $\pi$ or $F$, with the memory traced out. `Close` says that two such states have purifications within a given Euclidean distance.

The simulator `sim` is the one of Section 5. It is the product `ask * (cmp * read * cmp) * ask`, and $F$ occurs only in `ask`, which adds one value of $F$ to the register for $\rho$. Every compression is `swp par`, where `par` names the state with one entry erased. Ties are broken by a fixed enumeration of each finite type. A chain is a finite set of strings with the three conditions of Section 8, and a value is a pair of outer and inner bits. Its distinguishers have the same form, with a control bit on construction queries. The theorems count queries. Remark 3, the removal of the cap and the running time of Section 5 are argued on paper.

## The theorems

| Name | Statement |
| --- | --- |
| `sponge_simulator` | There are tables, and unitaries that do not depend on $F$, such that the simulator that asks $F$, applies the unitary and asks again meets the three statements below against every plan |
| `sponge_indifferentiable` | Theorem 1 for a `Dist`, with 22 and 9, and with 12 from cost $2^{10}$, for $c\ge 1$ and every rate and cap |
| `sponge_probabilities` | Corollary 2, both bounds |
| `sponge_by_size` | Corollary 23: advantage at most $90\,t^{3/2}2^{-c/2}$ at size $t$ or cost $2t$ |
| `records` | Theorem 4, for a list of queries and unitaries. A query acts on the registers by any injective map that is chosen by the answer and keeps the address, which covers ordinary and marked queries |
| `simulator_form` | `sim` has the form in `sponge_simulator`, where it is the witness. It is unitary, returns $\rho$ to 0 and adds at most one entry |
| `chain_indifferentiable`, `chain_probabilities` | Theorem 25, with 22, for construction queries of any width, and the two bounds of Corollary 2 for it |
| `chain_simulator`, `chain_simulator_form` | The same against every plan, for a simulator that applies a unitary and asks $F$ once. The simulator of Section 8 has that form, and adds at most one entry |

## Instances and variants that fail

| Name | Statement |
| --- | --- |
| `fips_instance` | The sponge of FIPS 202 reads $F_{\pi}$ at the strings $\text{pad}(N)\,0^{rj}$, which are distinct. That sponge is the one of [the collapsing bound](../sponge-collapsing-bound/README.md), over the definition in note 000014 |
| `shake256_bound` | At rate 1088 and capacity 512, the bound with 12 is below 0.76 at cost $2^{168}$ and below $2^{-60}$ at cost $2^{128}$, where the bound with 22 is below $2^{-59}$. At cost 4, the term in $N$ alone is below the advantage of `capacity_needed` |
| `game_form`, `cost_form`, `two_block_query`, `inverse_returns`, `worlds_normalised`, `reflection_form` | That every list of queries and unitaries is a distinguisher, what a query costs and does, that both final states have trace 1, and what `swp` does |
| `plan_form`, `query_form`, `records_form`, `basics_form` | What plans, queries, both worlds and the compressed oracle do, on basis states and in Mathlib's terms, and that a `Dist` is a plan |
| `blind_simulator_fails` | Two queries tell the sponge from any simulator that never asks $F$, with advantage $1-2^{-r}$ |
| `capacity_needed` | With a cap of two blocks or more, cost 4 reaches advantage $2^{-c}-2^{-r}$ against every simulator |
| `merkle_damgard` | Merkle–Damgård hashing on a finite prefix-free set of messages is a chain, and its hash is the usual iteration |
| `blake2b_chain` | The well-formed calls of [the BLAKE2b chain](../../../notes/quantum-proofs/chained-blake2b-oracles.md) form a chain, with $n=512$ and $c=320$ |
| `chain_form`, `chain_game_form`, `chain_query_form`, `chain_cost_form`, `chain_numbers` | What a chain and its distinguishers are, and what queries do and cost. At $c=320$ the bound is below $2^{-35}$ at cost $2^{80}$ |
| `chain_blind_simulator_fails`, `chain_capacity_needed` | A simulator that never asks $F$ fails on an input of one block. On two messages of Merkle–Damgård, cost 6 reaches advantage $2^{-c}-2^{-n}$ against every simulator |

`SpongeBrokenVariants.lean` tests the statement itself on broken objects. `Passes`, the advantage bound of `sponge_simulator` with the construction, the cost and the bound left open, admits any unitary simulator, with any access to $F$.

| Name | Statement |
| --- | --- |
| `sponge_passes` | The sponge passes with the bound of Theorem 1 |
| `collision_fails` | A construction that always gives two strings the same hash fails every bound below $1-2^{-r}$ at the cost of those two queries |
| `once_fails`, `forget_fails`, `early_fails` | So do three variants, at cost 6: one adds up the blocks and permutes once, one starts afresh at each block, and one does not absorb the last block |
| `flat_cost_fails` | The sponge fails at cost 2 if a construction query costs 1 at any length and the cap is above $(2^{r+c})!$ |
| `capacity_term_fails` | The sponge fails every bound below $2^{-c}-2^{-r}$ at cost 4 |
| `inverse_query_fails` | At $c=0$ and $r>0$, outside the range of Theorem 1, an inverse query and a construction query reach advantage $1/4$, even with a cap of one block |
| `shake256_variants` | At rate 1088 and capacity 512, the sponge passes, and the three variants and the bound without its capacity term fail, as does the flat cost for caps above $(2^{1600})!$ |

## The proof

The Lean proof follows Section 6 with four simplifications, and reaches the same constants.

- The intermediate oracle acts on records. In both directions, a new pair avoids every inner part that occurs in the record, so no test for rooted points is needed.
- A lookup that finds an empty cell on the tree removes the state, in place of leaving a flag unset. The intermediate operators are then contractions.
- In a construction query, the second compression of step 1 and the first of step 4 are dropped, in place of the projectors $\Pi^{(i)}$.
- The term in $N$ uses Lemma 3(a) of [the collapsing bound](../../../notes/quantum-proofs/sponge-collapsing-bound.md), whose error of order $\sqrt{t/N}$ for each query is enough. Theorem 4 is proved separately, from a sharper form of that lemma.

Each error is bounded in proportion to the length of the vector that it acts on. The branches of a plan share out the squares of these lengths, so the errors add up as they do for a list of queries.

The proof of Theorem 25, in `Chains/`, makes the same changes to its intermediate oracle, its lookups and its construction queries.

| Name | Statement |
| --- | --- |
| `leaving_out`, `moving_few` | Lemmas 10 and 11, for uniform superpositions, as upper bounds |
| `trees_distinct` | From Lemma 17, that $T$ and each $T_w$ are isometries on records |
| `primitive_query` | Proposition 20 for this intermediate oracle, with $6\sqrt{2}\,\theta\sqrt{t+1}+3\theta+3\sqrt{\zeta}$ and $\zeta=(2t+1)\theta^2\le 1/2$ |
