# Lean for the one-run lift

This folder proves [the one-run lift](../../../12-quantum-proofs.md#the-one-run-lift) of Chapter 12, with its forms for extractors and for oracles. The statements are in `LiftStatements.lean`. They use the definitions in `OneRun/Model.lean` and `OneRun/OracleModel.lean`, and the programs of Kraus operators from [logged-pcd-quantum-bound](../logged-pcd-quantum-bound/). Note 000001 proves the same step in a model of its own, as [the shadow lemma](../../../../000001-threshold-ml-dsa/proofs/quantum-lift.md#2-the-shadow). No theorem joins the two models.

## The model

A `Game` is a finite tree. At each node it draws from a law with finite support, or sends a message and branches on the reply, or ends with an outcome. The attacker's messages come from a finite set. A `Strategy` is any function from the conversation so far to the next message.

An `Attacker` has a finite-dimensional register and a classical memory, and starts in any mixed state, which is its advice. At each turn its memory and the message received select an instrument, whose outcome is the reply and the new memory. The run of a game against it is one program on the register, `play`.

A `Reduction` answers each message of its challenger by playing the next part of a game with the attacker. Joined with the challenger it is a game, `on`. Joined with the attacker it is an attacker, `around`, with the same register and one copy of the start. An assumption is a pair of events for challengers, and `adv` is the gap between their probabilities.

A proof by steps is a `Chain`. Its rules are the steps of the lemma, and their side conditions speak only of strategies. The bound that a chain builds is a sum of constants and multiples of the advantages of named attackers, such as `R.around 𝒜`. One more rule, `assume`, takes a gap for the attacker itself as a term, as for an extractor's error. Any two games are linked by that rule, so a chain says as much as its terms do.

An `OAttacker` also applies the unitary $|x,y\rangle\mapsto|x,y+h(x)\rangle$ or reads one point of $h$, and `Budget n t` says that it does so at most $t$ times in $n$ turns. Its start does not depend on $h$. With a table fixed it is an attacker, `fix h`. It is also an attacker, `shown`, against partners that name in each message the table that answers the queries of that turn. The game `drawn` draws a table and a game jointly, and names that table throughout.

Queries are the only cost in the model. That a reduction is fast is read off its definition. A `Reduction` between partners that name tables sees them whole, and one that names a table stands for an algorithm that evaluates it in superposition at each query. Reads are counted for an `OReduction`, which gives the attacker the challenger's oracle as it is.

## The lemma

| Name | Statement |
| --- | --- |
| `one_run_lift` | One random strategy, chosen from the attacker and $n$ alone, gives every game of at most $n$ turns the same joint distribution of conversation and outcome. Here the games' messages come from a finite set too |
| `linear_lift` | A linear inequality between probabilities that holds for every strategy holds for every attacker |
| `reduction_lift` | The chance of `R.around 𝒜` against the challenger is the chance of 𝒜 in the game `R.on C` |
| `chain_lift` | The bound of a chain holds for every attacker |
| `extractor_lift`, `extractor_lift_pair` | A chain for the game with witnesses beside the messages bounds the attacker, at the attacker joined with an extractor that leaves the run's distribution unchanged. The second form compares two games |
| `oracle_lift` | One random family of strategies, one for each table, serves every table and every game of at most $n$ turns, again with finitely many messages |
| `oracle_linear_lift` | With the table and the game drawn jointly, a linear inequality that holds for all strategies that know the table holds for the attacker |
| `oracle_joint`, `oracle_strategy` | A game that names the table is the mean of the games for each table, and a strategy that sees one table is a strategy for its game |
| `oracle_steps`, `oracle_reduce` | Conditions for each table give the statistical and linear rules for such games. A reduction that passes the queries on gives the rule for reductions, with the challenger's chance averaged over its tables |
| `oracle_reduction_lift` | A reduction that passes the queries on gives an attacker with the challenger's oracle, which makes the attacker's $t$ queries and the reduction's own $r$ |
| `few_points` | Zhandry's theorem: with $q$ queries and reads in all, two laws of the table that agree on any $2q$ points give the same distribution of outcomes |

## Instances

| Name | Statement |
| --- | --- |
| `total`, `turns_exist`, `turns_instance` | Probabilities add up to 1, every game has a bound on its turns, and a game of two turns is counted and recorded as such |
| `strategy_attacker` | Every strategy is an attacker with the same probabilities, so a bound for all attackers is a bound for all strategies |
| `qubit_turns` | A qubit measured twice in one basis gives one answer, and a measurement in the other basis between the two makes them agree with probability 1/2 |
| `memory_instance` | A reduction answers its challenger's second message from memory |
| `deutsch_instance`, `reads_instance`, `coin_instance` | Deutsch's algorithm finds $h(0)+h(1)$ with one query, and budgets count queries, reads and turns, but not coins |
| `extends_instance` | An attacker that sends witnesses extends itself without them |
| `near_instance` | A game that drops the message with probability $1/N$ is one step from a game that never does |
| `lock_bound`, `lock_128` | A bit is shown to whoever guesses a pseudorandom secret in $n$ tries. The bit is named with probability at most $1/2+n/N$ plus the reduction's advantage, and at most $1/2+2^{-64}$ for $2^{64}$ guesses at 128 uniform bits |
| `note_bound`, `note_open` | If one commitment is proved to hold two values, the extractor errs or its two witnesses collide. If the proofs are the checked contents, the extractor that copies them never errs |
| `guess_instance` | A reduction that forwards one of $n+1$ candidates at random loses the factor $n+1$ |
| `oracle_chain_instance` | Under any law of the table, a step for each table and a reduction bound a game by $1/N$ plus the chance of a collision in the oracle |
| `oracle_binding` | Two openings under the oracle give a collision in it, within the same budget |
| `planted_polynomial` | A reduction plants its challenge at one point, answers elsewhere by a uniform polynomial with $2t$ coefficients, and inverts a function exactly as often as an attacker with $t$ queries in one turn inverts it at the value of a uniform oracle there |

## Variants that fail

| Name | Statement |
| --- | --- |
| `independence_needed` | Every strategy names a uniform bit with probability 1/2, and a qubit that starts in the state of the bit always does |
| `linearity_needed` | The relation $p\le p^2$ holds for every strategy in a game without coins, and fails for a qubit |
| `each_table_needed` | Strategies that do not know the table name $h(0)+h(1)$ with probability 1/2, and one query always finds it |
| `counted_reads_fail` | After one classical read the probability is still 1/2, so a term that counts classical queries does not carry over |
| `extends_needed` | An extractor that measures the qubit in the other basis leaves one turn unchanged, and over two turns halves the chance that the answers agree |
| `two_points_needed` | One query tells apart two laws that agree on each point, so $2q$ cannot be $q$ |
| `lock_term_needed`, `note_terms_needed` | Each assumed advantage in the two instances is needed |
