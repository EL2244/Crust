# Lean for the quantum reductions for a shielded ledger

These files go with [Quantum reductions for a shielded ledger without recursion](../../../notes/quantum-proofs/quantum-ledger-reductions.md) and its supplements, whose sections are numbered with an S. `engine/` proves the quantum bounds for abstract proofs. `ledger/` proves the ledger's lemmas and composes them with those bounds. The two folders [build separately](../../README.md).

In Lean's names and comments, a *form* is a transaction, *coins* are challenges, a *cut* of a hash is a truncation, a *seal* is a block proof, and the *names* that a transaction shows are nullifiers.

## engine

The model is the page's: a quantum program calls random functions, whose answers are kept in challenge cells and in compressed name cells. The results are inequalities for explicit operators, and lead from the real run to collapsing games and collision finders.

| On the page | Theorem | File |
| --- | --- | --- |
| Lemma 1 | `lookup_commutator_cell`, `comm_err` | `TwoOracleStatements` |
| Lemma 2 | `true_log`, `name_repeat` | `TwoOracleStatements` |
| Lemma 3 | `label_drift`; in the page's form, `flagDecomposition` | `SelectionStatements`; `FreeTimeStatements` |
| Lemma 4 | `bad_set_frames` | `SelectionStatements` |
| Lemma 5, for abstract readings | `reading_proof`, `history_lookups` | `TwoOracleStatements` |
| Theorem S | `sound_bound` | `TwoOracleStatements` |
| Lemmas 7 and 9 | `f1_entry_bound`, `chain_cover` | `SelectionStatements` |
| Lemmas 8, 10 and 11 | `offset_read_effect`, `estimation_cut`, `amp_tries_bound` | `AbstractBlockStatements` |
| Theorem Q | `main_bound`; `main_bound_lin` | `SelectionStatements`; `LinearAmpStatements` |
| Corollary Q′ | `charged_bound`; `charged_bound_lin`, `charged_bound_sum` | `SelectionStatements`; `LinearAmpStatements` |
| Theorem D | `decider_bound` | `DeciderStatements` |
| Lemma 16(c) | `key_grover_search` | `KeyStatements` |
| The finders of Theorem A2 | `finder_two_keys`, `finder_open_two`, `finder_open_run` | `FinderStatements` |
| The clock (S1) | `clock_main_bound` | `ClockStatements` |
| Queries in layers (S2) | `label_drift_layers` | `NameLayerStatements` |
| Collisions and gaps of a random function (S3) | `collision_bound`, `game_gap_bound`, `game_gap_bound_layers` | `UniformFunctionStatements` |
| The game with many sessions (S6) | `sessions_entry` | `LoggedRunStatements` |
| Theorem S4.6, with a key and without | `nest_theorem`, `nest_fixed` | `OneEnergyStatements` |
| Theorem S4.7, without the read | `clock_nest_F1`, `clock_nest_theorem` | `UnreadClockStatements` |
| A read at a later round (S14) | `late_bound_main`, `late_bound_flat` | `FlatScaffoldStatements` |
| Theorem K1 (S15) | `flat_key_bound` | `FlatKeyStatements` |

The hypotheses are the page's (RB), (CK′), (SY) and (W), the clauses of Check, and that the log and the flags of classical queries are true. `replay` shows that a run which ends in a classical replay has a true log. A layer of parallel queries has a single flag. The games whose gaps are assumed small are shown to be collapsing games (`programs`, `late_programs` and their analogues).

Selection, readings, Val, Brk, decoders and deciders are arbitrary functions for each key, and the hash is not related to its truncations. Time, memory, circuits and fixed code are not modeled, so a program's length is not bounded. The bounds for a random function are not applied to the engine's own games.

Our instances of the hypotheses are toys. For Theorem Q they are `main_instance`, `instance_lin` and, for any hashes and programs, `instance_any`; the first has two rounds, one column, injective hashes, no bad set and no false transaction. For Theorem S4.6 they are `nest_instance` and `nest_instance_named`. Six files in `QuantumEngine/` fix the sizes, so that no hypothesis is left open.

| File | Its toy runs meet the hypotheses of |
| --- | --- |
| `BinaryFieldInstances` | Theorems Q, D and S4.6 and the clock, over a field of $2^{112}$ elements, with names of 256 bits where a run has names |
| `MixedReadInstance` | `main_bound` over that field, with words read (`main_mixed`) |
| `KeyChargeInstances` | `reading_proof`, on a tree of four calls; `key_finder_bound`, `charged_bound` and `charged_bound_lin`, on a one-round proof with no witness |
| `FixedSizeInstances` | `charged_bound`, `charged_bound_sum`, `label_drift_layers`, and the two theorems for S4.7 used together |
| `SessionColumnInstances` | `instance_any`, and `sessions_entry` with two sessions |
| `DeepLayerInstances` | `game_gap_bound_layers`, with up to $2^{32}$ layers of two queries in the second stage |

In the last three files each bound is below 1. In `main_mixed` the prover holds a true and a false transaction in superposition. The true one is selected with probability 1/2 and the false one with probability $2^{-113}$, which `main_bound` bounds by $2^{-105}$.

The run under "ledger" below gives an instance with a bound for Corollary Q′. The run in [the Lean for set W](../quantum-ledger-reductions-set/) gives them for Theorems D and K1 and for both forms of the read at a later round. The second bound of `late_bound_main` has no instance.

## ledger

`QuantumLedger/` holds the classical lemmas, at the flat ledger's widths and in layouts of its own.

- `com_binds`: let a commitment be $f(r)+Tm$, for any function $f$ of at most $2^s$ seeds, an $n$-bit message $m$ and a Toeplitz matrix $T$ with at least $2s+n+g$ rows. It fails to bind for at most a fraction $2^{-g}$ of the matrices. `bind_fail_share` is Lemma 12: the fraction is at most $2^{-63}$ at the page's widths, for any hash, with one matrix for all four kinds of pin.
- `free_symbol` is Lemma 6.
- `invalid_col` and `charge_collides` are Lemmas 13 and 14. They turn a witness into a collision of the truncated hash, and only the second uses binding.
- `no_equal_cm_no_sup` and `no_double_spend` are the two parts of Lemma 15. In the second, a freeze implies a forgery or a repeat; `freeze_premise_met` meets its hypotheses and the premise of a freeze in a toy.
- `witness_key_valid` and `valid_key_witness` are Lemma 16(a) and (b). Lean has the rule that an unused second nullifier port is zero in the relation and in the validity of a key, where the page has it in Tie. `uncut_cases` is Lemma 17. A deposit and a spend under a toy hash and signer meet the hypotheses of Lemma 16 (`key_met`) and of the steps of Lemma 17 (`ctx_met`).
- `rows_iff_form`: the constraints hold for some assignment exactly when the relation has a witness whose unused fields are also in range. It works on words, for 1 to 16 inputs and for public fields in the ranges that the validator and the type fix (`Pub`). It assumes formats (`Gate.Fmt`): words add bitwise, the input of a nullifier's call is affine in its gated parts, and signatures are verified by FIPS 205 at the sizes of SLH-DSA-128f, over any hash functions. The page's widths meet these formats for any hash, once a dummy's call is padded with zeros to the length of a nullifier's (`RealWidths.fmt`). With a toy signer, `formats_met` gives a spend whose constraints have a solution and altered ports whose constraints have none. The result is not composed with the others.

`QuantumJoin/` composes these with the engine, first for abstract systems (`JoinedStatements`) and then for built ones (`BuiltSystemStatements`).

- `supply_bound_first` and `supply_bound_second` are the first two bounds of Theorem A1, and `win_bound_form` is the first bound of Theorem A2. Besides the engine's hypotheses on the block proof, the compiler, logs and flags, they assume correct circuits, the validator's rules, that labels are the chain's own, and bounds on the games and finders. The first two take the matrix of the pins to be uniform, read from one cell of the oracle. The second also assumes that the run names two inputs that show a double spend or an altered payment, if any two do.
- A built system has the history digest, chained messages, Merkle trees of columns, links, grinding bits and the validator's own tests, among which Lean counts (Tr), the tests of Approve and the ranges of named openings. Its history digest is one chain with a link for each transaction, and the transaction fixes the type. `wallet_fits` shows that any proof with (CK), compiled in this way, meets the engine's clauses. Given correct circuits, `pins_own_label` and `key_own_label` show that labels are the chain's own in accepted runs where the block proof's claim holds and its log agrees with the database.
- `supply_bound_first_sys` and `supply_bound_sys` are the first two bounds of Theorem A1 for the six-round proof at the base set's sizes, with any constraints of that shape and any grinding bits, for one hash. (SY) is proved (`six_symbol`), the matrix is uniform, and the two inputs are named by a choice function of the output. The third sumcheck domain may have up to 1,571 points, and the flat ledger's largest type has 1,081.
- The free parameters trade the round error against the time of Fill. With the base set's grinding bits the round error can be $1.2\cdot2^{-114}$ (`base_thresholds`), which suits the toy below, but on a full chain Fill is then so slow that the term of Find exceeds 1 even for an ideal hash.
- `supply_figure` takes the round error $1.01\cdot2^{-105}$ (`figure_thresholds`, `figure_cut`), at which the second bound is 0.142 plus the hash terms with their weights. This is for $N\le2^{38}$, $\epsilon=2^{-116}$, names of 256 bits, fewer than $2^{40}$ lookups at a place for a history and $2^{13}$ for a block proof, $2^{64}$ classical queries and proof rounds together, and for each oracle $2^{49}$ superposed queries and $2^{63}$ steps and queries in all. Honest work fits these budgets under the cap on tries of Section S18. Take ideal values, the load of Section 8, an attacker of $2^{49}$ steps in all, and the times of Section 4, doubled because Lean's Fill here is not centered. The sum [is](../../../code/quantum-proofs/quantum-ledger-reductions/readings/lean_choice.py) then 0.21 on hash bounds Y and M, 0.69 on M₂, and above 1 on R. At $2^{28}$ steps for each transaction it is above 1 on all four.
- `win_bound_sys` is the first bound of Theorem A2, for any wallet proof with (CK). `win_bound_flat` and `win_bound_read` are Theorem K3(a) for short keys, by Theorems K1 and K2. All three hold for note commitments of any width from 64 to 488 bits (`CmWidth`). [The Lean for set W](../quantum-ledger-reductions-set/) applies them to the seven-round proof.
- The five general theorems hold for any program and any hash. Their hypotheses are correct circuits, (RB) in compiled form for the claim that every body passes Check and Tie, a true log, the query budgets, the free parameters, bounds on the games and finders, and (SY°) for `win_bound_read`. With pins, that claim must also say that the reader of earlier ports agrees with the reader of bodies.
- `seal_built` compiles a block proof with the oracle-free (RB), and `pins_block` and `key_block` apply it once its claim gives the bodies. The shape is read under step 0, and the step at which a place under the messages is read may depend on it. In a toy block proof with any list of shapes, every shape reads one shared place, at a step that the shape names (`seal_instance`, `seal_shapes`).
- The games are collapsing games for the ledger's hash (`pins_programs`, `key_programs_flat`, `key_programs_read`). For `win_bound_sys`, the engine's `key_programs` says so for the games of Fill, in any instance that meets the engine's conditions and for its hash. Every program that makes one query a step, in superposition or not, and then runs a classical prover of two transactions meets a budget (`budget_met`).
- `a_bound` shows that all hypotheses with pins can hold, in a run that makes a deposit and spends its change after a quantum program. The prover tries one nonce, so the honest spend is accepted whenever the grinding bits are zero (`a_honest`), and always if there are none (`a_sure`). A bit, computed from the program's state and the first history digest, picks this spend or an altered one. If some digest always picks the altered spend, the attacker wins with positive probability (`a_wins`). With no queries before the prover's, the bound is $2^{-56}$, with the base set's grinding bits or none (`a_closed`). After any program of at most $2^{49}$ steps, the run satisfies the hypotheses of `supply_figure` (`a_figure`). The run is a toy: it has no block proof, its circuit is a truth table on four witness bits, its hash copies bits of its input, its signature scheme accepts 0, all gaps and collision probabilities are 0, and the quantum program affects only that bit.
- On this run, with no program before the prover, `PinRunInstances` lists the hypotheses of `supply_bound_first_sys` and `supply_bound_sys` as one closed statement (`hypotheses`). It also gives an accepted state whose log agrees with the database and whose two bodies pass (`pi`), and rows that meet the constraints on the spend's sound label (`rows`). With the honest spend, the run meets the hypotheses of `pins_block`, and both bodies pass Check (`bodies_closed`).

Parsers, the readers of bodies and of witnesses, and the key's encryption are arbitrary functions, so bounds on games and finders are plausible only when these are efficient and read the run alone. Challenges are uniform on their sets, with no draws by rejection. The ledger's model omits time, the clock, wider commitments with pins, the hits of Section S4, privacy, pruning and the statements for a hash without a key.
