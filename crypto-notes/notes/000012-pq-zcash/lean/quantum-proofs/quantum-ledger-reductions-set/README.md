# Set W in Lean

These files go with [the supplement on set W](../../../notes/quantum-proofs/quantum-ledger-reductions-set.md). `SevenRoundProof/` proves the soundness and zero knowledge of the interactive oracle proof of Section S14. `SetW/` compiles that proof into the ledger and proves Theorem E(a), given the block proof. They build on the Lean for [the six-round proof](../../systems/flat-ledger-theorems/), [the polynomial-multiplier test](../../short-proofs/reed-solomon-polynomial-multipliers/) and [the reductions](../quantum-ledger-reductions/).

## The seven-round proof

The protocol is defined in `SevenRoundProof.lean`, and the theorems are stated in `SevenRoundStatements.lean`. The structure `Sev` holds the parameters and the conditions on A. It allows a Lagrange basis, or any basis with A ≥ k + 3m. Its set `J` is the set 𝓘 of the text. Rounds count from zero, so ε₁ is `ε 0`, and each round draws every kind of challenge but reads only its own.

| Theorem | What it says |
|---|---|
| `genstep` | Except with probability ε₁, any A columns that fit some g of degree below k + m are fractions with a common denominator. |
| `seven_round_soundness` | Column knowledge, (CK), as in Theorem S14.1. |
| `decoder_fixed` | The decoder outputs the rows of the fractions on the known columns that fit, whichever fractions are taken, or 0 if there are none or fewer than A columns fit. |
| `errors` | The errors of the later rounds are those of Theorem S14.1. |
| `seven_round_zero_knowledge` | Given a witness and the layout of the masks (`Par.Hid`), the proof is complete, and for all challenges the honest view is uniform on the accepted views. |
| `accept_iff` | Those views are exactly the ones that the verifier accepts. |
| `fraction_symbol_identity` | For any B-linear map L on fractions: on a good transcript that is accepted with probability above the last error, the decoder outputs the rows of φ, and L(z/m_θ) is the sum of aᵢL(φᵢ) over `J`, plus a term that does not depend on a. |
| `at_size` | Set W's parameters meet all the hypotheses, for any set `J` and any constraints whose witness fills at most 2¹⁵ − 22 polynomials. Monomials in three, four and five variables serve 2¹¹, 2¹³ and 2¹⁵ polynomials. Every error is below 2⁻¹⁰⁹, for a third sumcheck domain of up to 1,571 points. |

The model is the interactive protocol with uniform challenges. It has no running times: the decoder is defined by its output, and the accepted views are not shown to be easy to sample. Tapes, nonces, byte formats and the order in which the honest prover computes its messages are not modeled.

## Theorem E(a)

The theorems are stated in `SetWStatements.lean`. A `System` is the ledger with the key, with any family of constraints at W's sizes, monomials of degree at most 37 for each type, note commitments of any width from 64 to 488 bits (W has 480), digests of 59 bytes, paths of 11 links and up to 32 grinding bits in each round. An `Attack` is any quantum program, with a parser of its output, a block proof and a reader of bodies.

| Theorem | What it says |
|---|---|
| `wallet_proof_fits` | The compiled proof meets every clause of the engine's model, with W's errors, that of round 5 taken for a third domain of 1,571 points. After W's grinding bits, 18 in six rounds and 20 in the last, each is at most 0.52 · 2⁻¹³⁰. |
| `types_of_every_age` | One family can hold types of 21, 45 and 270 blocks of rows. These are the sizes for two inputs at K = 256 and K = 1,022, and for the largest type. Each has cells where the layout places the key. |
| `symbol_round_six` | Lemma S14.2: with the key in 16 polynomials, the proof meets (SY°), for the map L of the text. |
| `safety`, `safety_read` | Theorem E(a), in the searched and the read variant, with the terms of Section S13. A step of the page is two steps here. |
| `wins_iff`, `games_valid`, `games_valid_read` | The event is Sup, Dbl or Dev. The assumed gaps are those of collapsing games for the hash and its first 59 bytes, and Find succeeds on a collision of the hash. |
| `choice_exists`, `choice_exists_read` | The two choices of free parameters in Section S13, with x = 2¹¹⁶ and x = 2¹¹⁷, meet their conditions. |
| `safety_figure`, `safety_read_figure` | At these choices and W's grinding bits, the bound is 0.36 or 0.3, plus the hash terms with their weights. This is for N = 2³⁸, ϵ = 2⁻¹³⁴, names of 256 bits, 2¹³ lookups at a place, 2⁷⁸ classical queries and proof rounds together, and for each oracle 2⁶³ superposed queries and 2⁷⁰ steps and queries in all. |

The theorems assume correct circuits, the block proof's soundness, a true log, the query budgets, the conditions on the free parameters (`Energy`, and `Extra` for the read), the key's layout for the read, and bounds on the entry games, Fill, Find and the finders of Lev. The block proof is used in compiled form: except on bad sets of density ϵ, if a run is accepted and its log agrees with the database, its bodies pass Check and Tie. The event counts runs that also meet (Tr), whose approvals pass the tests of Approve and whose named openings are in range.

The theorems are for one hash. The parsers, the reader of bodies and the map from rows to witnesses are arbitrary functions, so bounds on the hash terms are plausible only when these are efficient. The history digest is one chain with a link for each transaction. Notes and transactions follow the formats of the flat ledger's Lean, with short keys and without W's memos. W's block proof (Section S16), types for ML-DSA, the real circuits, Theorem E(b), times and the sizes of the hash terms are not formalized.

One run meets all the hypotheses, in both variants and for Theorem A2 (`toy_bound`, `toy_bound_read`, `toy_bound_nested`), and those of the two figures (`toy_at_size`, `toy_figure`). After any quantum program that makes at most one query to each oracle in a step, a prover deposits and spends its change using the full-size seven-round proof and 60-byte commitments (`toy_width`). It tries no second nonce, so the approved spend is accepted whenever the grinding bits are zero (`toy_honest`), which at W's bits is rare. A bit, computed from the program's state and the first history digest, may pick instead a spend whose fee exceeds its cap and the pool. If some digest always picks it, it is accepted with positive probability (`toy_wins`), at most 2⁻⁷² with no earlier queries (`toy_closed`).

With no grinding bits the approved run is always accepted (`toy_sure`), and the bound stays near 2⁻⁴² for few queries and names of 256 bits (`toy_bound_plain`). If, in addition, the circuits do not test the statement, the other hypotheses of the read variant still hold, and a prover whose bit always picks the second spend always wins (`circuits_needed`, `toy_broken`; `circuits_needed_closed` for one program).

The run is a toy. The validator checks the bodies itself, or also lets them pass when one challenge is zero (`toy_bound_block`, a block proof with error 2⁻²⁵⁶ that reads nothing from the database). Each circuit fixes one key and tests one bit of the statement (`key_rows`). The hash copies bits of its input, the signature scheme accepts 0, and all hash terms are 0.

With all sizes fixed, the same toy gives these closed statements.

- `toy_figure_closed` lists the hypotheses of both variants and both figures, at N = 2³⁸, for one two-bit program of 2⁶³ superposed steps and the toy block proof. `hypotheses`, in `KeyRunInstances.lean`, lists them with no program before the prover and no block proof.
- That file also gives an accepted state whose log agrees with the database and whose two bodies pass (`pi`), and rows that meet the constraints on the spend's sound label (`rows`).
- With the approved spend, the run meets the hypotheses of `key_block`, and both bodies pass Check (`bodies_closed`).
- `NestedLateInstances.lean` lowers the 2⁻⁷² above to 2⁻¹²⁰ by Theorem A2 (`nested_closed`). For the read in round 6, it meets the hypotheses of `late_programs` and of the first bound of `late_bound_main`. The approved spend has a valid word and the other has none (`read_words`). A label with no valid word occurs with probability at most 2⁻⁶⁰ (`main_read_bound`); no lower bound is proved.
