# Proof-carrying data at any depth in a low-degree oracle model

These files prove the classical core of [the page of this name](../../../notes/recursion/low-degree-oracle-pcd.md): the locator, the rank rule, the curve step, extraction at any depth and zero knowledge.

The oracle is a uniformly random linear map f from a space of functionals to a finite space Y, and `orc` matches such maps with tuples of polynomials. A hash is a value of f plus any fixed public offset, and the page takes the offset to be 0. The files say *coin* for a challenge, *call* for a query and *block* for a point of a cell, and their event P is the page's E0.

## The page's results

| On the page | In Lean |
|-|-|
| Bit planes | `pack_bij`, `pack_mem_iff`, `pack_base`, `pack_query`, `pack_weight` |
| Lemma 1(a), the locator | `locR_mono`, `locR_card` |
| Lemma 1(b) | `locIndiv`, `locTotal`, `locTriple` (three copies), `Locator.uniform` |
| Lemma 2, the rank rule | `RankRule.rank_rule0`, `RankRule.move` |
| Proposition 3: (H1), (H2) and the mask | `oneCurveIop`, `gate_iop_numbers`, `mask_bij` |
| Theorem 4, extraction | `Game.cell_pcd_extraction_full`, `PCDBlocks.strict` |
| The main clause of Theorem 4 (no refusal, no collision within a type, the unfolding) for Proposition 3's format | `ld_cell_pcd_extraction`, `tot_cell_pcd_extraction`, `ld_closed` |
| Theorem 5, zero knowledge | `SimDistance.zk_statement`, `SimDistance.zk_same` |
| Three steps in the proof of Theorem 6 | `PCDBlocks.modApp`, `Locator.relation`, `LRun.emulate` |
| Lemma 19, first bound, for a random function | `Names.name_binding` |
| The two curves of Theorem 27, in abstract form | `gate_rbr` |

## Extraction

`Game.cell_pcd_extraction_full` holds for any `Locator`, a structure that states Lemma 1(a, b), and any `IOPBlocks`, which states (H1) and (H2). (H3) is the condition `Closed`, and `ld_closed` derives it for a circuit that copies the keys, has each child's claim (Z, v) as a row and runs the verifier on its rows. The compiled scheme is `Shape.scheme`. It has typed slots, any number of formats, rounds that may draw no challenge if the IOP has no bad one there, and an index that is hashed or fixed in advance. `Shape.complete` shows that, when every round draws a challenge and the index is hashed, it accepts an honest proof for every f, provided that the IOP's verifier accepts the honest transcript under its challenges.

The adversary may be any function that maps the answers received so far to either a query or a simulator call. Each call specifies the format together with the slots, data and challenges of the cells to be programmed, including failed grinding tries. Two tries of one round must differ outside the slot that the simulator fills. The theorem assumes slack, in the form that the size bounds of Lemma 1(a) hold for T points under R and for u + 1 and u' points under R'. It also assumes that η bounds the probability of each digest given the challenge, the probability of each value of the nonce, and the density of each row. Then the probability that some clause of `Full` fails is at most T ε + T((T+1)/2 + u' + N(u+2)) η. The clauses are these: no refusal, the unfolding, the size of the DAG, the statement bound to a simulated node, and no collision within a type. The extractor `ext` uses only the table of determined points and the claimed challenges. Probabilities are taken under the lazy sampler (`Mach.lazy_M`), and when N = 0 they coincide with those for a uniform f (`Game.Pr_uniform`). `PCDBlocks.strict` handles a single claim, taken from the prover's queries, with no simulator and an extra error of η.

In `oneCurveIop` the rows fix full values, and the oracle-free IOP has no bad challenge in the two rounds of the curve.

## Zero knowledge

`zk_statement` compares the real prover and the simulator `simX` on N adaptively chosen requests (x, θ). The simulator receives only x. Each request must meet (H4) for every oracle that fits the answers so far, which on the page follows from the test that θ is good. The adversary makes at most t queries, and a prover at most q outside its m hash calls. Here η bounds the probability of each digest given the challenge and of each value of the nonce, and η' ≥ η is the page's η*, the bound on guessing a hidden point. For any output returned when programming is refused, the distance is at most N(ζ0 + ζ1 + (t + N(q + m))(η + γ η')). If every position has a distinct type, as in the setting on the page, then γ = 1, and setting T* = t + N(q + m) recovers the bound stated on the page. Its only assumption about the oracle is that the cube points are linearly independent. `zk_same` shows that real proofs for two traces of the same statement are within double that bound of each other.

## The other statements

`name_binding` has the bound t(t + l + 1) η.

`gate_rbr` treats a two-round curve step with lists, for every map whose components have total degree at most D. It bounds the bad challenges of each round, and shows that with accepted values and no bad challenge, every listed trace that fits has true rows. `Gate.std` and `Rows.std` meet its hypotheses, and `Rows.complete` shows that true rows fit. It has no pins, array layout or opening.

## Instances and broken schemes

| File | What it shows |
|-|-|
| `CurveInstance.lean` | The hypotheses of Theorem 4 hold together for Proposition 3's protocol with \|K\| = 2^128, m = 1312, D = 2048 and a = 8. A claim with a child is accepted for every f (`deep`, `has_child`), and all clauses hold except with probability 2^-25 for T = 2^80 and N = 2^40 (`extraction`). For any IOP with the prototype's ε, with u and u' at most 2^24 − 3, as in all four of its formats (`page_probes`), and with rows of density at most 2^-256, the bound is at most 1/2 for N ≤ 2^40 and T up to 53·2^121 (`page_level`), and points of 32 type bits and ten words fit (`ten_words`). |
| `SilentRounds.lean` | A toy with children at every depth up to d, no challenges and a fixed index. |
| `BrokenSchemes.lean` | Probes fixed only by their own round, a constant nonce and a constant digest each lose the game of Theorem 4 with probability 1 (`aim_wins`, `fix_wins`, `const_wins`). |
| `HidingInstance.lean` | The masked curve meets (H4) at the same oracle with ζ = 0 and 256-bit salts, when β avoids the interpolation points of the rows (`Curve.h4`), which gives T*/2^215 for N ≤ 2^40 (`Curve.page_level`). A prover that shows its secret and one that omits a salt are told apart (`leak_far`, `bare_far`). Grinding with a cap on each proof fits the hypotheses (`grind_hyp`). |
| `Instances.lean` | Over GF(2^128), with 25 groups of 112 rows, two accumulators and a mask, the premises of `gate_rbr` hold with a true trace that fits and a false one that does not (`gate_step`), and a first challenge can be bad (`bad_one`). A query moved past a programmed point meets the hypotheses of `RankRule.move` (`moved`). Against an adversary that asks for a simulated proof, a run of nonzero probability meets every clause of `Full` (`full`). For the toy of `SilentRounds.lean`, such a run also holds an accepted claim, which unfolds through its child (`toy_full`). |

## Limits

The oracle-free IOP, the wiring of (H3), and (H4) are hypotheses. The verifiers of the two instances with children read every committed word, so they are not succinct. The masked curve opens neither commitment, so it hides but is not sound, and no instance meets (H1) to (H4) at once.

Located points lie in K^m, and the verifier opens the statement and the claim (Z, v). The zero-knowledge statement has a single format and places fixed by the challenges. Every bound holds for each fixed value of the adversary's randomness. Running time is not modeled: Ext, the list decoders and S0 are arbitrary functions. So extraction gives knowledge only of what depends on f, and simulation says nothing where the statement fixes the trace.

`PivotOffsets.lean`, `GreedyMarginals.lean` and `InformationSets.lean` hold linear algebra that [the Lean for superposition queries](../../quantum-proofs/quantum-query-pcd) imports. [The Lean for registered escrow leaves](../registered-escrow-leaves) imports `RandomFunctionQueries.lean`.
