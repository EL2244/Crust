# Batching fast wallet proofs with no random oracle in the circuit

These files check steps of [the page of this name](../../../notes/recursion/light-wallet-batch-absorber.md), over finite fields and finite probability spaces. The models have no running times, no oracle and no hiding game. A collision appears as an event whose probability is a term of the bound. In the files a challenge is a *coin*. In names such as `ColumnLeafIOP` and `leafParams_eps1`, *leaf* stands for the wallet proof.

## Extraction (Section C)

`OneForkExtraction.lean`, namespace `OneForkExtraction`.

- `TwoM.extract_bound` and `TwoM.extract_bound_queries` are a form of the probability bound of Lemma 1. Their four terms are the round errors, the tail exp(−N/8) for each used fork point, the probability that the extractor stops on a collision, and a term for collisions in later rounds. Their number of samples N is the page's J, and the samples are drawn from the useful runs at no cost.
- They allow a digest to stand for up to K tuples of roots, and the page has K = 1. To fix a later message, read as one symbol, they attach at least 8(r − 1)K − 1 samples to its fork point, where the page's proof attaches one. In this form they are the probability bound of Theorem B of [the page on batching many wallets' proofs](../../../notes/recursion/cross-prover-batching.md).
- `TwoM.loop_wit`, `TwoM.loop_out` and `TwoM.loop_coll` say what the extractor returns: a witness, which is the decoder's output on the samples that it holds, or the report of a collision among them. By `TwoM.collision_terms`, the last two terms of the bound are zero if no runs collide.
- `Model.coll_is_collision` shows that the collision event gives K + 1 preimages of a digest, or two openings of one position to different symbols, all taken from the samples.

## The wallet proof (Section E)

`ColumnPolynomialFit.lean`, namespace `ColumnLeafSteps`.

- `column_test_count` is Lemma 6, and `count_tight` shows that one wrong point meets its count.
- `column_test_eps1` and `column_test_last` are the first and last errors of Lemma 7. `leafParams_eps1` and `leafParams_last` bound them at the parameters of Section G.
- `zk_view` shows that, whatever the cells are, every value of the opened columns and the top of U comes from exactly one choice of the low parts and the test rows. This is the bijection that makes those values uniform.

`ThreeRound.lean`, namespace `ThreeRoundLeaf`, joins the two files in a three-round model of the wallet proof, with ideal Merkle roots. In this model the challenges of the inner protocol and of the halvings are one coin. The second message carries a rule by which the prover answers them, and the error of this step, over all rules, is a hypothesis.

- `interactive` applies the extractor to every interactive prover. `interactive_params` evaluates the bound at the parameters of Section G, with no credit for grinding. It is at most 2^−119 if the error of the middle step is at most 110/2^128.
- `sound_params` draws the consequence for the verifier. It accepts with at most that probability unless some rows of degree at most 115 satisfy the relation and agree with the committed columns at more than 118 points.
- `messages_needed` shows why the rule is there. If the relation leaves a row of weight 1 free, as it does M₀, a test that reads no message and accepts every witness has error 1.

`WalletProof.lean` proves the hypothesis for Section E, from [the files on inversion gates](../../short-proofs/inversion-gates/).

- `Inner` is an inner protocol that ends in one linear claim on the cells, and `Inner.leaf` adds φ halvings over the slots, at an error of 2φ/|K|. The cells of a row are its coefficients of degrees 52 to 115.
- `gates` is the gate protocol as an inner protocol, with π∗ = M₀[0] + M₁[1], and `wallet` is the resulting proof. In its rules each message depends only on earlier challenges. By `wallet_masks`, the relation does not read the mask rows and M₀ has weight 1 in the folded row.
- `wallet_error` gives the error (72 + 2h)/2^128 for 32 copies and h ≤ 19 halvings in all. Section G has h = 17. `wallet_extract` and `wallet_sound` are the two bounds of 2^−119, and `wallet_complete` is completeness. They assume a good layout and a rule for step 4, as `gate_sound` does.
- In `Instances.lean`, `wallet_closed` meets these assumptions over GF(2^128), with 26 rows in 32 slots, 640 gates that invert whole cells, shared by the 32 copies, and the rule with 128 terms (h = 19). With no grinding or predicate on the shape, and under any masks, the rows whose cells are all 1 are always accepted and the zero rows with probability at most 2^−119. No single rule serves all valid rows.

## Steps of the block proof (Section D)

These are also in `ColumnPolynomialFit.lean`. `conv_claim_sound` is the error of part (d) of Lemma 2, and `conv_claim_coeff`, `conv_claim_deg` and `conv_claim_complete` show that the true polynomial passes its checks and makes the new claim true. `copy_round` is the error of part (b), for any quadratic in the place of the true polynomial. `rows_monomials` is the random combination of constraints, and `table_lookup` is the shared pass over the table.

## The lower bound (Section F)

`UniformStrata.lean`, namespace `LeafLowerBound`. In this file a *leaf* is a value that can be opened, as in Section F, and a *stratum* fixes how many seeded and how many hashed leaves are opened.

- `claim_forgery_any` and `claim_forgery` are parts (a) and (b) of Theorem 8, for the cheating prover of its proof. `priv_iff` shows that their privacy condition is (h4).
- `rs_tight` and `rs_strata` show that Reed–Solomon rows with uniform weights meet the hypotheses, with η = 1/|K|. By `rs_tight`, for rows of degree below t + k every prover then passes a false claim with probability at most C(t + k − 1, t)/C(N, t), so part (a) is tight up to the factor 1 − η.
- In `Instances.lean`, `any_closed` and `strata_closed` fix the field GF(2^128) and sizes from Sections G and F. In `strata_closed` a false claim passes with probability at most 2^−119.
- `attain` is a count for Reed–Solomon rows: if at least as many leaves are opened as there are seeded ones, then, with η = 0 in the bound, two distinct rows of degree below t + k, where t is the number opened, agree on a uniform opened set of the stratum with at most the probability in part (b).
- `least_n` checks the least numbers of leaves for 128 bits.
- `fold_test_count` and `seeded_last_count` are the two counts of Lemma 9, the first for a Toeplitz matrix.
