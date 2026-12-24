import Glaze.Committees.Statement.Circuit
import Glaze.Committees.Statement.Sessions
/-! # Glaze on committees: three signers under one test on the sum of three scores

The proof on paper is proofs/glaze-committees.md. These files state what is new in it beside Rime and Ogive. The core starts at the point at which pools and sessions are ideal, and two files
on pools and sessions stand apart from it.

Read first Ogive's Row, Three/Game (shares), Exact, Core, Three/Model, Three/Bound (ε_A, ε_cut, Λ_s), Integers, Grid, Circuit and CircuitViews in Ogive/Statement. Then:
- Test: the number E, window and range, Lemma 1, ε_E, shares, coded halves and masked counts (sections 1 to 3).
- Attempt: the law 𝒬, the conditions on a row, and Lemma 5.
- Core: the game on attempts, the reductions, and Games 5 and 7 to 12 of Table 1 with the end.
- Rows: Table 2, the samplers, Lemma 4 and the figures under Theorem 1.
- Circuit: the circuit of one pool, and parts of Lemma 2 (c) and (d) under an exact test.
- Sessions: Lemma 3 (a), the first clause of (c) but for extraction, and the order in (d), on a machine of states with ideal tags.
- Witness/Statement: the premises are met, the game can be played and won, and controls. Witness/Search: the search among challenges lies within the cap on calls.
A claim is proved only where Main.lean names it, or TOPS.txt for the witnesses.

*What is left out.* Theorem 1 itself is not stated. No claim leads from the protocol of section 3 to the core. So Games 1 to 4 and 6 are outside, with key generation, ε_once, ε_run, the factor
Q_g, ε_pool and ε₁, and so are the tosses, the real check and the MACs of Lemma 2, and the gates, tags and seals of Lemma 3 as bytes, beside Sessions and the steps Shares, Halves and Masks on plain values.
The core takes their results as its form: each attempt completes once, on coins that are new at its toss, with μ and the rest of the sum named before the images show, and hidden draws do not fail.
One party is corrupt and fixed at the start, the hash is a random oracle with classical calls, and the matrix is uniform and apart from its seed and the hash. All other pieces are named at one deal, before
the image of the hidden piece shows. Known nonces and counts are the true ones, and E is new at each completion. The values e and o never show in the game, to which Masks is not tied, and a release shows the sum alone.
The verdict of the key check never shows, and attempts also run on keys that fail it.
The step of Lemma 4 on masks of responses is outside, and only its price enters the figures. Corollaries, Rime's Corollary 1 among them, costs and rates are outside.
The integer program is any function with the error of section 2. The reductions draw from exact laws on real numbers, and only their calls of the hash are counted. No claim says how often an honest key
passes its check or an honest session signs. On Gaussian pieces MLWE is not the instance of ML-DSA-65.

*Beside proofs/glaze-committees.md.* The core shows whole images where the protocol shows cells. Ω is taken on exact scores with the factor 1.01, where that
file takes it on the streams and bounds the
rise by 1%. Q_h counts the calls of the caller of the core. Where 𝒬 aborts, the relay answers with no residue and goes on. The reductions make up to six calls
more than that file counts, for the final test. At the order 2^15 the proof of Lemma 4 takes
2.01 times 2^-92.43 for a value of Sample, which the printed terms cover. The proof of ε₃ counts picks in another way, so the figures 2^-197.9, 0.38 and 2^-280 of Lemma 7 are not stated. -/
