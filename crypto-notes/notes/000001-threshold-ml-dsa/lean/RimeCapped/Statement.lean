import RimeCapped.Statement.Continuous
import RimeCapped.Statement.Counts
import RimeCapped.Statement.Rows
import RimeCapped.Statement.Any.Continuous
/-! # Rime under two counts

In the first form all T parties sign, and up to T - 1 of them are corrupt. In the second (Any) any T of N sign. Each party rejects on its own share of the shift and leaks the rest within a ledger. It keeps two
counts for the life of the key: attempts that were opened, and responses. The specification is specs/rime-capped.md, and the proof on paper is
proofs/rime-capped.md.

The order of reading:
- Row: parameters, places, the shift, and the counts with the ledger.
- Laws: Gaussian rounding to two grids, and the samplers.
- Game: the party's steps, the oracles, the ideal key and the two wins.
- Core: the signer one attempt at a time, and the front that leads to it.
- Box: points, refinements and responses on vectors, with slots on one noisy copy of the piece.
- Simulator: the simulator, and the reductions to SelfTargetMSIS and MLWE.
- Constants, Lemmas, Bound: the premises, the five lemmas, the steps and Theorem 1 (Unforgeable). The dual sum is that of Common/Smoothing/Proof/Defs.
- Continuous: Theorem 1 from MLWE with continuous errors, on grid pieces.
- Rows: the eight rows of the specification meet the premises, for all sound tests, and the bound in numbers (Figures).
- Keygen: Theorem 1 and the static parts of Corollary 1 with Rime's key generation on messages (top theorems in Keygen/Main).
- Counts: both ways of keeping counts meet the premise.
- Any/Game, Core, Box, Simulator, Bound, Continuous, Rows: the same for any T of N (specs/rime-capped-any.md, proofs/rime-capped-any.md), with four lemmas.
  A claim is proved only where a file Main.lean names it.
- Witness/Claims, ControlClaims and Rows/Main, for the fixed set: the premises can be met, the game can be played and won, and controls fail without a rule.
  Their sure forms hold on a toy that misses the premise on draws, and Witness/NearClaims has forms that hold beside it, with no rate. Witness/Any does the same for any signer set.

*What is ideal.* Key generation is ideal, so the cost of Rime's Game 2, ε_run and the factor Q_g do not appear. For the fixed set and M > 1, Keygen/Claim
puts a key generation on messages in its place. The hashes are typed random oracles, and the samplers and the three tests enter by premises (Draws.Near and
Fit). No claim shows that the integer tests, counts and samplers of the two specifications meet these premises, or carries the bounds to bytes or to code.

*What the bound rests on.* On grid pieces it ends at MLWE with a rounded secret, the normal form of MLWE with continuous errors, and Continuous restates it
at the latter (A x + e against u + e) for the factor 1 + 2^-14. At the widths of the specified rows, 1.64 to 1.75 in the second part, this is an assumption of its own:
Ladder.RoundedSecret needs widths of 2 or more. The distinguisher is a formula in exact arithmetic. All reductions draw from exact laws. They also run the
row's tests and the party's samplers, and the front for the fixed set runs up to 64 key checks of its own. Calls of H are counted, and precision and work are not. The term for the key check keeps the bound above
(Z + 1) 2^-130, and with key generation and 2^24 runs proofs/rime-capped.md and proofs/rime-capped-any.md give under 2^-98 for the fixed set and under 2^-95 for
any signer set, where guesses of 32-byte
secrets join. SelfTargetMSIS has the form with two hash calls, and the step to the published form
(Ladder.OneOracle) adds about 2^-128 to its advantage at 2^128 calls.

*Beside proofs/rime-capped.md.* The solver of SelfTargetMSIS draws integers alone, since the proof goes back from the copy to the piece once the image is uniform. This adds
δ + 2 ε₃ to Y in the approval win. In the released win Y is δ + ε₃ + (Adv + ε₃) M/(M - 1), and the factors e₁ stand in Λ₀, which is 2^25 Q_a (e₁ - 1) + 2816 ·
2^-110. An unbalanced table costs 2^-250.

*What is not covered.* The win is read at one honest party (or one set of holders) that is fixed and never corrupted, so adaptive corruption is not stated,
and the sums of Corollary 1 stand in Keygen/Claim alone. The released win excuses each input whose flag was sent set, answered or not, and each further
signature at such an input. The case υ = (1, 1), M = 1, in which no shift is tested, the variants of section 6 with a basis or levers, quantum calls and rates of
success are left out. -/
