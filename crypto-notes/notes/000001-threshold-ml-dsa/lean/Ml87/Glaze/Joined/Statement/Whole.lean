import Ml87.Glaze.Joined.Statement.Extract
import Ml87.Glaze.Joined.Statement.Realize
import Ml87.Glaze.Joined.Statement.Figures
-- A copy of `Glaze.Joined.Statement.Whole` at the constants of ML-DSA-87.
/-! # The joined form: the layers from the board down, joined

`Boarded` joins lemma J2 of proofs/glaze-lean.md, the pool, the sessions over the check, the figures and the lattice ends. It speaks of the protocol over the
board with real trials and the session that deals at the pass, where the
network names links and shares. No party runs this game. The argument leads to the board (`ToBoard` in `Statement/Dealt`), and `Early` and `OnEngine.ToSession` lead to this session at their stated costs.

**End problems.** SelfTargetMSIS of ML-DSA-87, in the form with two calls of the hash, and MLWE at the deviations 1 and 0.663 if `T = N`, on a grid near them if
`T < N`, or on a grid near 0.7 and 0.45 for the narrower key. No such form of MLWE is the instance of ML-DSA-87, and the bounds do not reach category 5 (`Main`).
**Work.** The solver runs the adversary once. Its hash calls are counted, and its time is not. Beside the work of the honest parties it runs the pick loop for each attempt: about 213 runs of the steering in the mean, at
the cap 0.208 of proofs/glaze-joined.md on the share of admissible challenges, and up to `2²⁴ - 2`, each over `2¹⁴` offsets that no count sees. It draws
exactly, and the map to the grid ends in the mean only. Here it also evaluates free
functions of the setting (rules, heavy draws, cut and shape), so the advantages have content only where these are written code. `Closed` writes all but the cut. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real

/-- The premises on setting and figures: lines of the table, a rotation near Haar, a sound dealer, a sampler of heavy draws that serves up to `spill`, and the figures and caps of `Statement/Figures`. The
remainder `spill` is free, so the bounds have content only with a sampler such as that of `Statement/Heavy`. -/
structure Setting.Specified (Γ : Setting) (n : Numbers) : Prop where
  lines : Γ.OnLines
  rotation : Γ.R.NearHaar
  dealer : Γ.Sound n.R
  covers : Γ.Covered n.Z n.spill
  figures : n.Z = 1 + 0.305 / 2 ^ 72 ∧ n.tail = 2⁻¹ ^ 191 ∧ n.fail = 2⁻¹ ^ 161 ∧ n.rare = 2⁻¹ ^ 195 ∧ n.α = 5975 ∧ n.L = 2 ^ 24 - 2
  caps : n.Qa ≤ 2 ^ 72 ∧ n.Qs ≤ 2 ^ 64
/-- `Q_t`, a bound on the tests of shortness. -/
def Numbers.tests (n : Numbers) : ℕ := max (2 ^ 11) (9 * n.Qa)
variable {Γ : Setting} (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ)
/-- The key-only forger for an adversary over the board: ideal trials, the simulator of the pool, and that of the sessions. -/
def solver (A : Adversary (scheme₂ Γ realTest (late Γ)) (Forgery (types Γ))) : Deal Γ.ρ → Public → P (Bytes × Sig) :=
  forger n.realized C U j (realize idealTest C n.Qa n.Qs (recast A))
/-- The bound over the board, where `x` is the sum of the lattice advantages under the price of the step to the grid (`hardness`). -/
def Numbers.boarded (ρ : Row) (x : ℝ) : ℝ := let Q : ℝ := n.realized.calls
  trialLoss n.tests + trialFactor n.tests * (poolLoss n ρ + 9.1 * n.Qa / 2 ^ 161 + 2⁻¹ ^ 215 + Q ^ 2 / 2 ^ 508 + 46 * Q / 2 ^ 256 +
    2 ^ (0.52 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (Q + 2 ^ 114) ^ 2 / 2 ^ 513))
/-- **Unforgeability over the board.** The corrupt parties `C` lie in a set `U` of `T - 1` parties. The solver makes under `2³⁴ Qa` hash calls beside those of the run. -/
def Boarded : Prop := ∀ (Γ : Setting) (n : Numbers) C (U : PieceSet Γ.ρ) j (A : Adversary (scheme₂ Γ realTest (late Γ)) (Forgery (types Γ))),
  Γ.Specified n → C ⊆ U.1 → Counted₂ n A → n.realized.calls ≤ 2 ^ 180 → let B := solver n C U j A
  advantage₂ n C A ≤ n.boarded Γ.ρ (hardness U B) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.realized.calls + 2 ^ 34 * n.Qa)
/-- **A rotation near Haar is tame** at 13 bits, as the argument needs it. -/
def NearHaarTamed : Prop := ∀ R : Rotation, R.NearHaar → Tamed R

end Glaze.Game.Joined
