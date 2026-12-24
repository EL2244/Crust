import Ml87.Glaze.Game.Statement
-- A copy of `Glaze.Game.Proof.Plan` at the constants of ML-DSA-87.
/-! # The parts of the proof over the ideal check -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- A valid signature under the dealt key, on a message that no run of an honest party approved for this key. -/
def plainWin : Goal (scheme Γ) (Forgery (types Γ)) := fun f g => do
  pure ((← accepts (world Γ).hash 75 g.log.pub.1.pk f.msg f.sig) ∧
    ∀ i run r, g.log.Started i run (.sign r) → r.share = holding g.log.pub.1 → r.msg ≠ f.msg)
/-- The keys that the core calls good. -/
def Good (Γ : Setting) (d : Deal Γ.ρ) (k : Key) : Prop :=
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2 ∧ Γ.Δ.pass d ∧ k.2 = d.secret
/-- The dealer's check, on a deal with its key. -/
def Passed (Γ : Setting) (d : Deal Γ.ρ × Pair) : Prop := Γ.Δ.pass d.1

/-- **Part F.** The parties of `U` outside `C` may be run by the adversary. -/
def Filled : Prop := Each fun Γ n C U _ A =>
  advantage n C A ≤ (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin (fill (model Γ n.Qa n.Qs) C A)
/-- **Part C.** The calls of the simulator of sessions around the filled adversary. -/
def Calling : Prop := Each fun Γ n C U _ A => ∀ j,
  (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A)).Calls n.calls n.moves
/-- **Part S.** Sessions reduce to the game on attempts. All errors of the hash are paid once. -/
def Sessions : Prop := Each fun Γ n C U j A =>
  let B := fill (model Γ n.Qa n.Qs) C A; let T := Γ.test U n.Z; let δ := given (keyed Γ.ρ) (Passed Γ)
  (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin B ≤
    3 * n.calls ^ 2 / 2 ^ 513 + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 + n.Qa * (Γ.ρ.m * n.long) +
    T.forgery n.counts δ (simulate U n.Z j n.Qa n.Qs B) +
    ∑ l ∈ U.1ᶜ, T.reaches n.counts δ (·.FailedAtPick) (simulate U n.Z l n.Qa n.Qs B)
/-- **Part M.** Glaze meets the premises of the core. -/
def Premises : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ), Γ.Fits n → (∀ t, Covers (ρ := Γ.row t) n.Z (Γ.heavy t)) →
  (Γ.test U n.Z).Meets (Good Γ) (n.figures Γ.ρ.m) ∧
  (∀ d k, Good Γ d k → ∀ A, ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal Numbers.es * inside x * φ w c) ∧
    mean (tossed Γ.ρ Γ.R) (fun ω => φ ((Γ.test U n.Z).twist A ω) c) ≤ .ofReal n.fail)
/-- **Part K.** Few matrices are bad, the rate of the check, and the form of the deal at `T = N`. -/
def Keys : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ), Γ.Fits n →
  spoilt (given (keyed Γ.ρ) (Passed Γ)) (Good Γ) ≤ 2⁻¹ ^ 290 ∧ ((keyed Γ.ρ).toOuterMeasure {d | Passed Γ d}).toReal * n.R = 1 ∧
  #U.1ᶜ = Γ.ρ.m ∧ (Γ.ρ.T = Γ.ρ.N → shownDeal U = do let o ← (shownDeal U).map (·.1); pure (o, (← gauss₂ Γ.ρ.width.1 Γ.ρ.width.2) + o.secret))

end Glaze.Game
