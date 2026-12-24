import Glaze.Centred.Game.Statement
-- A copy of `Glaze.Game.Proof.Plan` for lists of rows, files and three widths.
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
  pure ((← accepts (world Γ).hash 55 g.log.pub.1.pk f.msg f.sig) ∧
    ∀ i run r, g.log.Started i run (.sign r) → r.share = holding g.log.pub.1 → r.msg ≠ f.msg)
/-- The keys that the core calls good. -/
def Good (Γ : Setting) (d : Deal Γ.ρ) (k : Key) : Prop :=
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 k.1.2 ∧ Γ.Δ.pass d ∧ k.2 = d.secret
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
/-- The simulator's draw of toss and `v`, with other heavy draws. -/
abbrev Setting.tiltedBy (Γ : Setting) (U : PieceSet Γ.ρ) (Z : ℝ)
    (heavy : ℕ → Finset (Party Γ.ρ) → (Party Γ.ρ → Option Entry) → Chal → ℕ → PMF ((Party Γ.ρ → Twist Γ.R) × ℤ)) (A : Team Γ)
    (e : Party Γ.ρ → Option Entry) (c : Chal) : PMF ((Party Γ.ρ → Twist Γ.R) × ℤ) :=
  tilted (ρ := Γ.row A.order.row) Z #(A.set \ U.1) (heavy A.order.row (A.set ∩ U.1) e c #(A.set \ U.1))
/-- **Part M.** Glaze meets the premises of the core, with heavy draws that cover the weights. -/
def Premises : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ) heavy, Γ.Fits n → (∀ t, Covers (ρ := Γ.row t) n.Z (heavy t)) →
  Test.Meets { Γ.test U n.Z with tilted := Γ.tiltedBy U n.Z heavy } (Good Γ) (n.figures Γ.ρ.m) ∧
  (∀ d k, Good Γ d k → ∀ A, ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal Numbers.es * inside x * φ w c) ∧
    mean (tossed Γ.ρ Γ.R) (fun ω => φ ((Γ.test U n.Z).twist A ω) c) ≤ .ofReal n.fail)
/-- **Part K.** Few matrices are bad, the rate of the check, and the number of parties that hold a piece. -/
def Keys : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ), Γ.Fits n →
  spoilt (given (keyed Γ.ρ) (Passed Γ)) (Good Γ) ≤ 2⁻¹ ^ 219 ∧ ((keyed Γ.ρ).toOuterMeasure {d | Passed Γ d}).toReal * n.R = 1 ∧
  #U.1ᶜ = Γ.ρ.m

end Glaze.Game
