import Glaze.Game.Proof.Generated.ShiftPlan
/-! # One shifted key, for each distribution of the deal -/
noncomputable section
namespace Glaze.Game.Generated.On
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {α : Type} (δ : PMF (Deal Γ.ρ))

section Layers
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO}
def lateOn (M : Model S) (C : Finset (Party Γ.ρ)) (start : Drawn Γ.ρ → Pair → (types Γ).Pub × (Party Γ.ρ → S.State) × S.Shared)
    (win : Goal S α) (pass : Deal Γ.ρ → Prop) (A : Shifter S α) : Prog O RO Prop := do
  let x ← sample (drawing δ)
  let (f, g) ← (A (early C x)).serve (shifting M C (start x)) none
  g.elim (pure False) fun g => do pure ((← win f g) ∧ pass x.2.1)
end Layers
variable (pass : Deal Γ.ρ → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)
def on₃ (A : Shifter (scheme₃ Γ) (Forgery (types Γ))) : ℝ := let M := model₃ Γ n.Qa n.Qs Qr
  (world₃ Γ).Pr (lateOn δ M C begun₃ (M.unapproved 0) pass A)
def on₂ (A : Shifter (scheme₂ Γ) (Forgery (types Γ))) : ℝ := let M := model₂ Γ n.Qa n.Qs Qr
  (world₂ Γ).Pr (lateOn δ M C begun₂ (M.unapproved 0) pass A)
def on₁ (A : Shifter (scheme Γ) (Forgery (types Γ))) : ℝ := let M := model Γ n.Qa n.Qs
  (world Γ).Pr (lateOn δ M C begun₁ (M.unapproved 0) pass A)
def onPlain (A : Shifter (scheme Γ) (Forgery (types Γ))) : ℝ :=
  (world Γ).Pr (lateOn δ (model Γ n.Qa n.Qs) C begun₁ plainWin pass A)
/-- The deals with their keys. -/
def keyedOn : PMF (Deal Γ.ρ × Pair) := δ.map fun d => (d, d.secret)

end Glaze.Game.Generated.On
