import Glaze.Game.Quantum.At228.Statement.Fixed
import Common.Ladder.Statement.Interleave
import Glaze.Game.Proof.Fixed.Plan

/-! # Samplers in fixed point: the parts of the proof -/
namespace Glaze.Game.At228.Fixed
export Glaze.Game.Fixed (Over Slot kit starts)
end Glaze.Game.At228.Fixed
noncomputable section
namespace Glaze.Game.At228.Fixed
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory ProbabilityTheory Function Classical JointTest Real
open Finset hiding image
open scoped Matrix ENNReal
variable {ρ : Row} {R : Rotation}

/-! ## The game over independent units, one for each party and attempt -/
/-- All games with other draws are one program over units. -/
def Factors : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ), Γ.Δ.Sound n.R →
  ∃ env : Adversary (scheme₃ Γ) (Forgery (types Γ)) → Rho × Mat → Over (Slot Γ) Γ.R Prop,
    (∀ A a, Law.Calls starts (env A a) (n.Qa * honest C)) ∧ ∀ (D : Draws Γ.ρ Γ.R) A,
      (Draws.advantage D) C n Qr A = (mean (Common.unif (Rho × Mat)) fun a => (kit D a.2).odds Γ.ρ (env ((Draws.recast D) A) a)).toReal

end Glaze.Game.At228.Fixed
