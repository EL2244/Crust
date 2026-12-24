import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Glaze.Game.Quantum.Proof.Pool.Gains
import Glaze.Game.Quantum.At228.Quantum.Statement.Argument
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Fronts
import Glaze.Game.Quantum.At228.Proof.Argument.Counted
import Glaze.Game.Quantum.Proof.Whole.Solvers
/-! # The solvers around the adversary with both databases -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (eight_le)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (lowered poolReads)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Pool.Clerked
export Glaze.Game.Quantum.Pool.Clerked (caps_clerked passed run_realizer)
end Glaze.Game.At228.Quantum.Pool.Clerked
namespace Glaze.Game.At228.Quantum.Sessions.Paid
export Glaze.Game.Quantum.Sessions.Paid (profile_solver)
end Glaze.Game.At228.Quantum.Sessions.Paid
namespace Glaze.Game.At228.Quantum.Whole
export Glaze.Game.Quantum.Whole (circuit costs_messages flat_holding flat_realizer fund_solver profile_holding profile_realizer profile_solver run_holding run_realizer run_solver)
end Glaze.Game.At228.Quantum.Whole
noncomputable section
namespace Glaze.Game.At228.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum
open Sess (Costs moveWeight Weights row_sizes)
open Sessions.Paid Pool.Clerked

variable {Γ : Setting} (n : Numbers) (Qr : ℕ) (C : Finset (Party Γ.ρ))

variable (U : PieceSet Γ.ρ) (j : Party Γ.ρ) {J β Z : Type} {V : Z → Type} (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β)

theorem wholeSolvers : WholeSolvers := by
  intro Γ n Qr C U j Z V _ ν 𝒜 q d h M fit _ _ cnt J β pre last e he ℬ L all
  obtain ⟨hK, hN⟩ := row_sizes fit.row
  have c := Argument.Reduce.measuring_counts C n.Qa n.Qs Qr hN hK (At228.Argument.eight_le fit.row) cnt
  obtain ⟨I, f⟩ := fund_solver (lowered n M) C U j pre last fit.row he
  refine ⟨?_, circuit ℬ L (Pass.profile_comp (profile_holding _ passed) (Pass.profile_comp (profile_realizer n Qr C)
    (profile_solver (lowered n M) C U j pre last))) le_rfl (by norm_num) (caps_clerked hN c)
    ((flat_holding _ _ 1).comp ((flat_realizer n Qr C fit.row (2 ^ 18) 1).comp f)) (costs_messages C hN c _) ?_⟩
  · simp only [L]
    rw [composes, composes, run_holding, run_realizer, run_solver]; rfl
  · simp only [poolReads, lowered]; omega

end Glaze.Game.At228.Quantum.Whole
