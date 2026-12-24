import Ml87.Glaze.Game.Proof.Untested.StrictPlan
import Ml87.Glaze.Game.Proof.Premises.Rows
-- A copy of `Glaze.Game.Proof.Untested.Known` at the constants of ML-DSA-87.
/-! # The key less the rest does not read the hidden piece, and it lies on the integers at `T = N` -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Function Classical JointTest
open Finset hiding image

theorem readsNoPiece : ReadsNoPiece := by
  intro Γ Qa Qs P d U v row ⟨size, ls, mem, _⟩ e
  have crew : P.S \ U.1 = {P.i} := by rw [e, Probe.C, sdiff_erase_self mem]
  let Γ' : Setting := { Γ with Δ := { Γ.Δ with size _ := Γ.ρ.size } }
  have key (d : Deal Γ.ρ) : real d.secret - realRest Γ d P.S P.i =
      -(Γ'.test U 1).off ((Γ'.test U 1).seen d) (⟨P.S, size, ls⟩, P.i) := by
    have : ∑ i ∈ P.S \ U.1, realRest Γ d P.S i = _ := Prem.sums (Γ := Γ') (U := U) (fun _ => row) 1 d (⟨P.S, size, ls⟩, P.i)
    rw [crew, sum_singleton] at this
    rw [this, sub_add_cancel_left]
  rw [Probe.handed, Probe.handed, key, key]
  simp only [update_idem]
theorem idleExact : IdleExact := by
  intro Γ P g s h ⟨d, held, e⟩
  refine ⟨d, held, fun k => ?_⟩
  have D : Γ.ρ.D = 1 := by simp [Row.D, Row.m, h]
  have whole : P.handed d k = ((d.secret.1 k - (Γ.Δ.rest d P.S P.i).1 k : ℤ) : ℝ) := by simp [Probe.handed, realRest, D, real]
  have e := e k
  rw [whole] at e ⊢
  have := abs_lt.1 (show |s k - (d.secret.1 k - (Γ.Δ.rest d P.S P.i).1 k)| < 1 by exact_mod_cast e)
  exact congrArg _ (by omega)

end Glaze.Game.Untested.Proof
