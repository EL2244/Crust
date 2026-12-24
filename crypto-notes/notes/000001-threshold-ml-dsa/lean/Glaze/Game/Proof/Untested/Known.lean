import Glaze.Game.Proof.Untested.StrictPlan
import Glaze.Game.Proof.Premises.Rows
/-! # The key less the rest does not read the hidden piece -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Function Classical JointTest
open Finset hiding image

theorem readsNoPiece : ReadsNoPiece := by
  intro Γ Qa Qs P d U v row ⟨size, ls, mem, _⟩ e
  have crew : P.S \ U.1 = {P.i} := by rw [e, Probe.C, sdiff_erase_self mem]
  have key (d : Deal Γ.ρ) : real d.secret - realRest Γ d P.S P.i =
      -(Γ.test U 1).off ((Γ.test U 1).seen d) (⟨P.S, size, ls⟩, P.i) := by
    have := Prem.sums (U := U) row 1 d (⟨P.S, size, ls⟩, P.i)
    rw [crew, sum_singleton] at this
    rw [this, sub_add_cancel_left]
  rw [Probe.handed, Probe.handed, key, key]
  simp only [update_idem]

end Glaze.Game.Untested.Proof
