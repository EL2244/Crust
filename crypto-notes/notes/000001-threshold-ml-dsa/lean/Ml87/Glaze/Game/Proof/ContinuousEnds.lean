import Ml87.Glaze.Game.Statement.ContinuousEnds
import Ml87.Glaze.Game.Proof.Continuous
import Ml87.Glaze.Game.Proof.Closed
/-! # The layers of the dealt key, at continuous errors -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem poolToContinuous_of (h : Realizes) (h' : ToContinuous) : PoolToContinuous := fun Γ C n Qr U j A fit sub cnt e =>
  let ⟨a, b⟩ := h Γ C n Qr A fit.row fit.sized (Hybrid.few_of fit.row sub) cnt
  a.trans ((add_comm ..).trans_le (add_le_add_right (h' Γ n.realized C U j _ (Hybrid.realized_fits fit) sub b e) _))
theorem wholeToContinuous_of (hA : Argues) (h : PoolToContinuous) : WholeToContinuous :=
  Argument.whole_of (fun _ _ _ _ _ _ m c e => m _ (c e)) hA h
theorem endsLinked_of (ends : Ends) : EndsLinked := fun _ U B _ lt => (if_neg lt.ne).trans_le (grid_le ends U B)
theorem printedContinuous_of (h : Printed) (link : EndsLinked) : PrintedContinuous := fun Γ C n Qr U j A sp sub cnt cap lt =>
  (h Γ C n Qr U j A sp sub cnt cap).trans (add_le_add_right (mul_le_mul_of_nonneg_left (max_le_max_left _ (add_le_add_left (add_le_add_left
    (link Γ U _ sp.row lt) _) _)) (mul_nonneg (by positivity) (zero_le_one.trans sp.caps.counts.2.2.2.2.2))) _)
theorem All.continuous_of (h : All.Around) (hP : PrintedContinuous) : All.Continuous :=
  fun Γ P e oneKey d C R n Qr Φ r A m q row on sound few e0 e1 meets hB hA U j sp sub cap lt =>
    have a := h Γ P e oneKey d C R n Qr Φ r A m q row on sound few e0 e1 meets hB hA
    a.2 _ (hP Γ C n Qr U j _ sp sub a.1 cap lt)
theorem closedContinuous_of (hP : PrintedContinuous) : ClosedContinuous := by
  intro ρ h L Qa Qs q qM a s cap lt C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := written_specified h L a s cap
  exact (hP _ C _ Qr U j A sp sub cnt cap lt).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _)

end Glaze.Game
