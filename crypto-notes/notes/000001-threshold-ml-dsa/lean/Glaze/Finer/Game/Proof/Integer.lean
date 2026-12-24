import Glaze.Finer.Game.Proof.IntegerLink
import Glaze.Finer.Game.Proof.Closed
-- A copy of `Glaze.Game.Proof.Integer` for cells of 11 bits and more signers.
/-! # The bounds at an integer secret -/
noncomputable section
namespace Glaze.Game.Integer
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem ends : EndsAtIntegers := fun Γ U B row lt => 
  gridStep_mono Γ.ρ (link _ row lt _ _ (uniform_le JointTest.ends U B))
theorem inPrint_mono (n : Numbers) (h : 0 ≤ n.R) (Qr : ℕ) {x y : ℝ} (le : x ≤ y) : n.inPrint Qr x ≤ n.inPrint Qr y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (max_le_max_left _ (add_le_add_left (add_le_add_left le _) _)) (by positivity)) _
theorem printed : PrintedInteger := fun Γ C n Qr U j A sp sub cnt cap lt =>
  (Whole.printed Γ C n Qr U j A sp sub cnt cap).trans
    (inPrint_mono n (zero_le_one.trans sp.caps.2.2.2.2.2.2) Qr (ends Γ U _ sp.row lt))
theorem closed : ClosedInteger := fun ρ h L Qa Qs q qM a s cap lt C Qr U j A sub cnt =>
  (Game.closed ρ h L Qa Qs q qM a s cap C Qr U j A sub cnt).1.trans
    (inPrint_mono _ (by show (0 : ℝ) ≤ 1.18; norm_num) Qr (ends (ρ.written L) U _ h lt))

end Glaze.Game.Integer
