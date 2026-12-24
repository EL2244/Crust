import Glaze.Game.Quantum.At228.Statement.Closed
import Glaze.Game.Quantum.At228.All.Main
import Glaze.Game.Heavy.Main
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.At228.Whole.Main
import Glaze.Game.Witness.Specified
import Glaze.Game.Proof.Closed
/-! # The bound with all choices made -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Fixed)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem inPrint_rate (n : Numbers) {r : ℝ} (h : r ≤ n.R) (Qr : ℕ) (x : ℝ) : Numbers.inPrint { n with R := r } Qr x ≤ Numbers.inPrint n Qr x :=
  add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (le_max_of_le_left (by positivity))) _
theorem inPrint_nonneg (n : Numbers) (h : 0 ≤ n.R) (Qr : ℕ) (x : ℝ) : 0 ≤ Numbers.inPrint n Qr x :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (le_max_of_le_left (by positivity)))

theorem closed : Closed := by
  intro ρ h L Qa Qs q qM a s cap C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := written_specified h L a s cap
  refine ⟨(Whole.printed _ C _ Qr U j A sp sub cnt cap).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _), fun o k =>
    Law.calls_mono ((Whole.unforgeable _ C _ Qr U j A sp sub cnt).2 o k) ?_⟩
  simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
theorem closedContinuous : ClosedContinuous := by
  intro ρ h L Qa Qs q qM a s cap lt C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := written_specified h L a s cap
  exact (Whole.printedContinuous _ C _ Qr U j A sp sub cnt cap lt).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _)
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness in
theorem closedAll : ClosedAll := by
  intro ρ h L Qa Qs q qM a s cap P oneKey d C R Qr Φ r U j A m q' meets sub hB hA
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have e : (2 : ℝ) ^ (-44.25 : ℝ) ≤ 2⁻¹ ^ 42 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine (All.Main.secure _ P _ oneKey d C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp (by positivity) e meets sub hB hA
    cap).1.trans (OnWire.total_mono (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _) ?_))
  exact Fixed.redrawn_mono _ _ _ (inPrint_nonneg _ (zero_le_one.trans one) _ _) (inPrint_rate (.proved Qa Qs q qM) le Qr _)
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness in
theorem closedPrinted : ClosedPrinted := by
  intro ρ h L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA B
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  refine ⟨(All.Main.printed _ P oneKey 256 C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp meets sub hB hA cap).trans
    (OnWire.total_mono (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _) (add_le_add_right ?_ _))), fun o k =>
    Law.calls_mono ((All.Main.secure _ P _ oneKey 256 C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp (by positivity)
      (by norm_num) meets sub hB hA cap).2 o k) ?_⟩
  · rw [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
  · simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Glaze.Game.At228
