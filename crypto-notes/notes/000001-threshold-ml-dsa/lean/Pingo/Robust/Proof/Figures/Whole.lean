import Pingo.Robust.Proof.Figures.Loss
import Pingo.Robust.Proof.Figures.Small
/-! # Robust Pingo: the whole bound on a row -/
noncomputable section
namespace Pingo.Robust.Proof
open Real
open Glaze.Proof (bits_pos)
open Pingo.Bound.Proof (mid_range post_range)

theorem whole : Whole := by
  intro x hx t k y h hQ hN e hk h0 h1 hy
  have r := h.base.row.caps
  have c : t.Caps := ⟨r.T, r.active, r.f, r.Qh, r.Qn, r.Qp, r.Qa, r.Qs⟩
  have l : (x.2.1.lost2 + 6 : ℝ) / 100 ≤ 0.62 := by
    simp only [Figures.lines_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have last := (Figures.loss_line hx h h0 h1 hy).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one_le_two l) ((bits_pos _).le.trans hy))
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ t.R.cast_nonneg) _
  linarith [free t k c hQ hN e hk, (mid_range c).1, (post_range c).1]

end Pingo.Robust.Proof
