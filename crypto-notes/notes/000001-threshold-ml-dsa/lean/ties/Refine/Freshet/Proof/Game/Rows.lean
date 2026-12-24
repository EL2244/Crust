import Refine.Freshet.Statement.Game
import Freshet.Proof.RowsBudget
import Freshet.Proof.RowsImage
/-! # The rows of the model at each span -/
noncomputable section
namespace Refine.Freshet.Code
open Common ShortLived _root_.Freshet _root_.Freshet.Rows

/-- The bound on the budget grows with the number of views, so the tests at the full span serve each shorter one. -/
theorem budget_at {w : Rows.Row} {span : ℕ} (h : span ≤ w.L) (x : ℝ) (k m : ℕ) (hx0 : 0 ≤ x) (hx : 49 * x < 1)
    (hk : (k : ℝ) * 0.6931471808 ≤ x * ((w.B : ℝ) - w.L / 2)) (hm : 1 ≤ 2 ^ m * (1 - 49 * x) ^ w.L)
    (hn : 2 ^ (7 + m) * 2 ^ 256 * 2 ^ 160 + w.L * 2 ^ k * 2 ^ 160 ≤ 2 ^ k * 2 ^ 256) :
    Core.overBudget { w with L := span }.signer ≤ 1 / 2 ^ 160 := by
  have hs : (span : ℝ) ≤ w.L := Nat.cast_le.2 h
  refine (overBudget_le _ x hx0 hx).trans ((budget_num span w.B x k m hx (hk.trans ?_) (hm.trans ?_)).trans
    (final_num span k m (le_trans ?_ hn)))
  · exact mul_le_mul_of_nonneg_left (by linarith) hx0
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) h) (by positivity)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _
theorem budget_rows : ∀ w ∈ Rows.rows, ∀ span ≤ w.L, Core.overBudget { w with L := span }.signer ≤ 1 / 2 ^ 160 := by
  intro w hw span h
  simp only [Rows.rows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact budget_at h (3 / 392) 863 695 (by norm_num) (by norm_num) (by norm_num)
      (pow_num 1024 695 5 8 _ (by norm_num) (by norm_num) (by decide +kernel)) (by decide +kernel)
  · exact budget_at h (3 / 392) 863 695 (by norm_num) (by norm_num) (by norm_num)
      (pow_num 1024 695 5 8 _ (by norm_num) (by norm_num) (by decide +kernel)) (by decide +kernel)
  · exact budget_at h (1 / 98) 681 512 (by norm_num) (by norm_num) (by norm_num)
      (pow_num 512 512 1 2 _ (by norm_num) (by norm_num) (by decide +kernel)) (by decide +kernel)
  · exact budget_at h (1 / 98) 425 256 (by norm_num) (by norm_num) (by norm_num)
      (pow_num 256 256 1 2 _ (by norm_num) (by norm_num) (by decide +kernel)) (by decide +kernel)
/-- Each row meets the premises at each span up to its own. -/
theorem row_at {w : Rows.Row} (hw : w ∈ Rows.rows) {span : ℕ} (h : span ≤ w.L) : let S := { w with L := span }.signer
    S.cap = span ∧ S.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ Core.ImageNear S imageE (1 / 2 ^ 200) ∧
      Core.overBudget S ≤ 1 / 2 ^ 160 := by
  obtain ⟨-, q1, q2, -⟩ := rowsFit_core w hw
  exact ⟨rfl, ShortLived.Rows.fit_of (rows_ok w hw).1 span 0 (le_trans (by norm_num) q1) (le_trans (by norm_num) q2),
    rowsImageNear_core w hw, budget_rows w hw span h⟩
theorem rowsMet : RowsMet := by
  intro s
  have : ∃ w ∈ Rows.rows, w.L = s.span ∧ w.b = s.bits ∧ w.s1 = [1, 7] ∧ w.s2 = [1, 3] ∧ w.y1 = [1, 7, 49, 346, 519] ∧
      w.y2 = [1, 7, 49, s.last] := by
    simp only [Rows.rows, Spec.Setting.span, Spec.Setting.bits, Spec.Setting.last]
    split_ifs <;> first | omega | decide
  obtain ⟨w, hw, e, r⟩ := this
  exact ⟨w, hw, e, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, fun span h => row_at hw (e ▸ h)⟩

end Refine.Freshet.Code
