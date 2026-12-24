import Glaze.Game.Proof.Generated.ShiftTop
import Glaze.Game.Proof.Generated.ShiftEndsLattices
/-! # The parts give the claim under a shifted key, at MLWE with continuous errors -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image

theorem shiftedContinuous_of (h₃ : ArguesLate) (h₂ : RealizesLate) (hF : FilledLate) (hC : CallingLate) (hS : SessionsLate)
    (forges : ForgesLate) (fails : FailsLate) : ShiftedContinuous := by
  intro Γ test C n Qr U j A rd sub cnt
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := rd.caps.1
  have row := rd.row.1
  have fit : Fitting Γ n.extracted.realized := ⟨row, by rw [z, t, f, l]; exact Qty.figured _ rd.rotation _ row, rd.covers,
    by rw [α]; norm_num, by rw [α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  set pass : Deal Γ.ρ → Prop := fun d => ∀ i ∉ C, Clear Γ.Δ test d i
  obtain ⟨a₃, c₃⟩ := h₃ Γ pass C n Qr A row (nearHaarTame _ rd.rotation) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ pass C n.extracted Qr _ row (Hybrid.few_of row sub) c₃
  have a₁ := Join.toKeyOnly hF hC hS forges fails j fit rd.rests rd.caps.2.2 sub c₂
  have up := Ending.endsContinuous (B := solver' C n Qr U j A) row rd.row.2 fun o a key => ((hC Γ pass _ C U j _ fit sub c₂).2 o a key).1
  have m : Γ.ρ.m ≤ 7 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 7) _ row
  have read := Qty.reading n.extracted.realized Γ.ρ.m (keyOnlyLate (shownDeal U) (solver' C n Qr U j A)) rd.caps.1 m ENNReal.toReal_nonneg rd.covers.1
  rw [show n.extracted.realized.Qa = n.Qa from rfl, show n.extracted.realized.spill = n.spill from rfl] at read
  have R0 : (0 : ℝ) ≤ 2 ^ (0.47 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans r)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ) (add_le_add_left (add_le_add_left up (n.Qa * n.spill))
    ((n.extracted.realized.calls + 2 ^ 102) ^ 2 / 2 ^ 513))) R0
  refine le_trans ?_ (in_print (Join.specified rd) rd.caps.2.1 Qr _)
  exact a₃.trans ((add_le_add_left (a₂.trans (add_le_add_left (a₁.trans (read.trans (add_le_add_right mx _))) _)) _).trans_eq
    (by simp only [Join.unlisted]; ring))

end Glaze.Game.Generated
