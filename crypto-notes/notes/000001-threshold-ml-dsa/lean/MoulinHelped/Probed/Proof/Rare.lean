import MoulinHelped.Probed.Proof.BoxBase
import MoulinHelped.Probed.Proof.RareTest
/-! # The bound on lies, with tests -/
open Common.Hop MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem rareP : RareP := fun _ _ A M R C => Hid.tested_start (h := flaggedP) (fun _ _ => rfl) (fun _ _ => rfl) A M R C
theorem flaggedP_le (pay : α → ℝ≥0∞) (A : CallerP G α) : ∀ z : Box G × Bool, Hop.val flaggedP (fun a z => if z.2 then 1 else pay a) A z ≤
    Hop.val (probing boxI) (fun a _ => pay a) A z.1 + Hop.val flaggedP (fun _ z => if z.2 then 1 else 0) A z := by
  rw [probing_eq]
  induction A with
  | ret a => intro z; simp only [val_ret]; split_ifs; exacts [le_add_self, le_self_add]
  | draw q k ih => intro z; simp only [val_draw]; rw [← Up.mean_add]; exact Up.mean_mono _ fun b _ => ih b z
  | ask x k ih =>
    intro z
    rcases x with x | c
    · simp only [val_ask, probeOn, flagged, Up.mean_map]; rw [← Up.mean_add]
      exact Up.mean_mono _ fun r _ => ih r.1 _
    · simp only [valP_test]; exact ih _ z
theorem one_guess : (Fintype.card Kq : ℝ≥0∞)⁻¹ ≤ (2 ^ 183)⁻¹ := by
  have c8 : 2 ^ 183 ≤ Fintype.card Kq := by rw [card_F8]; norm_num [q]
  exact ENNReal.inv_le_inv.2 (by exact_mod_cast c8)
theorem veilsP_of (masks : MasksP) : VeilsP := fun G α pay A M one R C => by
  refine (masks G α pay A one R).trans ((add_le_add_left ((flaggedP_le pay A _).trans (add_le_add_right (rareP G α A M R C) _)) _).trans ?_)
  have a : ((G.maxRuns * 32 : ℕ) : ℝ≥0∞) * (Fintype.card Kq : ℝ≥0∞)⁻¹ + (G.maxRuns * 32 : ℕ) * ((Fintype.card K : ℝ≥0∞)⁻¹ + (Fintype.card Kq : ℝ≥0∞)⁻¹) ≤
      G.maxRuns / 2 ^ 169 := by
    rw [Nat.cast_mul, mul_assoc, mul_assoc, ← mul_add, add_comm (_ * _), div_eq_mul_inv]
    exact mul_le_mul_right (by exact_mod_cast numbers) _
  have b : (M : ℝ≥0∞) * (Fintype.card Kq : ℝ≥0∞)⁻¹ ≤ M / 2 ^ 183 := by rw [div_eq_mul_inv]; exact mul_le_mul_right one_guess _
  rw [add_assoc, add_right_comm]
  exact add_le_add le_rfl (add_le_add a b)
end MoulinHelped.Brief
