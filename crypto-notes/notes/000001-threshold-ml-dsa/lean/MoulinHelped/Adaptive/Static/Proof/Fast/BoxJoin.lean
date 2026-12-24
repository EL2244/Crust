-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxJoin`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxBase
import MoulinHelped.Proof.MacField
open Common.Hop MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem flagged_le (pay : α → ℝ≥0∞) (A : Caller G α) : ∀ z : Box G × Bool, Hop.val flagged (fun a z => if z.2 then 1 else pay a) A z ≤
    Hop.val boxI (fun a _ => pay a) A z.1 + Hop.val flagged (fun _ z => if z.2 then 1 else 0) A z := by
  induction A with
  | ret a => intro z; simp only [val_ret]; split_ifs; exacts [le_add_self, le_self_add]
  | draw q k ih => intro z; simp only [val_draw]; rw [← Up.mean_add]; exact Up.mean_mono _ fun b _ => ih b z
  | ask x k ih =>
    intro z; simp only [val_ask, flagged, Up.mean_map]; rw [← Up.mean_add]
    exact Up.mean_mono _ fun r _ => ih r.1 _
theorem numbers : (32 : ℝ≥0∞) * ((Fintype.card K : ℝ≥0∞)⁻¹ + (Fintype.card Kq : ℝ≥0∞)⁻¹) + 32 * (Fintype.card Kq : ℝ≥0∞)⁻¹ ≤ (2 ^ 169)⁻¹ := by
  have c4 : 2 ^ 175 ≤ Fintype.card K := by rw [card_F4]; decide +kernel
  have c8 : 2 ^ 176 ≤ Fintype.card Kq := by rw [card_F8]; norm_num [q]
  have h4 : (Fintype.card K : ℝ≥0∞)⁻¹ ≤ (2 ^ 175)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast c4)
  have h8 : (Fintype.card Kq : ℝ≥0∞)⁻¹ ≤ (2 ^ 176)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast c8)
  have e (n k : ℕ) : ((2 : ℝ≥0∞) ^ n)⁻¹ = 2 ^ k * (2 ^ (k + n))⁻¹ := by
    rw [pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc _ ≤ (32 : ℝ≥0∞) * ((2 ^ 175)⁻¹ + (2 ^ 176)⁻¹) + 32 * (2 ^ 176)⁻¹ := by gcongr
    _ = _ := by rw [e 175 1, e 169 7]; ring
theorem veils_of (masks : Masks) (rare : Rare) : Veils := fun G α pay A one R => by
  refine (masks G α pay A one R).trans ((add_le_add_left ((flagged_le pay A _).trans (add_le_add_right (rare G α A R) _)) _).trans ?_)
  rw [add_assoc, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_add, add_comm (_ * _), div_eq_mul_inv]
  exact add_le_add_right (mul_le_mul_right (by exact_mod_cast numbers) _) _
end MoulinHelped.Adaptive.Brief
