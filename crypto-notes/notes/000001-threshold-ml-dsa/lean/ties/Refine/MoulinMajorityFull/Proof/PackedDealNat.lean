import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.PackedDeal
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open MoulinMajority MoulinMajority.Packed Finset
variable {G : Setup} (t : MoulinMajority.Task G)

theorem per_def (n c : ℕ) : ceilDiv n c = (n + c - 1) / c := rfl

theorem start_eleven : start t 11 = 25 * polysPerVector t + 2693 * attemptGroups t := by
  simp only [start, zeroed, Finset.sum_Ico_eq_sum_range]
  simp [Finset.sum_range_succ, roots]
  ring

theorem start_twelve : start t 12 = 25 * polysPerVector t + 2695 * attemptGroups t := by
  simp only [start, zeroed, Finset.sum_Ico_eq_sum_range]
  simp [Finset.sum_range_succ, roots]
  ring

theorem count_plain : (count t false).1 = width t * mixing t + (22 * polysPerVector t + 764 * attemptGroups t) + (3 * polysPerVector t + 1929 * attemptGroups t) + 24 := by
  simp only [count, rest, if_false, Bool.false_eq_true, start_eleven]
  ring

theorem count_kept : (count t true).1 = width t * (t.slots * tied t) + (2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2) := by
  simp only [count, rest, if_true]
  ring

theorem count_kept_q : (count t true).2 = 2816 * t.candidates + 32 := by simp [count]

theorem per_mul_add {w : ℕ} (hw : 0 < w) (a x : ℕ) : ceilDiv (w * a + x) w = a + ceilDiv x w := by
  simp only [per_def]
  rw [show w * a + x + w - 1 = (x + w - 1) + w * a by omega, Nat.add_mul_div_left _ _ hw]
  omega

theorem coverings_eq (hw : 0 < width t) : coverDealings t = ceilDiv (width t * (mixing t + tied t) + start t 12) (width t) := by
  rw [per_mul_add hw, coverDealings]

theorem mixAt_eq (p : ℕ) : mixAt t p = width t * (polysPerUnit t * (p / polysPerUnit t / width t) + p % polysPerUnit t) + p / polysPerUnit t % width t := rfl

theorem tieAt_of {g r : ℕ} (hr : r < width t) (s : ℕ) : tieAt t (width t * g + r) s = width t * (t.slots * g + s) + r := by
  have hw : 0 < width t := by omega
  simp only [tieAt]
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  ring
end Refine.MoulinMajorityFull.Packed
