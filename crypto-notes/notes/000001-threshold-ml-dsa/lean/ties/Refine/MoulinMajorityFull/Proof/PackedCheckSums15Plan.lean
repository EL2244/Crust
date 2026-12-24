import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.Check.Sized
import MoulinMajority.Proof.Packed.SizeBounds
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem per_le_of {n b m : ℕ} (hb : 0 < b) (h : n ≤ b * m) : ceilDiv n b ≤ m := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  omega

theorem c_le_k2 (ht : Ok t) : polysPerUnit t ≤ (plan t).k2 := by
  have hF := ht.facts
  have hc128 := hF.c_le
  have hK4 := hF.K4
  obtain ⟨j, hj, hk1, hmin⟩ := (plan t).k1_least
  have hk2 : (plan t).k2 = ceilDiv (plan t).products (2 ^ j) := by rw [Plan.k2, hk1]
  have hcover := (plan t).cover
  rw [hk1] at hcover
  have hN : 82 * (11 * polysPerUnit t * t.attempts) ≤ (plan t).products := by
    show 82 * (11 * polysPerUnit t * t.attempts) ≤ max (82 * polysPerVector t + 3457 * attemptGroups t + polysPerUnit t + 1) (2816 * t.attempts)
    unfold polysPerVector
    exact le_max_of_le_left (by omega)
  by_contra hlt
  push_neg at hlt
  have hc1 : 1 ≤ polysPerUnit t := by omega
  have ha : 3608 < 2 ^ j := by
    by_contra h
    push_neg at h
    have : 2 ^ j * (plan t).k2 ≤ 3608 * (polysPerUnit t - 1) := Nat.mul_le_mul h (by omega)
    have : 3608 * polysPerUnit t ≤ 82 * (11 * polysPerUnit t * t.attempts) := by nlinarith
    omega
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at ha
    · exact h0
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hm := hmin (j - 1) (by omega)
  have hper : ceilDiv (plan t).products (2 ^ (j - 1)) ≤ 2 * (plan t).k2 :=
    per_le_of (Nat.two_pow_pos _) (by rw [hpow] at hcover; linarith [hcover])
  rw [← hk2] at hm
  omega
end Refine.MoulinMajorityFull.Packed
