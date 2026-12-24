-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.LawBBits`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset

theorem bitsum_testBit : ∀ (n N : ℕ), N < 2 ^ n → ∑ l ∈ range n, 2 ^ l * (N.testBit l).toNat = N
  | 0, N, h => by simp at h; simp [h]
  | n + 1, N, h => by
    rw [sum_range_succ']
    have ih := bitsum_testBit n (N / 2) (by rw [pow_succ] at h; omega)
    have e : ∀ l ∈ range n, 2 ^ (l + 1) * (N.testBit (l + 1)).toNat = 2 * (2 ^ l * ((N / 2).testBit l).toNat) :=
      fun l _ => by rw [Nat.testBit_succ, pow_succ]; ring
    rw [sum_congr rfl e, ← mul_sum, ih, Nat.toNat_testBit]
    simp; omega
theorem testBit_of_bitsum : ∀ (n : ℕ) (f : ℕ → Bool) (N : ℕ), ∑ l ∈ range n, 2 ^ l * (f l).toNat = N →
    ∀ l < n, f l = N.testBit l
  | 0, _, _, _, l, hl => absurd hl (by omega)
  | n + 1, f, N, h, l, hl => by
    rw [sum_range_succ'] at h
    have e : ∑ l ∈ range n, 2 ^ (l + 1) * (f (l + 1)).toNat = 2 * ∑ l ∈ range n, 2 ^ l * (f (l + 1)).toNat := by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [pow_succ]; ring
    rw [e] at h
    have h0 : (f 0).toNat ≤ 1 := Bool.toNat_le _
    cases l with
    | zero =>
      apply Bool.eq_iff_iff.2
      rw [Nat.testBit_zero]
      cases hf : f 0 <;> simp [hf] at h ⊢ <;> omega
    | succ l =>
      rw [Nat.testBit_succ]
      exact testBit_of_bitsum n (fun l => f (l + 1)) (N / 2) (by simp at h; omega) l (by omega)
end MoulinMajority.Adaptive
