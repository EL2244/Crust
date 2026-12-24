import Refine.Freshet.Proof.Prepare.Quiet
import Common.Tools.Rounding
/-! # A plan and a key of zeros -/
noncomputable section
namespace Refine.Freshet.Prepare.Witness
open Common Rust Spec Classical
open Refine.Nilas (label first field)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen blend inner addVals subVals lagrange points numbers Expands bodyOf)
open Refine.RangeKeys.Witness (cut_zeros zeros_len number_zero)
variable {ρ : Rho}

def planBytes : Bytes := zeros 4416 ++ [1, 2, 1, 2, 3]
theorem plan_ok : readPlan (grp ρ) one [1, 2, 3] planBytes = .ok ⟨[1, 2, 3], [1, 2], [0]⟩ := by
  have f : ∀ i < 1536, field 23 planBytes i = 0 := fun i hi => by
    rw [field, planBytes, Refine.RangeKeys.Witness.number_past, show 256 ^ 4416 = 2 ^ (23 * i) * (2 ^ 23 * 2 ^ (23 * (1535 - i))) by
      rw [← pow_add, ← pow_add, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega,
      mul_assoc, Nat.mul_div_cancel_left _ (by positivity), mul_assoc, Nat.mul_mod_right]
  have K : numbers (cut planBytes 4416 2) = [1, 2] := by rw [planBytes, cut, List.drop_left' (zeros_len _)]; rfl
  have P : numbers (planBytes.drop (4416 + 2)) = [1, 2, 3] := by rw [planBytes, ← List.drop_drop, List.drop_left' (zeros_len _)]; rfl
  rw [readPlan, ok1, gf]
  simp only [mul_one, Nat.reduceAdd] at P ⊢
  rw [K, P, if_neg, if_pos ⟨⟨by decide, by show ∀ p ∈ [1, 2], 1 ≤ p ∧ p ≤ 4; decide⟩, by decide, by decide, by decide⟩]
  · have : bodyOf planBytes = 0 := funext fun i => by rw [bodyOf, f i i.isLt]; rfl
    simp [this]
  · rintro (c | ⟨k, hk, i, hi, c⟩)
    · rw [planBytes, List.length_append, zeros_len] at c; simp at c
    · obtain rfl : k = 0 := by omega
      rw [mul_zero, List.drop_zero, f i hi] at c; exact absurd c (by decide)
theorem key_zero : (PK.of (grp ρ).a 0).encode = .ofFn ρ ++ zeros 1920 := by
  have : high 0 = fun _ => 0 := funext fun i => by simp [high_form, modpm]
  rw [PK.encode_form, PK.of]
  simp only [this, bitPack, Fin.val_zero, zero_mul, Finset.sum_const_zero, Nat.zero_div, List.ofFn_const]
  rfl
theorem numberAt_zeros {n a m : ℕ} (h : a + m ≤ n) : numberAt (zeros n) a m = 0 := by
  rw [numberAt, cut_zeros h, zeros, List.reverse_replicate]; exact number_zero m

end Refine.Freshet.Prepare.Witness
