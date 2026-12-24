import Refine.MoulinMajorityFull.Proof.Game.Run.CodePow
import MoulinMajority.Proof.BytePack
open Common Moulin
namespace MoulinMajority.Exec
open Finset Shared.Games Moulin.Proof

theorem unpack_take (f : Form) (d : Bytes) : unpack f (d.take f.size) = unpack f d := by
  induction f generalizing d with
  | nil => rfl
  | cons x l ih => rw [unpack, unpack, Byte.size_cons x l, List.take_take, min_eq_left (Nat.le_add_right _ _), List.drop_take,
      Nat.add_sub_cancel_left, ih]
theorem Pre.small_root {a : Fp} (h : IsSquare a) : ∃ s : Fp, s * s = a ∧ 2 * s.val < Moulin.P := by
  obtain ⟨s, rfl⟩ := h
  by_cases hs : 2 * s.val < Moulin.P
  · exact ⟨s, rfl, hs⟩
  · have h0 : s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨-s, by ring, ?_⟩
    rw [ZMod.neg_val, if_neg h0]
    have := ZMod.val_lt s
    have hP : Moulin.P = 16476570255361 := rfl
    omega
theorem root_of {a : Fp} (h : a ≠ 0 ∧ IsSquare a) : a * (sqrtLow a)⁻¹ = sqrtLow a := by
  obtain ⟨s, h1, h2⟩ := Pre.small_root h.2
  have hs : s ≠ 0 := fun e => h.1 (by rw [← h1, e, mul_zero])
  rw [Run.root_eq' a s h1 h2, ← h1, mul_assoc, mul_inv_cancel₀ hs, mul_one]
namespace HubEq
theorem encode_le {l : List Bytes} {B : ℕ} (h : ∀ p ∈ l, p.length ≤ B) : (encode l).length ≤ l.length * (9 * B + 2) := by
  induction l with
  | nil => simp [encode_form]
  | cons p l ih =>
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := h p List.mem_cons_self
    have h3 : (8 * p.length).log2 ≤ 8 * p.length := Nat.log2_le_self _
    (rewrite [encode_fun] at h1 ⊢; beta_reduce at h1 ⊢)
    rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul]
    simp only [List.length_cons, List.length_append, List.length_reverse, Byte.le_length] at h1 ⊢
    omega
theorem pow_short : 2 ^ 72 < 2 ^ 2037 := Nat.pow_lt_pow_right one_lt_two (Nat.lt_of_sub_eq_succ rfl)
theorem encode_short {l : List Bytes} (h : ∀ p ∈ l, p.length ≤ 2 ^ 64) (hl : l.length ≤ 8) : (encode l).length < 2 ^ 2037 :=
  (encode_le h).trans_lt ((Nat.mul_le_mul_right _ hl).trans_lt
    ((by norm_num : 8 * (9 * 2 ^ 64 + 2) < 2 ^ 72).trans pow_short))
end HubEq
end MoulinMajority.Exec
