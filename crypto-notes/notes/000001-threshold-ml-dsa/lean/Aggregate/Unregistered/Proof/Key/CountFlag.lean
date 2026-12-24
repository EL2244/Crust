import Aggregate.Unregistered.Proof.Key.BlockSys

namespace Aggregate.Circuit.Unregistered.Count

open Aggregate.Circuit.Unregistered

@[simp] theorem eval_pos (v : Var → Bool) (x : Var) : (pos x).eval v = v x := by simp [pos, Lin.eval]
@[simp] theorem eval_neg (v : Var → Bool) (x : Var) : (neg x).eval v = !v x := by simp [neg, Lin.eval]
@[simp] theorem eval_nil (v : Var → Bool) : nil.eval v = false := by simp [nil, Lin.eval]

theorem ok_mk (a b c : Lin) (v : Var → Bool) : Con.Ok ⟨a, b, c⟩ v ↔ (a.eval v && b.eval v) = c.eval v := Iff.rfl

theorem true_iff_one (b : Bool) : b = true ↔ b.toNat = 1 := by cases b <;> simp
theorem false_iff_zero (b : Bool) : b = false ↔ b.toNat = 0 := by cases b <;> simp

theorem cmp_q (d : ℕ → Bool) :
    8380417 ≤ ∑ e ∈ Finset.range 23, (d e).toNat * 2 ^ e ↔
      (d 13 = true ∧ d 14 = true ∧ d 15 = true ∧ d 16 = true ∧ d 17 = true ∧ d 18 = true ∧ d 19 = true ∧ d 20 = true ∧
        d 21 = true ∧ d 22 = true) ∧
      ¬ (d 0 = false ∧ d 1 = false ∧ d 2 = false ∧ d 3 = false ∧ d 4 = false ∧ d 5 = false ∧ d 6 = false ∧ d 7 = false ∧
        d 8 = false ∧ d 9 = false ∧ d 10 = false ∧ d 11 = false ∧ d 12 = false) := by
  simp only [true_iff_one, false_iff_zero, Finset.sum_range_succ, Finset.sum_range_zero]
  have h := fun e => Bool.toNat_le (d e)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
  have h7 := h 7; have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11; have h12 := h 12
  have h13 := h 13; have h14 := h 14; have h15 := h 15; have h16 := h 16; have h17 := h 17; have h18 := h 18
  have h19 := h 19; have h20 := h 20; have h21 := h 21; have h22 := h 22
  clear h
  norm_num only
  omega

theorem flag (v : Var → Bool) (a : ℕ) (h1 : ∀ k < 8, (c1 a k).Ok v) (h2 : ∀ k < 8, (c2 a k).Ok v)
    (h3 : ∀ k < 4, (c3 a k).Ok v) (h4 : ∀ k < 2, (c4 a k).Ok v) :
    (v (.p4 a 1) && !v (.p4 a 0)) = ref v a := by
  have a0 := h1 0 (by omega); have a1 := h1 1 (by omega); have a2 := h1 2 (by omega); have a3 := h1 3 (by omega)
  have a4 := h1 4 (by omega); have a5 := h1 5 (by omega); have a6 := h1 6 (by omega); have a7 := h1 7 (by omega)
  have b0 := h2 0 (by omega); have b1 := h2 1 (by omega); have b2 := h2 2 (by omega); have b3 := h2 3 (by omega)
  have b4 := h2 4 (by omega); have b5 := h2 5 (by omega); have b6 := h2 6 (by omega); have b7 := h2 7 (by omega)
  have d0 := h3 0 (by omega); have d1 := h3 1 (by omega); have d2 := h3 2 (by omega); have d3 := h3 3 (by omega)
  have e0 := h4 0 (by omega); have e1 := h4 1 (by omega)
  norm_num [c1, c2, c3, c4, ok_mk] at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 e0 e1
  rw [ref, Bool.eq_iff_iff, decide_eq_true_iff, num, cmp_q (fun e => v (.val 0 a e))]
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [← e0, ← e1, ← d0, ← d1, ← d2, ← d3, ← b0, ← b1, ← b2, ← b3, ← b4, ← b5, ← b6, ← b7, ← a0, ← a1, ← a2, ← a3, ← a4,
    ← a5, ← a6, ← a7]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  tauto

end Aggregate.Circuit.Unregistered.Count
