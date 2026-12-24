import Refine.GlazeSamples.Statement.Tags
/-! # Cells, margins and the meaning of tags and keys -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Finset
open GlazeLasting (Q ZQ)
set_option exponentiation.threshold 400

theorem q2_val : Q2 = 16476570255361 * (2 ^ 132 - 10239) := by simp [Q2, Q, Moulin.P]
theorem cells {k : Kind} (h : k = onP ∨ k = onQ) : (k.p : ℤ) * k.cell = Q2 ∧ (2 : ℤ) ^ 43 < k.cell ∧ (k.cell : ℤ) < 2 ^ 132 ∧ (Q2 : ℤ) < 2 ^ 176 ∧ 28 ≤ k.cut ∧ k.cut ≤ 117 := by
  rcases h with rfl | rfl <;> simp only [Kind.cell, q2_val, Q, Moulin.P] <;> norm_num
theorem shift_lt {k : Kind} (h : k = onP ∨ k = onQ) (t : ℕ) : 0 ≤ shift k t ∧ shift k t < k.cell := by
  have c : 2 ^ 43 < k.cell := by exact_mod_cast (cells h).2.1
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have a : 97 * t % 256 ≤ 255 := by omega
  have := Nat.mul_le_mul_left (k.cell / 256) a
  unfold shift; omega
theorem cell_mod {k : Kind} (h : k = onP ∨ k = onQ) (x : ℤ) : x % Q2 % k.cell = x % k.cell :=
  Int.emod_emod_of_dvd _ ⟨k.p, by rw [← (cells h).1, mul_comm]⟩
/-- Numbers that agree modulo Q2 have one cell modulo p. -/
theorem cell_congr {k : Kind} (h : k = onP ∨ k = onQ) {x y : ℤ} (e : x ≡ y [ZMOD Q2]) : ((x / k.cell : ℤ) : ZMod k.p) = (y / k.cell : ℤ) := by
  obtain ⟨m, hm⟩ := e.dvd
  have c := (cells h).2.1
  rw [show y = x + (k.p * m) * k.cell by rw [mul_right_comm, (cells h).1]; omega, Int.add_mul_ediv_right _ _ (by omega)]
  simp
theorem cell_div {k : Kind} (h : k = onP ∨ k = onQ) (x : ℤ) : ((x % Q2 / k.cell : ℤ) : ZMod k.p) = (x / k.cell : ℤ) := cell_congr h (Int.mod_modEq _ _)
/-- A step e that stays in the cell, and a steps of whole cells. -/
theorem cell_step {c x e a : ℤ} (hc : 0 < c) (h0 : 0 ≤ x % c + e) (h1 : x % c + e < c) : (x + e + c * a) / c = x / c + a := by
  rw [show x + e + c * a = x % c + e + c * (x / c + a) by have := Int.emod_add_mul_ediv x c; linarith, Int.add_mul_ediv_left _ _ hc.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
/-- The rest after a shift, and the carry into the next cell. -/
theorem carry {k : Kind} (h : k = onP ∨ k = onQ) (x : ℤ) (t : ℕ) : let r := x % Q2 % k.cell + shift k t
    shifted k x t % k.cell = (if r < k.cell then r else r - k.cell) ∧ tag k x t = (x % Q2 / k.cell : ℤ) + ((if r < k.cell then 0 else 1 : ℤ) : ZMod k.p) := by
  intro r
  have c := (cells h).2.1; obtain ⟨s0, s1⟩ := shift_lt h t
  have r0 := Int.emod_nonneg x (show (k.cell : ℤ) ≠ 0 by omega); have r1 := Int.emod_lt_of_pos x (show (0 : ℤ) < k.cell by omega)
  simp only [r, shifted, tag, cell_mod h, cell_div h]
  constructor
  · rw [← Int.emod_add_emod]; split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [← Int.cast_add]; congr 1; split
    · simpa using cell_step (a := 0) (by omega) (show 0 ≤ x % k.cell + shift k t by omega) (by omega)
    · have := cell_step (x := x) (e := shift k t - k.cell) (a := 1) (c := k.cell) (by omega) (by omega) (by omega)
      rwa [show x + (shift k t - k.cell) + k.cell * 1 = x + shift k t by ring] at this

theorem rounds : Rounds := fun k h os w er s rs lt dt d lk t e1 e2 hd hn ⟨c1, c2⟩ => by
  have c := (cells h).2.1
  simp only [shifted, cell_mod h, margin] at c1 c2
  have b : |d * rs| ≤ 1024 * |rs| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  rw [abs_le] at b hn
  have e : d * centre k s - lk + shift k t ≡ lt + dt + shift k t + (d * er - dt - d * rs) + k.cell * (d * w) [ZMOD Q2] := by
    have := ((e1.mul_left d).sub e2).add_right (shift k t - d * rs)
    convert this using 1 <;> ring
  simp only [key, tag, shifted, cell_div h]
  rw [cell_congr h e, cell_step (by omega) (by omega) (by omega)]
  push_cast; rfl
theorem passes : Passes := by
  refine ⟨fun R _ n w val tags keys c d h => ?_, fun tags d w => ?_, fun tags d w => ?_⟩
  · simp only [laneSum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v hv => by rw [h v (mem_range.1 hv)]; ring
  · simp only [joinQ, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  · funext i; simp only [joinK, Pi.add_apply, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

end Refine.GlazeSamples.Tags
