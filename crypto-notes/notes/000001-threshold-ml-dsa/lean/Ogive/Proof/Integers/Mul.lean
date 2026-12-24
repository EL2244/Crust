import Ogive.Statement.Integers
/-! # The error of a product -/
namespace Ogive.Ints

/-- A product is low by less than four units. -/
theorem mul_near (a b : ℕ) : 2 ^ 127 * mul a b ≤ a * b ∧ a * b < 2 ^ 127 * (mul a b + 4) := by
  unfold mul
  simp only [Nat.shiftRight_eq_div_pow]
  obtain ⟨a1, a0, ha, rfl⟩ : ∃ a1 a0, a0 < 2 ^ 64 ∧ a = 2 ^ 64 * a1 + a0 := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a _).symm⟩
  obtain ⟨b1, b0, hb, rfl⟩ : ∃ b1 b0, b0 < 2 ^ 64 ∧ b = 2 ^ 64 * b1 + b0 := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod b _).symm⟩
  have d (x y : ℕ) (h : y < 2 ^ 64) : (2 ^ 64 * x + y) / 2 ^ 64 = x ∧ (2 ^ 64 * x + y) % 2 ^ 64 = y := by omega
  rw [(d _ _ ha).1, (d _ _ ha).2, (d _ _ hb).1, (d _ _ hb).2]
  have e : (2 ^ 64 * a1 + a0) * (2 ^ 64 * b1 + b0) = 2 ^ 128 * (a1 * b1) + 2 ^ 64 * (a1 * b0) + 2 ^ 64 * (a0 * b1) + a0 * b0 := by ring
  have l : a0 * b0 < 2 ^ 128 := (Nat.mul_lt_mul'' ha hb).trans_eq (by norm_num)
  rw [e, Nat.mul_assoc 2]
  generalize a1 * b1 = x, a1 * b0 = y, a0 * b1 = z, a0 * b0 = w at *
  omega
theorem mul_le_real (a b : ℕ) : (mul a b : ℝ) / 2 ^ 127 ≤ a / 2 ^ 127 * (b / 2 ^ 127) := by
  have : (2 ^ 127 * mul a b : ℝ) ≤ a * b := by exact_mod_cast (mul_near a b).1
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
theorem le_mul_real (a b : ℕ) : (a : ℝ) / 2 ^ 127 * (b / 2 ^ 127) - 1 / 2 ^ 125 ≤ (mul a b : ℝ) / 2 ^ 127 := by
  have : (a * b : ℝ) ≤ 2 ^ 127 * (mul a b + 4) := by exact_mod_cast (mul_near a b).2.le
  rw [div_mul_div_comm, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith

namespace Fx
/-- A shift to the right, in real numbers. -/
theorem shift_real (x r : ℕ) : (x : ℝ) / 2 ^ r - 1 ≤ (x >>> r : ℕ) ∧ ((x >>> r : ℕ) : ℝ) ≤ x / 2 ^ r := by
  have p : (0 : ℝ) < 2 ^ r := by positivity
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨?_, Nat.cast_div_le.trans_eq (by push_cast; rfl)⟩
  have : (x : ℝ) ≤ 2 ^ r * ((x / 2 ^ r : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ x (by positivity)).le
  rw [sub_le_iff_le_add, div_le_iff₀ p]; linarith
/-- The working value v stands for t, up to the relative error ε. -/
def Rel (ε : ℝ) (v : ℕ) (t : ℝ) : Prop := |(v : ℝ) / 2 ^ 127 - t| ≤ ε * t
theorem Rel.mono {ε ε' t : ℝ} {v : ℕ} (h : Rel ε v t) (ht : 0 ≤ t) (l : ε ≤ ε') : Rel ε' v t := h.trans (mul_le_mul_of_nonneg_right l ht)
theorem Rel.le {ε t : ℝ} {v : ℕ} (h : Rel ε v t) : (v : ℝ) / 2 ^ 127 ≤ t * (1 + ε) := by linarith [(abs_le.1 h).2]
theorem Rel.ge {ε t : ℝ} {v : ℕ} (h : Rel ε v t) : t * (1 - ε) ≤ (v : ℝ) / 2 ^ 127 := by linarith [(abs_le.1 h).1]
theorem Rel.congr {ε t t' : ℝ} {v : ℕ} (h : Rel ε v t) (e : t = t') : Rel ε v t' := e ▸ h
/-- Relative errors add in a product that is not small. -/
theorem Rel.mul {ε ε' s t : ℝ} {a b : ℕ} (h : Rel ε a s) (h' : Rel ε' b t) (hs : 0 ≤ s) (ht : 0 ≤ t) (e : 0 ≤ ε ∧ ε ≤ 1 / 2 ^ 60)
    (e' : 0 ≤ ε' ∧ ε' ≤ 1 / 2 ^ 60) (big : 1 / 2 ^ 20 ≤ s * t) : Rel (ε + ε' + 1 / 2 ^ 100) (mul a b) (s * t) := by
  have u := mul_le_real a b; have l := le_mul_real a b
  have a0 : (0 : ℝ) ≤ a / 2 ^ 127 := by positivity
  have hi : (a : ℝ) / 2 ^ 127 * (b / 2 ^ 127) ≤ s * (1 + ε) * (t * (1 + ε')) :=
    mul_le_mul h.le h'.le (by positivity) (a0.trans h.le)
  have lo : s * (1 - ε) * (t * (1 - ε')) ≤ (a : ℝ) / 2 ^ 127 * (b / 2 ^ 127) :=
    mul_le_mul h.ge h'.ge (mul_nonneg ht (by linarith [e'.2])) a0
  have p : ε * ε' ≤ 1 / 2 ^ 120 := (mul_le_mul e.2 e'.2 e'.1 (by positivity)).trans_eq (by norm_num)
  have p0 := mul_nonneg e.1 e'.1
  have st := mul_nonneg hs ht
  have k := mul_le_mul_of_nonneg_left p st
  have k0 := mul_nonneg st p0
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
end Fx
end Ogive.Ints
