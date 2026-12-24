import Aggregate.Outer.Statement.Chains

open Classical Finset

namespace Aggregate.Iop.Oracle.Flow

open Aggregate.Iop.Chains

theorem sq_div_share (z Z e : ℝ) (he : 0 < e) : z ^ 2 / (e * z / Z) = z * Z / e := by
  by_cases hz : z = 0
  · simp [hz]
  · by_cases hZ : Z = 0
    · simp [hZ]
    · field_simp

theorem share_sums (S r2 a e Z : ℝ) (q h : ℕ) (hr : 0 ≤ r2) (hS : 2 * h * r2 ≤ S) (ha : 0 < a)
    (he : 0 < e) (hZ : Z = √(h * S) + √r2 * √(h * q) + √r2 * h / √2) :
    ∑ i ∈ range h, ((1 + a + e) ^ 2 * (S / (e * √(h * S) / Z) +
        q * r2 / (e * (√r2 * √(h * q)) / Z) + i * r2 / (e * (√r2 * h / √2) / Z)) +
      (1 + a + e) * √r2 ^ 2) ≤ (1 + a + e) ^ 2 * Z ^ 2 / e := by
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hS0 : 0 ≤ S := le_trans (by positivity) hS
  set z1 := √(h * S) with e1
  set z2 := √r2 * √(h * q) with e2
  set z3 := √r2 * h / √2 with e3
  set w := 1 + a + e with hw
  have q1 : z1 ^ 2 = h * S := Real.sq_sqrt (by positivity)
  have q2 : z2 ^ 2 = h * (q * r2) := by
    rw [e2, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (by positivity)]; ring
  have q3 : z3 ^ 2 = h ^ 2 * r2 / 2 := by
    rw [e3, div_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (by norm_num)]; ring
  have gauss : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = (m ^ 2 - m) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have total : ∑ i ∈ range h, (w ^ 2 * (S / (e * z1 / Z) + q * r2 / (e * z2 / Z) +
        i * r2 / (e * z3 / Z)) + w * √r2 ^ 2) =
      w ^ 2 * (z1 ^ 2 / (e * z1 / Z) + z2 ^ 2 / (e * z2 / Z) + z3 ^ 2 / (e * z3 / Z)) -
        w ^ 2 * (h * r2 / 2 / (e * z3 / Z)) + h * r2 * w := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_div, ← sum_mul, sum_const, card_range,
      nsmul_eq_mul, gauss, q1, q2, q3, Real.sq_sqrt hr]
    ring
  have last : h * r2 * w ≤ w ^ 2 * (h * r2 / 2 / (e * z3 / Z)) := by
    rcases (mul_nonneg h0 hr).eq_or_lt with hz | hz
    · simp [← hz]
    · have hh : (0 : ℝ) < h := h0.lt_of_ne fun e => by simp [← e] at hz
      have hr' : 0 < r2 := hr.lt_of_ne fun e => by simp [← e] at hz
      have p3 : 0 < z3 := by rw [e3]; positivity
      have p1 : 2 * z3 ≤ z1 := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, q3]; nlinarith
      have p2 : 0 ≤ z2 := by positivity
      have pZ : 3 * z3 ≤ Z := by linarith
      have p4 : e * z3 / Z ≤ e / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have p5 : 0 < e * z3 / Z := div_pos (by positivity) (by linarith)
      rw [← mul_div_assoc, le_div_iff₀ p5]
      have w0 : 0 < w := by positivity
      have : h * r2 * w * (e * z3 / Z) ≤ h * r2 * w * (w / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  rw [total, sq_div_share _ _ _ he, sq_div_share _ _ _ he, sq_div_share _ _ _ he]
  have : w ^ 2 * (z1 * Z / e + z2 * Z / e + z3 * Z / e) = w ^ 2 * Z ^ 2 / e := by
    rw [hZ]; ring
  linarith

theorem root_sums {N : NumsFR} (hN : N.Ok) (q h : ℕ) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    ∑ i ∈ range h, ((1 + a + e) ^ 2 *
        ((h * N.lam' + N.n * q * N.r2) / (e * √(h * (h * N.lam' + N.n * q * N.r2)) / zFR N q h) +
          q * N.r2 / (e * (√N.r2 * √(h * q)) / zFR N q h) +
          i * N.r2 / (e * (√N.r2 * h / √2) / zFR N q h)) +
      (1 + a + e) * √N.r2 ^ 2) ≤ (1 + a + e) ^ 2 * zFR N q h ^ 2 / e := by
  obtain ⟨-, h2, h3, h4⟩ := hN
  have c0 : (0 : ℝ) ≤ N.cc := by exact_mod_cast h2
  have r0 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast h2.trans h3
  have b2 : (2 : ℝ) ≤ N.β := by exact_mod_cast h4
  refine share_sums _ _ a e _ q h r0 ?_ ha he rfl
  have l2 : 2 * (N.r2 : ℝ) ≤ N.lam' := by
    unfold NumsFR.lam'; push_cast; nlinarith
  have : (0 : ℝ) ≤ N.n * q * N.r2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

end Aggregate.Iop.Oracle.Flow
