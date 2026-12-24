import MoulinMajority.AnyDepth.Proof.Priced
noncomputable section
namespace MoulinMajority.AnyDepth
open _root_.Real
set_option exponentiation.threshold 6000

/-- A bound from bounds on the count of calls, on their product with the depth and on the square roots. -/
theorem bound_le {q d h n x Q D X a b c e f g r T : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (hq : q ≤ Q) (hD : d * q ≤ D) (hx : x ≤ X)
    (s : 0 ≤ h ∧ 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ r)
    (t : D / 2 ^ 256 ≤ a ^ 2 ∧ 2 * D * n / 2 ^ 512 ≤ b ^ 2 ∧ (2 * Q + (2 * h + n)) / 2 ^ 512 ≤ b ^ 2 ∧ 18 * D ≤ c ^ 2 ∧ 6 * (2 * h + n) ≤ e ^ 2 ∧
      (2 * h + n) / 2 ^ 310 ≤ f ^ 2 ∧ 2 * D / 2 ^ 310 ≤ g ^ 2 ∧
      X + ((4 * h + 5 * n) / 2 ^ 256 + 11 * ((8 * c + e) ^ 2 * ((3 * Q + (2 * h + n)) * (1 / 2 ^ 512))) + 2 * (f + 2 * g) ^ 2) ≤ r ^ 2 ∧
      (4 * a + 6 * b + b + r) ^ 2 ≤ T) : bound q d h n x ≤ T := by
  obtain ⟨h0, n0, a0, b0, c0, e0, f0, g0, r0⟩ := s
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := t
  have Q0 := q0.trans hq
  have u1 : √(d * q / 2 ^ 256) ≤ a := root_le a0 (le_trans (by gcongr) t1)
  have u2 : √(2 * d * q * n / 2 ^ 512) ≤ b := root_le b0 (le_trans (by rw [mul_assoc 2 d]; gcongr) t2)
  have u3 : √((2 * q + (2 * h + n)) / 2 ^ 512) ≤ b := root_le b0 (le_trans (by gcongr) t3)
  have u4 : √(2 * (3 * d) * (3 * q)) ≤ c := root_le c0 (le_trans (by linarith) t4)
  have u5 : √(6 * (2 * h + n)) ≤ e := root_le e0 t5
  have u6 : √((2 * h + n) / 2 ^ 310) ≤ f := root_le f0 t6
  have u7 : √(2 * d * q / 2 ^ 310) ≤ g := root_le g0 (le_trans (by rw [mul_assoc 2 d]; gcongr) t7)
  have u8 : √(x + guessed q d h n) ≤ r := root_le r0 (le_trans (by unfold guessed Mix.price; gcongr) t8)
  unfold bound searched
  exact le_trans (by gcongr) t9

theorem split : Split := fun q d h n x q0 h0 n0 x0 =>
  split_root (by unfold searched; positivity) (by unfold guessed Mix.price; positivity) x0
theorem quantumValues : QuantumValues := by
  refine ⟨bound_le (a := 1 / 2 ^ 44) (b := 1 / 2 ^ 94) (c := 5 * 2 ^ 84) (e := 2 ^ 79) (f := 1 / 2 ^ 78) (g := 1 / 2 ^ 70) (r := 0.8 / 2 ^ 50)
      (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ?_ ?_,
    bound_le (a := 1 / 2 ^ 32) (b := 1 / 2 ^ 82) (c := 5 * 2 ^ 96) (e := 2 ^ 79) (f := 1 / 2 ^ 78) (g := 1 / 2 ^ 58) (r := 1 / 2 ^ 50)
      (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ?_ ?_,
    bound_le (a := 1 / 2 ^ 16) (b := 1 / 2 ^ 66) (c := 5 * 2 ^ 112) (e := 2 ^ 79) (f := 1 / 2 ^ 78) (g := 1 / 2 ^ 42) (r := 1 / 2 ^ 40)
      (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ?_ ?_,
    fun q d q0 hq d0 hD => bound_le (a := 1 / 2 ^ 33) (b := 1 / 2 ^ 83) (c := 5 * 2 ^ 95) (e := 2 ^ 97) (f := 1 / 2 ^ 59) (g := 1 / 2 ^ 59)
      (r := 0.71 / 2 ^ 32) q0 d0 hq hD le_rfl ?_ ?_⟩
  all_goals norm_num [own]
theorem besideSearch : BesideSearch := fun x => by
  obtain ⟨a, b, -, c⟩ := quantumValues
  have s (q d h x₀ : ℝ) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (x0 : 0 ≤ x₀) (u : x₀ ≤ x) := split q d h (own (2 ^ 64)) x q0 h0 (Nat.cast_nonneg _) (x0.trans u)
  exact ⟨fun u => beside (s _ _ _ _ (by norm_num) (by norm_num) (by norm_num) u) a u (by norm_num) (by norm_num),
    fun u => beside (s _ _ _ _ (by norm_num) (by norm_num) (by norm_num) u) b u (by norm_num) (by norm_num),
    fun q d q0 hq d0 hD u => beside (s _ _ _ _ q0 (by norm_num) (by norm_num) u) (c q d q0 hq d0 hD) u (by norm_num) (by norm_num)⟩

theorem guessed_zero {h n : ℝ} (c0 : 0 ≤ 2 * h + n) :
    guessed 0 0 h n = (4 * h + 5 * n) / 2 ^ 256 + 66 * (2 * h + n) ^ 2 / 2 ^ 512 + 2 * (2 * h + n) / 2 ^ 310 := by
  simp only [guessed, Mix.price, mul_zero, zero_div, sqrt_zero, zero_add, add_zero]
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]; ring
theorem classicalValues : ClassicalValues := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [guessed_zero (by positivity)] <;> norm_num [own]

theorem voidRange : VoidRange := fun q d h n x hq => by
  have a : 1 / 4 ≤ √(d * q / 2 ^ 256) := le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith [show ((1 : ℝ) / 4) ^ 2 * 2 ^ 256 = 2 ^ 252 by norm_num])
  unfold bound searched
  exact one_le_pow₀ (by linarith [sqrt_nonneg (2 * d * q * n / 2 ^ 512), sqrt_nonneg ((2 * q + (2 * h + n)) / 2 ^ 512), sqrt_nonneg (x + guessed q d h n)])
end MoulinMajority.AnyDepth
