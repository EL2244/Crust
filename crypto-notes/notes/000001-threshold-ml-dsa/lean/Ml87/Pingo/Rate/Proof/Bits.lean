import Ml87.Pingo.Rate.Statement.Rate
import Ml87.Pingo.Proof.Numbers
import Ml87.Pingo.Proof.LiftSize.Rows
/-! # The loss in bits -/
set_option exponentiation.threshold 9000
noncomputable section
namespace Ml87.Pingo.Rate
open Real _root_.Pingo Coin Ml87.Pingo.Proof

theorem lastTerm_eq (ρ : Row) (R x : ℝ) : lastTerm ρ R x = exp (0.2801 + 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * eps ^ 2) *
    (R * (x + (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 27 * (2 ^ 80 : ℕ) + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / 2 ^ 15 : ℝ) := by
  have z : (0 : ℝ) ^ (1 - 1 / 2 ^ 15 : ℝ) = 0 := zero_rpow (by norm_num)
  simp only [lastTerm, capped, bound, zero_mul, z, mul_zero, add_zero, add_sub_cancel_left]
theorem power_le {w y : ℝ} (w0 : 0 ≤ w) (y0 : 2⁻¹ ^ 249 ≤ y) (le : w ≤ y) :
    exp (0.2801 + 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * eps ^ 2) * w ^ (1 - 1 / 2 ^ 15 : ℝ) ≤ 2 ^ (0.43 : ℝ) * y := by
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have p : w ^ (1 - 1 / 2 ^ 15 : ℝ) ≤ exp (0.00527) * y := by
    refine (rpow_le_rpow w0 le (by norm_num)).trans ?_
    rw [rpow_sub yp, rpow_one, div_eq_inv_mul, ← rpow_neg yp.le]
    refine mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_nonpos (by positivity) y0 (by norm_num)).trans ?_) yp.le
    rw [rpow_def_of_pos (by positivity), exp_le_exp, log_pow, log_inv]
    push_cast; linarith [log_two_lt_d9]
  have e : eps ^ 2 ≤ 1.52 / 2 ^ 86 := by
    rw [eps, ← rpow_natCast, ← rpow_mul two_pos.le]
    exact rpow_le_of_pow 5 (by norm_num) (-427) (by positivity) (by norm_num) (by norm_num)
  have t : 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * eps ^ 2 ≤ 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * (1.52 / 2 ^ 86) := by gcongr
  refine (mul_le_mul_of_nonneg_left p (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, rpow_def_of_pos two_pos]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) yp.le
  norm_num at t ⊢
  linarith [log_two_gt_d9]
/-- A key-only term of at most `g y`. -/
theorem last_le (ρ : Row) {R R' x y g bits : ℝ} (R0 : 0 ≤ R) (R1 : R ≤ R') (one : 1 ≤ R') (x0 : 0 ≤ x) (g1 : 1 ≤ g) (y0 : 2⁻¹ ^ 249 ≤ y) (hx : x ≤ g * y)
    (h : R' * (g + 0.004) ≤ 2 ^ (bits - 0.43)) : lastTerm ρ R x ≤ 2 ^ bits * y := by
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have c : (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 27 * (2 ^ 80 : ℕ) + 4) ^ 2 / 2 ^ 513 ≤ 0.004 * y :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left y0 (by norm_num))
  have c0 : 0 ≤ (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 27 * (2 ^ 80 : ℕ) + 4) ^ 2 / 2 ^ 513 := by positivity
  rw [lastTerm_eq, show bits = 0.43 + (bits - 0.43) by ring, rpow_add two_pos, mul_assoc (2 ^ _)]
  refine power_le (mul_nonneg R0 (add_nonneg x0 c0)) (y0.trans (le_mul_of_one_le_left yp.le (le_trans (by nlinarith) h))) ?_
  refine (mul_le_mul R1 (add_le_add hx c) (add_nonneg x0 c0) (by linarith)).trans ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h yp.le
theorem lift_le (ρ : Row) {a : ℝ × ℝ} {β l₀ lo hi lam bits R R' x : ℝ} (h : Lift.Loses a β l₀ lo hi) (hβ : 1 ≤ β) (R0 : 0 ≤ R) (R1 : R ≤ R') (one : 1 ≤ R')
    (l1 : lam ≤ 249) (h0 : 0 ≤ hi - (l₀ - lam) / β) (room : R' * 1.005 ≤ 2 ^ (bits - 0.43 - (hi - (l₀ - lam) / β))) (x0 : 0 ≤ x) (x1 : x ≤ 2 ^ (-lam)) :
    lastTerm ρ R (exp (2⁻¹ ^ 300) * (Lift.K a β).toReal ^ (1 / β) * x ^ (1 - 1 / β)) ≤ 2 ^ (bits - lam) := by
  have e : exp (2⁻¹ ^ 300 : ℝ) ≤ 1.001 := (exp_bound' (n := 1) (by positivity) (by norm_num) one_pos).trans (by norm_num)
  have b0 : 0 ≤ 1 - 1 / β := by rw [sub_nonneg, div_le_one (by linarith)]; exact hβ
  have k : (Lift.K a β).toReal ^ (1 / β) * (2 ^ (-lam)) ^ (1 - 1 / β) ≤ 2 ^ (hi - (l₀ - lam) / β) * 2 ^ (-lam) := by
    have := mul_le_mul_of_nonneg_right h.2 (rpow_nonneg zero_le_two ((l₀ - lam) * (1 - 1 / β)))
    rw [Lift.term, mul_assoc, ← rpow_mul zero_le_two, ← rpow_add two_pos, ← rpow_add two_pos] at this
    rw [← rpow_mul zero_le_two, ← rpow_add two_pos]
    rwa [show -l₀ * (1 - 1 / β) + (l₀ - lam) * (1 - 1 / β) = -lam * (1 - 1 / β) by ring,
      show hi - l₀ + (l₀ - lam) * (1 - 1 / β) = hi - (l₀ - lam) / β + -lam by ring] at this
  generalize hi - (l₀ - lam) / β = u at h0 room k
  have u1 : (1 : ℝ) ≤ 2 ^ u := one_le_rpow one_le_two h0
  rw [sub_eq_add_neg bits, rpow_add two_pos]
  refine last_le ρ R0 R1 one (by positivity) (g := 1.001 * 2 ^ u) (by linarith) ?_ ?_ ?_
  · rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul e ((mul_le_mul_of_nonneg_left (rpow_le_rpow x0 x1 b0) (by positivity)).trans k) (by positivity) (by norm_num)
  · rw [show bits - 0.43 = bits - 0.43 - u + u by ring, rpow_add two_pos]
    nlinarith [mul_le_mul_of_nonneg_right room (zero_le_one.trans u1), mul_nonneg (zero_le_one.trans one) (sub_nonneg.2 u1)]
theorem floor_le : ∀ r ∈ rows, ∀ x, capped r.1 0 x ≤ 2 ^ (-94.8 : ℝ) := by
  intro r hr x
  have f8 : (r.1.f : ℝ) ≤ 8 := by
    have := (sized (r := r.1) (b := r.2) hr).corrupt
    exact_mod_cast (by omega : r.1.f ≤ 8)
  have z : (0 : ℝ) ^ (1 - 1 / 2 ^ 15 : ℝ) = 0 := zero_rpow (by norm_num)
  simp only [capped, bound, zero_mul, z, mul_zero, add_zero]
  refine le_trans ?_ (le_rpow_of_pow (y := 1.075 / 2 ^ 95) 5 (by norm_num) (-474) (by norm_num) (by norm_num))
  have e : (2 : ℝ) ^ (-169.9 : ℝ) ≤ 1.072 / 2 ^ 170 := rpow_le_of_pow 10 (by norm_num) (-1699) (by positivity) (by norm_num) (by norm_num)
  have c : (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 32 * ((2 ^ 80 : ℕ) + 2)) / 2 ^ 8000 ≤ 2⁻¹ ^ 202 := by
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (show _ ≤ (2 : ℝ) ^ 257 by norm_num) ?_
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have c0 : 0 ≤ (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 32 * ((2 ^ 80 : ℕ) + 2)) / 2 ^ 8000 := by positivity
  generalize (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 32 * ((2 ^ 80 : ℕ) + 2)) / 2 ^ 8000 = u at c c0
  have : (1 + 2⁻¹ ^ 80) * ((2 ^ 72 : ℕ) : ℝ) * (u + 2⁻¹ ^ 202 + r.1.f * 2 ^ (-169.9 : ℝ)) ≤
      (1 + 2⁻¹ ^ 80) * ((2 ^ 72 : ℕ) : ℝ) * (2⁻¹ ^ 202 + 2⁻¹ ^ 202 + 8 * (1.072 / 2 ^ 170)) := by gcongr
  exact (add_le_add_right this _).trans (by norm_num)
theorem root {y e d : ℝ} (n : ℕ) (hn : n ≠ 0) (m : ℤ) (hd : d * n = m) (h : y ^ n ≤ (2 : ℝ) ^ m) (le : d ≤ e) : y ≤ 2 ^ e :=
  (le_rpow_of_pow n hn m hd h).trans (rpow_le_rpow_of_exponent_le one_le_two le)
theorem inBits : InBits := by
  obtain ⟨k1, k2, k3⟩ := Lift.Size.keys
  obtain ⟨k4, -⟩ := Lift.Size.shape
  have nums : ∀ x ∈ rated, 0 ≤ x.2 ∧ x.2 ≤ 4.54 ∧ (x.1.2 ≠ (1, 0.663) → x.2 ≤ 1.4) ∧ (x.1.2 = (2.7, 2.03) → x.2 ≤ 1.4) ∧ (x.1.2 = (3, 2.55) → x.2 ≤ 1.31) ∧
    (x.1.2 = (3.6, 3.1) → x.2 ≤ 1.21) := by decide +kernel
  have up {a b : ℚ} {c : ℝ} (h : a ≤ b) (e : (b : ℝ) = c) : (a : ℝ) ≤ c := e ▸ Rat.cast_le.2 h
  refine ⟨floor_le, fun x y x0 xy y0 => ⟨fun ρ R R0 R1 => last_le ρ R0 R1 (by norm_num) x0 le_rfl y0 (by rwa [one_mul])
    (le_rpow_of_pow 100 (by norm_num) 77 (by norm_num) (by norm_num)), fun z hz => ?_⟩, fun z hz => ?_⟩ <;> obtain ⟨r0, r1, r2, r3, r4, r5⟩ := nums z hz <;>
    have r0' : (0 : ℝ) ≤ z.2 := by exact_mod_cast r0
  · split_ifs with c
    · exact last_le _ r0' (up r1 (c := 4.54) (by norm_num)) (by norm_num) (by positivity) (g := 1 + 2⁻¹ ^ 14) (by norm_num) y0 (by gcongr)
        (le_rpow_of_pow 100 (by norm_num) 227 (by norm_num) (by norm_num))
    · exact last_le _ r0' (up (r2 c) (c := 1.4) (by norm_num)) (by norm_num) (by positivity) (g := 1 + 2⁻¹ ^ 14) (by norm_num) y0 (by gcongr)
        (le_rpow_of_pow 2 (by norm_num) 1 (by norm_num) (by norm_num))
  have c1 : ((((2.7 : ℚ), (2.03 : ℚ)).1 : ℝ), (((2.7 : ℚ), (2.03 : ℚ)).2 : ℝ)) = (2.7, 2.03) := by norm_num
  have c2 : ((((3 : ℚ), (2.55 : ℚ)).1 : ℝ), (((3 : ℚ), (2.55 : ℚ)).2 : ℝ)) = (3.0, 2.55) := by norm_num
  have c3 : ((((3.6 : ℚ), (3.1 : ℚ)).1 : ℝ), (((3.6 : ℚ), (3.1 : ℚ)).2 : ℝ)) = (3.6, 3.1) := by norm_num
  simp only [lifts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  rw [c1, c2, c3]
  refine ⟨fun e lam l0 l1 x => lift_le _ k1 (by norm_num) r0' (up (r3 e) (c := 1.4) (by norm_num)) (by norm_num) (by linarith)
      (by rw [div_eq_mul_inv, show (7.7 : ℝ)⁻¹ = 10 / 77 by norm_num]; linarith) (root 2 two_ne_zero 1 (d := 0.5) (by norm_num) (by norm_num)
      (by rw [div_eq_mul_inv, show (7.7 : ℝ)⁻¹ = 10 / 77 by norm_num]; linarith)),
    fun e lam l0 l1 x => lift_le _ k2 (by norm_num) r0' (up (r4 e) (c := 1.31) (by norm_num)) (by norm_num) (by linarith) (by linarith) (root 5 (by norm_num) 2 (d := 0.4) (by norm_num) (by norm_num) (by linarith)),
    fun e lam l0 l1 x => lift_le _ k3 (by norm_num) r0' (up (r5 e) (c := 1.21) (by norm_num)) (by norm_num) (by linarith) (by linarith) (root 10 (by norm_num) 3 (d := 0.3) (by norm_num) (by norm_num) (by linarith)),
    fun e lam l0 l1 x => lift_le _ k4 (by norm_num) r0' (up (r3 e) (c := 1.4) (by norm_num)) (by norm_num) (by linarith)
      (by rw [div_eq_mul_inv, show (5.8 : ℝ)⁻¹ = 5 / 29 by norm_num]; linarith) (root 2 two_ne_zero 1 (d := 0.5) (by norm_num) (by norm_num)
      (by rw [div_eq_mul_inv, show (5.8 : ℝ)⁻¹ = 5 / 29 by norm_num]; linarith)),
    fun e lam l0 l1 x => lift_le _ k2 (by norm_num) r0' (up (r4 e) (c := 1.31) (by norm_num)) (by norm_num) (by linarith) (by linarith) (root 5 (by norm_num) 2 (d := 0.4) (by norm_num) (by norm_num) (by linarith)),
    fun e lam l0 l1 x => lift_le _ k3 (by norm_num) r0' (up (r5 e) (c := 1.21) (by norm_num)) (by norm_num) (by linarith) (by linarith) (root 100 (by norm_num) 29 (d := 0.29) (by norm_num) (by norm_num) (by linarith))⟩
end Ml87.Pingo.Rate
