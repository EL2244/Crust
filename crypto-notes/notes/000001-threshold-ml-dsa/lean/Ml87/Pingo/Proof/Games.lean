import Ml87.Pingo.Proof.Meets
import Ml87.Pingo.Proof.Rotations
/-! # Games 7 to 9 of proofs/pingo.md on the rows, in numbers -/
set_option exponentiation.threshold 400
noncomputable section
namespace Ml87.Pingo.Proof
open Finset Real _root_.Pingo JointTest Coin Scores Common

theorem spoilt_le {Γ : Family} {C h listed} {deal : PMF (Dealt Γ × Pair)} (fits : ∀ d ∈ deal.support, Fits Γ C h listed d.1 d.2) :
    JointTest.spoilt deal (Good Γ C h listed) ≤ 2⁻¹ ^ 290 := by
  have key : (mean (Common.unif (Rho × Mat)) fun a => mean deal fun d => ind ¬ Good Γ C h listed d.1 (a, d.2)) ≤
      mean (Common.unif Mat) fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A := by
    rw [mean_unif_prod]
    exact mean_le _ fun ρ _ => mean_mono _ fun A _ => mean_le _ fun d hd => ind_mono fun hn he => hn ⟨fits d hd, he⟩
  refine (ENNReal.toReal_mono (by simp) (key.trans JointTest.goodMatrices)).trans (le_of_eq ?_)
  simp

variable {r : Row} {Z α t : ℝ}
theorem factor_le : (figures r Z α t).k ≤ 1 + (1 / 2 ^ 86 + 1 / 2 ^ 107) := by
  norm_num [figures, cutFactor, cut, smoothFactor]
theorem one_le_factor : 1 ≤ (figures r Z α t).k := one_le_mul_of_one_le_of_one_le Scores.Proof.cut_ge Scores.Proof.smooth_ge
theorem factor_pow (h : r.active ≤ 17) : (figures r Z α t).k ^ r.active ≤ 1 + 2⁻¹ ^ 80 :=
  (pow_le_pow_right₀ one_le_factor h).trans ((pow_le_pow_left₀ (zero_le_one.trans one_le_factor) factor_le 17).trans (by norm_num))
/-- The tilt, the cut and smoothing over all attempts. -/
theorem tilt_le (h : r.active ≤ 17) (hZ : 1 ≤ Z) (lack : 2 ^ 72 * (Z - 1 + r.active / 2 ^ 86) ≤ 0.28) {a : ℕ} (ha : a ≤ 2 ^ 72) :
    (Z * (figures r Z α t).k ^ r.active) ^ a ≤ exp (0.28 + 17 / 2 ^ 35) := by
  have k0 : 0 ≤ (figures r Z α t).k := zero_le_one.trans one_le_factor
  have k1 : (figures r Z α t).k ≤ exp (1 / 2 ^ 86 + 1 / 2 ^ 107) := factor_le.trans (by rw [add_comm]; exact add_one_le_exp _)
  have z1 : Z ≤ exp (Z - 1) := by linarith [add_one_le_exp (Z - 1)]
  have h' : (r.active : ℝ) ≤ 17 := by exact_mod_cast h
  have a' : (a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have h0 : (0 : ℝ) ≤ r.active := Nat.cast_nonneg _
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul z1 (pow_le_pow_left₀ k0 k1 _) (by positivity) (exp_pos _).le) a).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul, exp_le_exp]
  refine (mul_le_mul_of_nonneg_right a' (by positivity [sub_nonneg.2 hZ])).trans ?_
  linarith
/-- The rounds and releases over all attempts. -/
theorem loop_le (h : r.active ≤ 17) {a : ℕ} (ha : a ≤ 2 ^ 72) :
    1 ≤ loopFactor (figures r Z α t) (2 ^ 18) ^ a ∧ loopFactor (figures r Z α t) (2 ^ 18) ^ a ≤ exp (20 / 2 ^ 36) := by
  have d : exp (-((2 ^ 18 : ℕ) : ℝ) / 1025) ≤ 2⁻¹ ^ 200 := by
    rw [show (2⁻¹ : ℝ) ^ 200 = exp (200 * -log 2) by
      rw [show (200 : ℝ) = (200 : ℕ) by norm_num, exp_nat_mul, exp_neg, exp_log two_pos], exp_le_exp]
    push_cast; linarith [log_two_lt_d9]
  have d0 := exp_pos (-((2 ^ 18 : ℕ) : ℝ) / 1025)
  have s0 := Scores.Proof.smooth_ge
  have s1 : smoothFactor (1 / 2 ^ 110) ≤ exp (1 / 2 ^ 108) :=
    le_trans (by norm_num [smoothFactor]) (add_one_le_exp _)
  have a' : (a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have p : (0 : ℝ) < 1 - exp (-((2 ^ 18 : ℕ) : ℝ) / 1025) := by linarith [show (2⁻¹ : ℝ) ^ 200 < 1 by norm_num]
  have one : 1 ≤ loopFactor (figures r Z α t) (2 ^ 18) := by
    rw [loopFactor, le_div_iff₀ p]
    linarith [one_le_pow₀ (n := r.active + 2) s0, show (figures r Z α t).η = 1 / 2 ^ 110 from rfl,
      show smoothFactor (figures r Z α t).η ^ ((figures r Z α t).h + 2) = smoothFactor (1 / 2 ^ 110) ^ (r.active + 2) from rfl]
  refine ⟨one_le_pow₀ one, ?_⟩
  have up : loopFactor (figures r Z α t) (2 ^ 18) ≤ exp (20 / 2 ^ 108) := by
    rw [loopFactor, div_le_iff₀ p]
    have e : smoothFactor (1 / 2 ^ 110) ^ (r.active + 2) ≤ exp (19 / 2 ^ 108) := by
      refine (pow_le_pow_right₀ s0 (show r.active + 2 ≤ 19 by omega)).trans ((pow_le_pow_left₀ (by linarith) s1 19).trans_eq ?_)
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    refine e.trans ?_
    rw [show (20 / 2 ^ 108 : ℝ) = 19 / 2 ^ 108 + 1 / 2 ^ 108 by ring, exp_add, mul_assoc]
    refine le_mul_of_one_le_right (exp_pos _).le ?_
    refine le_trans ?_ (mul_le_mul (add_one_le_exp _) (sub_le_sub_left d 1) (by norm_num) (exp_pos _).le)
    norm_num
  refine (pow_le_pow_left₀ (by linarith) up a).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact (mul_le_mul_of_nonneg_right a' (by positivity)).trans (by norm_num)

theorem core_of (forges : Forges) (lack : RowLack) (tail : RowTail) : Core := by
  intro Γ C h listed a s q m deal pass R α A hr hC rot fits hR ha a2 a28 calls T N
  obtain ⟨l, tl⟩ := fromRotations Γ C hr hC rot
  have sz := sized hr
  have a17 : Γ.row.active ≤ 17 := sz.active.2.trans sz.corrupt.2.2.2
  set Z := rowZ Γ.row + 2⁻¹ ^ 118
  set t := rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ) with ht
  have hZ : 1 ≤ Z := by simp only [Z, rowZ, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have t0 : 0 ≤ t := by simp only [t, rowTail]; positivity
  have mt := meets Γ C h listed Z α t hr hC hZ a2 a28 t0 l tl
  have F := forges T _ _ N deal pass R A q m sz.bits.1 sz.bits.2 mt (by norm_num [N]) hR calls
  have p0 : deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at hR
  have R0 : 0 ≤ R := by
    by_contra n
    linarith [mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 n).le]
  have sp := spoilt_le (deal := given deal pass) fun d hd => fits d (support_given_subset hd) (given_passes p0 hd)
  have kp := factor_pow (Z := Z) (α := α) (t := t) a17
  have k1 : (figures Γ.row Z α t).k ≤ 1 + 2⁻¹ ^ 80 := factor_le.trans (by norm_num)
  have k0 : 0 ≤ (figures Γ.row Z α t).k := zero_le_one.trans one_le_factor
  have tt : t ≤ 2⁻¹ ^ 202 + Γ.row.f * 2 ^ (-169.9 : ℝ) := add_le_add_left (tail _ hr).2.1 _
  have ti := tilt_le (α := α) (t := t) a17 hZ (lack _ hr).2 ha
  obtain ⟨l1, l2⟩ := loop_le (Z := Z) (α := α) (t := t) a17 ha
  set x := keyOnly (deal.map fun d => (h.seen d.1, d.2)) (T.forger N A)
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  set y := x + (q + 2 ^ 8 * (N.L + 2) * m + 4 : ℝ) ^ 2 / 2 ^ 513
  set y' := x + (q + 2 ^ 27 * m + 4 : ℝ) ^ 2 / 2 ^ 513
  have u0 : (0 : ℝ) < 2 ^ 513 := by positivity
  have L : (N.L : ℝ) = 2 ^ 18 := by simp only [N]; norm_num
  have yy : y ≤ y' := by
    simp only [y, y', L]
    generalize (2 : ℝ) ^ 513 = u at u0
    gcongr; norm_num
  have y0 : 0 ≤ R * y := mul_nonneg R0 (add_nonneg x0 (div_nonneg (sq_nonneg _) u0.le))
  have α0 : 0 < α := by linarith
  have e0 : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one α0]; linarith
  have fresh : freshTerm (figures Γ.row Z α t) N q m ≤ (1 + 2⁻¹ ^ 80) * a * ((q + 2 ^ 32 * (m + 2)) / 2 ^ 8000) := by
    have u0 : (0 : ℝ) < 2 ^ 8000 := by positivity
    rw [freshTerm, L]
    generalize (2 : ℝ) ^ 8000 = u at u0
    calc _ = (figures Γ.row Z α t).k * a * ((q + 2 ^ 13 * (2 ^ 18 + 2) * (m + 2)) / u) := by simp only [N]; ring
      _ ≤ _ := by gcongr; norm_num
  have rare : (N.a : ℝ) * (figures Γ.row Z α t).k ^ (figures Γ.row Z α t).h * (figures Γ.row Z α t).tail ≤
      (1 + 2⁻¹ ^ 80) * a * (2⁻¹ ^ 202 + Γ.row.f * 2 ^ (-169.9 : ℝ)) := by
    rw [mul_comm (N.a : ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg _)) tt t0 (by positivity)
  have moment : (figures Γ.row Z α t).M ^ ((N.s : ℝ) / (figures Γ.row Z α t).α) = exp (0.51 * s * α * eps ^ 2) := by
    show exp _ ^ ((s : ℝ) / α) = _
    rw [← exp_mul]; congr 1; field_simp
  have last : (loopFactor (figures Γ.row Z α t) N.L ^ N.a * R * y) ^ (1 - 1 / α) ≤ exp (20 / 2 ^ 36) * (R * y') ^ (1 - 1 / α) := by
    rw [mul_assoc, mul_rpow (zero_le_one.trans l1) y0]
    refine mul_le_mul (le_trans ?_ l2) (rpow_le_rpow y0 (mul_le_mul_of_nonneg_left yy R0) e0) (rpow_nonneg y0 _) (exp_pos _).le
    exact (rpow_le_rpow_of_exponent_le l1 (sub_le_self 1 (by positivity))).trans_eq (rpow_one _)
  refine F.trans (add_le_add ?_ ?_)
  · rw [add_assoc ((q + 2 ^ 32 * (m + 2) : ℝ) / _), mul_add (_ * (a : ℝ)), ← add_assoc]
    exact add_le_add (add_le_add sp fresh) rare
  · rw [moment]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right ti (exp_pos _).le) last (rpow_nonneg (by
      rw [mul_assoc]; exact mul_nonneg (zero_le_one.trans l1) y0) _) (by positivity)).trans ?_
    rw [← mul_assoc, ← exp_add, ← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (rpow_nonneg (y0.trans (mul_le_mul_of_nonneg_left yy R0)) _)
    linarith [show (0.28 + 17 / 2 ^ 35 + 20 / 2 ^ 36 : ℝ) ≤ 0.2801 by norm_num]

end Ml87.Pingo.Proof
