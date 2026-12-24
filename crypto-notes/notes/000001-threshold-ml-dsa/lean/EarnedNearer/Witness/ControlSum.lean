import EarnedNearer.Witness.Control
import Common.Tools.GaussTail
/-! # A control: the bound needs the sum -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open scoped ENNReal Matrix

theorem mean_exp_mul (b c : ℝ) : ∫ z, exp (b * z) * c ∂gaussianReal 0 1 = exp (b ^ 2 / 2) * c := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) b
  simp only [mgf, id] at this
  rw [integral_mul_const, this]
  simp
theorem mean_ramp (c b : ℝ) {l : ℝ} (hl : 1 ≤ l) : ∫ z, max (c + b * z) 0 ∂gaussianReal 0 1 ≤ exp (l * c + (l * b) ^ 2 / 2) := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal (l * b)).mul_const (exp (l * c))) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · show max _ 0 ≤ exp (l * b * z) * _
    rw [← exp_add, show l * b * z + l * c = l * (c + b * z) by ring]
    generalize c + b * z = y
    rcases le_total y 0 with h | h
    · rw [max_eq_right h]; exact (exp_pos _).le
    · rw [max_eq_left h]; nlinarith [add_one_le_exp (l * y)]
  · rw [mean_exp_mul, ← exp_add, add_comm]
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le n

/-- The constants of this control. -/
def fine : Choice := { toy with ζ' := 1 / 100 }
theorem fine_fit : Fit fine 1 (exp (61 / 2)) 2 2 := by
  refine ⟨?_, ⟨one_lt_exp_iff.2 (by norm_num), le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  norm_num [fine, toy]
theorem fine_en_le {ζ : ℝ} (h : ζ * 1 ^ 2 / (2 * (1 - ζ)) ≤ 1) : 0 ≤ ({ fine with ζ := ζ } : Choice).en ∧ ({ fine with ζ := ζ } : Choice).en ≤ 12 := by
  have t : (gaussianReal 0 1).real {z : ℝ | 1 * √(1 / 100) < |z|} ≤ 1 := measureReal_le_one
  have e : exp (ζ * 1 ^ 2 / (2 * (1 - ζ))) ≤ 3 := (exp_le_exp.2 h).trans exp_one_lt_three.le
  have r : √(1 / 100 : ℝ) = 1 / 10 := by rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have f : ({ fine with ζ := ζ } : Choice).en = (1 + (1 / 2 ^ 30 * exp (ζ * 1 ^ 2 / (2 * (1 - ζ))) +
    (1 + 1 / 2 ^ 30) * (gaussianReal 0 1).real {z : ℝ | 1 * √(1 / 100) < |z|}) / √(1 / 100)) / (1 - 1 / 2 ^ 30) := rfl
  rw [f]
  refine ⟨div_nonneg (by positivity) (by norm_num), ?_⟩
  generalize (gaussianReal 0 1).real _ = x at t ⊢
  rw [r, div_le_iff₀ (by norm_num)]
  linarith
theorem fine_wide (z : ℝ) : fine.wide (exp (61 / 2)) 1 z = -30 + 1 / √(1 - 1 / 100) * z := by
  show 1 * z / √(1 - 1 / 100) + 1 ^ 2 / 2 - log (exp (61 / 2)) = _
  rw [log_exp]; ring
theorem slope_sq : (1 / √(1 - 1 / 100 : ℝ)) ^ 2 = 100 / 99 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
theorem fine_clip : fine.clip (exp (61 / 2)) 1 ≤ 1 / 2 ^ 20 := by
  have m := mean_ramp (-30) (1 / √(1 - 1 / 100)) le_rfl
  rw [one_mul, one_mul, slope_sq] at m
  have x : exp (-30 + 100 / 99 / 2 : ℝ) ≤ 1 / 2 ^ 29 := by
    refine (exp_le_exp.2 (by norm_num : _ ≤ -((29 : ℕ) : ℝ))).trans ?_
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (two_pow_le_exp 29)
  show fine.en * (_ + exp (61 / 2) * 0) ≤ _
  simp only [mul_zero, add_zero, fine_wide]
  exact (mul_le_mul (fine_en_le (ζ := 1 / 4) (by norm_num)).2 (m.trans x) (integral_nonneg fun z => le_max_right _ _) (by norm_num)).trans
    (by norm_num)
theorem fine_pair : pairMean fine (exp (61 / 2)) 2 1 ≤ exp (-296) ^ 2 := by
  set s := 1 / √(1 - 1 / 100 : ℝ)
  set b := s * √(1 / 2) with hb
  have b2 : b ^ 2 = 50 / 99 := by rw [hb, mul_pow, slope_sq, sq_sqrt (by norm_num)]; norm_num
  have e (u z : ℝ) : fine.wide (exp (61 / 2)) 1 (√(1 / (2 : ℕ)) * u + √(1 - 1 / (2 : ℕ)) * z) = -30 + b * u + b * z := by
    rw [fine_wide, Nat.cast_ofNat, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hb]; ring
  simp only [pairMean, e]
  refine (integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
    ((integrable_exp_mul_gaussianReal (40 * b)).mul_const (exp (-1200 + 400 * b ^ 2))) (ae_of_all _ fun u => ?_)).trans ?_
  · refine (pow_le_pow_left₀ (integral_nonneg fun z => le_max_right _ _) (mean_ramp (-30 + b * u) b (l := 20) (by norm_num)) 2).trans_eq ?_
    show _ = exp (40 * b * u) * _
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  · rw [mean_exp_mul, sq (exp _), ← exp_add, ← exp_add, exp_le_exp, mul_pow, b2]
    norm_num
theorem fine_gamma : gamma fine 1 (exp (61 / 2)) 2 2 1 ≤ 6912 * exp (-296) ^ 2 := by
  have c := fine_clip
  have l := one_sub_inv_le_log_of_pos (show 0 < 1 - fine.clip (exp (61 / 2)) 1 by linarith)
  have i : (1 - fine.clip (exp (61 / 2)) 1)⁻¹ ≤ 1 + 1 / 2 ^ 19 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    exact le_trans (by norm_num) (sub_le_sub_left c 1)
  have f : ((2 : ℕ) : ℝ) * first fine (exp (61 / 2)) 1 ≤ 1 / 2 ^ 10 := by
    show ((2 : ℕ) : ℝ) * (-2 * log _) ≤ _
    push_cast
    linarith
  rw [gamma, if_pos f]
  refine (min_le_right _ _).trans ?_
  obtain ⟨e0, e1⟩ := fine_en_le (ζ := 2 * (1 / 4)) (by norm_num)
  have n : norm2 fine 1 (exp (61 / 2)) 2 1 = ((1 + 1 / 2 ^ 30) / (1 - 1 / 2 ^ 30)) ^ 4 * ({ fine with ζ := 2 * (1 / 4) } : Choice).en *
      √(pairMean fine (exp (61 / 2)) 2 1) := by
    show _ + _ * 0 * _ * _ = _
    rw [mul_zero, zero_mul, zero_mul, add_zero]
    rfl
  have r : √(pairMean fine (exp (61 / 2)) 2 1) ≤ exp (-296) := sqrt_le_iff.2 ⟨(exp_pos _).le, fine_pair⟩
  have n1 : norm2 fine 1 (exp (61 / 2)) 2 1 ≤ 2 * 12 * exp (-296) := by
    rw [n]
    exact mul_le_mul (mul_le_mul (by norm_num) e1 e0 zero_le_two) r (sqrt_nonneg _) (by norm_num)
  have n2 := pow_le_pow_left₀ (by rw [n]; positivity) n1 2
  have x : exp (1 / 2 ^ 10 : ℝ) ≤ 3 := (exp_le_exp.2 (by norm_num)).trans exp_one_lt_three.le
  show ((2 : ℕ) : ℝ) * 2 ^ 2 / 2 * _ * _ ≤ _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left x (by positivity)) n2 (sq_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem needsSum : NeedsSum := by
  have V0 : (0 : ℝ) < 100 := by norm_num
  have M0 := exp_pos (61 / 2)
  let θ := theta (fun _ : Unit => (100 : ℝ)) (exp (61 / 2)) fun _ => 10
  let p : (Unit → ℤ) → ℝ := fun y => min 1 (exp (θ y))
  have p0 (y) : 0 ≤ p y := (lt_min one_pos (exp_pos _)).le
  have ν : len (fun _ : Unit => (100 : ℝ)) (fun _ => 10) = 1 := by norm_num [len]
  refine ⟨0, fun _ => 100, fine, 1, exp (61 / 2), 2, 2, fine_fit, fun _ => V0, ?_, 0, fun _ _ => 10, fun _ => p,
    fun _ => ?_, fun _ y => ⟨p0 y, (sub_zero _).le, le_rfl⟩, ?_⟩
  · have u : (0 : ℝ) < 1 / 4 * 100 := by norm_num
    show epsM _ (fun _ => dualVar (1 / 4 * 100)) ≤ 1 / 2 ^ 30
    rw [epsM, Fintype.sum_unique, Fintype.prod_unique, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
      Smoothing.th_zero (Smoothing.dualVar_pos u), Smoothing.dualVar_dualVar u, add_sub_cancel_left]
    exact (Smoothing.eps_le_of_ten_le (by norm_num)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
  · show fine.clip _ (len (fun _ : Unit => (100 : ℝ)) fun _ => 10) ≤ _
    rw [ν]
    exact fine_clip.trans (by norm_num)
  have all (y : Unit → ℤ) : (0 : Matrix Empty Unit Fq) *ᵥ red y = 0 := Subsingleton.elim _ _
  simp only [Pi.zero_apply, if_pos (all _), phi_unit, Fin.sum_univ_two, ν]
  -- The weights, their sums, and the point y₀ at which θ = 2.
  have d (y : ℝ) : dens 100 (y + 10) = dens 100 y * exp (-y / 10 - 1 / 2) := by
    rw [RimeCapped.dens, RimeCapped.dens, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  have hθ (y : Unit → ℤ) : θ y = -y () / 10 - 31 := by
    simp only [θ, theta, phi_unit]
    rw [d, mul_comm (exp _), mul_div_mul_left _ _ (dens_pos V0 _).ne', ← exp_sub, log_exp]
    ring
  have sm (u : ℝ) : Summable fun y : Unit → ℤ => dens 100 (y () + u) := by
    have := (summable_dens V0 (-u)).comp_injective (Equiv.funUnique Unit ℤ).injective
    simpa only [sub_neg_eq_add, Function.comp_def, Equiv.funUnique_apply] using this
  set F : (Unit → ℤ) → ℝ≥0∞ := fun y => .ofReal (dens 100 (y () + 10)) with hF
  set W : (Unit → ℤ) → ℝ≥0∞ := fun y => .ofReal (dens 100 (y ()) * p y) with hW
  have F2 : ∑' y, F y ≤ .ofReal 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => dens_nonneg _ _) (sm 10)]
    have h := (abs_le.1 (Smoothing.char_sum_zero_sub V0 (-10))).2
    rw [Smoothing.th_zero (Smoothing.dualVar_pos V0), Smoothing.dualVar_dualVar V0, ← (Equiv.funUnique Unit ℤ).tsum_eq] at h
    have e := (Smoothing.eps_le_of_ten_le (u := 100) (by norm_num)).trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
    simp only [sub_neg_eq_add] at h
    exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.1 h).trans (by linarith))
  have F0 : ∑' y, F y ≠ 0 := ((ENNReal.ofReal_pos.2 (dens_pos V0 _)).trans_le (ENNReal.le_tsum (f := F) 0)).ne'
  have Ft := ne_top_of_le_ne_top ENNReal.ofReal_ne_top F2
  have Wt : ∑' y, W y ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum fun y => ?_).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => dens_nonneg _ _) (sm 0)).symm)
    rw [add_zero]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (dens_nonneg _ _) (min_le_left _ _))
  have half : ∑' y, F y ≤ .ofReal (2 * exp (61 / 2)) * ∑' y, W y := by
    have up (y : Unit → ℤ) (h : -10 ≤ y ()) : F y = .ofReal (exp (61 / 2)) * W y := by
      have h' : (-10 : ℝ) ≤ y () := by exact_mod_cast h
      simp only [hF, hW, p, hθ]
      rw [min_eq_right (exp_le_one_iff.2 (by linarith)), ← ENNReal.ofReal_mul M0.le, d, mul_left_comm, ← exp_add]
      congr 3
      ring
    have flip : ∑' y, W y = ∑' y : Unit → ℤ, W fun _ => -20 - y () := by
      rw [← (Equiv.subLeft fun _ : Unit => (-20 : ℤ)).tsum_eq]
      rfl
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, two_mul]
    nth_rewrite 2 [flip]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rcases le_total (-10) (y ()) with h | h
    · exact (up y h).le.trans le_self_add
    · refine le_trans (le_of_eq ?_) (((up (fun _ => -20 - y ()) (by show -10 ≤ -20 - y (); omega)).le.trans le_add_self))
      simp only [hF]
      rw [← RimeCapped.dens_neg]
      congr 2
      push_cast
      ring
  have W0 : ∑' y, W y ≠ 0 := fun h => F0 (nonpos_iff_eq_zero.1 (by rwa [h, mul_zero] at half))
  set P := weighted fun y : Unit → ℤ => dens 100 (y ()) * p y
  set Q := weighted fun y : Unit → ℤ => dens 100 (y () + 10)
  let y0 : Unit → ℤ := fun _ => -330
  have f0 : exp (-512) / 26 ≤ dens 100 (y0 () + 10) := by
    rw [RimeCapped.dens, show -(((y0 () : ℤ) : ℝ) + 10) ^ 2 / (2 * 100) = -512 by norm_num [y0]]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩)
  have q0 : exp (-512) / 52 ≤ (Q y0).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (Q.apply_ne_top _)).1 ?_
    rw [weighted_apply F0 Ft, show exp (-512) / 52 = exp (-512) / 26 / 2 by ring, ENNReal.ofReal_div_of_pos two_pos]
    exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal f0) F2
  have pq : (P y0).toReal ≤ 0.3 * (Q y0).toReal := by
    have e : exp (-2 : ℝ) ≤ 0.15 := by
      have := exp_one_gt_d9
      rw [show (-2 : ℝ) = -(1 + 1) by norm_num, exp_neg, exp_add, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have w : ENNReal.ofReal (2 * exp (61 / 2)) * W y0 ≤ .ofReal 0.3 * F y0 := by
      simp only [hF, hW]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), d,
        show -((y0 () : ℤ) : ℝ) / 10 - 1 / 2 = 65 / 2 by norm_num [y0], show (61 / 2 : ℝ) = 65 / 2 + -2 by norm_num, exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have a := mul_le_of_le_one_right (dens_nonneg 100 (y0 ())) (min_le_left 1 (exp (θ y0)))
      have b := mul_le_mul e a (mul_nonneg (dens_nonneg _ _) (p0 y0)) (by norm_num)
      nlinarith [exp_pos (65 / 2)]
    have k : P y0 ≤ .ofReal 0.3 * Q y0 := by
      rw [weighted_apply W0 Wt, weighted_apply F0 Ft, ← mul_div_assoc,
        ← ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (by positivity : 0 < 2 * exp (61 / 2))).ne' ENNReal.ofReal_ne_top]
      exact ENNReal.div_le_div w half
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 0.3)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top _)) k
  -- The event that the first nonce is not y₀.
  have ev (R : PMF (Unit → ℤ)) : (each 2 fun _ => R).toOuterMeasure {x | x 0 ≠ y0} = .ofReal (1 - (R y0).toReal) := by
    have h := mean_ind_add_not R (· = y0)
    rw [mean_ind_eq] at h
    rw [← mean_ind, Gauss.mean_each_coord (fun _ => R) 0 fun y => ind (y ≠ y0), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (R.apply_ne_top _), ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq (R.apply_ne_top _) ((add_comm _ _).trans h)
  refine lt_of_not_ge fun h => ?_
  have k := (event_rpow_le_renyi (a := 2) one_lt_two (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) {x | x 0 ≠ y0}).trans
    (mul_le_mul_left h _)
  have P1 : (P y0).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using P.coe_le_one y0)
  have Q1 : (Q y0).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Q.coe_le_one y0)
  rw [ev, ev, show (2 - 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (sub_nonneg.2 P1),
    ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_pos _).le (sub_nonneg.2 Q1))] at k
  have g := fine_gamma
  have s : exp (-296 : ℝ) ^ 2 ≤ exp (-512) / 2 ^ 80 := by
    rw [sq, ← exp_add, show (-296 + -296 : ℝ) = -512 - (80 : ℕ) by norm_num, exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (two_pow_le_exp 80)
  have x1 : exp (-512 : ℝ) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have x0 := exp_pos (-512)
  generalize gamma _ _ _ _ _ _ = γ at g k
  generalize exp (-512 : ℝ) = x at *
  have y1 : γ + γ ≤ x / 2 ^ 60 := by linarith
  have b : exp (γ + γ) ≤ 1 + x / 2 ^ 59 := by
    have a := (abs_le.1 (abs_exp_sub_one_le (x := x / 2 ^ 60) (by rw [abs_of_pos (by positivity)]; linarith))).2
    rw [abs_of_pos (by positivity)] at a
    linarith [exp_le_exp.2 y1]
  have P0 : 0 ≤ (P y0).toReal := ENNReal.toReal_nonneg
  have Q0 : 0 ≤ (Q y0).toReal := ENNReal.toReal_nonneg
  generalize (P y0).toReal = u at *
  generalize (Q y0).toReal = r at *
  nlinarith [mul_le_mul_of_nonneg_right b (sub_nonneg.2 Q1), mul_nonneg x0.le Q0, sq_nonneg u]
end EarnedNearer.Witness
