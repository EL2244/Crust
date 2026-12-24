import EarnedNearer.Witness.ControlClaims
import EarnedNearer.Proof.Cond
import RimeCapped.Proof.BasicsGrid
import Common.Smoothing.Proof.Character
/-! # Controls for the masked sum -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open scoped ENNReal Matrix

/-- The constants of both controls. -/
def toy : Choice :=
  { ζ := 1 / 4, ε := 1 / 2 ^ 30, δ := 0, ζ' := 1 / 4, g0 := 1, a := 2, R := 2, Γ0 := 0, d0 := 0, p := 0, piece := 0, nonce := 0, finer := 0 }
theorem toy_fit : Fit toy 1 (exp 130) 2 2 := by
  refine ⟨?_, ⟨one_lt_exp_iff.2 (by norm_num), le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  norm_num [toy]
theorem root_quarter : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
theorem toy_en : toy.en ≤ 4 := by
  have t : (gaussianReal 0 1).real {z : ℝ | 1 * √(1 / 4) < |z|} ≤ 1 := measureReal_le_one
  have e : exp (1 / 4 * 1 ^ 2 / (2 * (1 - 1 / 4))) ≤ 3 := (exp_le_exp.2 (by norm_num)).trans exp_one_lt_three.le
  show (1 + (1 / 2 ^ 30 * exp (1 / 4 * 1 ^ 2 / (2 * (1 - 1 / 4))) +
    (1 + 1 / 2 ^ 30) * (gaussianReal 0 1).real {z : ℝ | 1 * √(1 / 4) < |z|}) / √(1 / 4)) / (1 - 1 / 2 ^ 30) ≤ 4
  generalize (gaussianReal 0 1).real _ = x at t ⊢
  rw [root_quarter, div_le_iff₀ (by norm_num)]
  linarith
theorem toy_en_nonneg : 0 ≤ toy.en := by
  show 0 ≤ (1 + (1 / 2 ^ 30 * exp (1 / 4 * 1 ^ 2 / (2 * (1 - 1 / 4))) +
    (1 + 1 / 2 ^ 30) * (gaussianReal 0 1).real {z : ℝ | 1 * √(1 / 4) < |z|}) / √(1 / 4)) / (1 - 1 / 2 ^ 30 : ℝ)
  exact div_nonneg (by positivity) (by norm_num)
theorem toy_clip {ν : ℝ} (h : ν ^ 2 ≤ 100) : toy.clip (exp 130) ν ≤ 1 / 100 := by
  set b := ν / √(1 - 1 / 4) with hb
  have b2 : b ^ 2 = ν ^ 2 * (4 / 3) := by rw [hb, div_pow, sq_sqrt (by norm_num)]; ring
  have e (z : ℝ) : toy.wide (exp 130) ν z = b * z + (ν ^ 2 / 2 - 130) := by
    show ν * z / √(1 - 1 / 4) + ν ^ 2 / 2 - log (exp 130) = _
    rw [log_exp, hb]; ring
  have m : ∫ z, max (toy.wide (exp 130) ν z) 0 ∂gaussianReal 0 1 ≤ exp (-13) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => le_max_right _ _)
      ((integrable_exp_mul_gaussianReal b).mul_const (exp (ν ^ 2 / 2 - 130))) (ae_of_all _ fun z => ?_)).trans ?_
    · show max _ 0 ≤ exp (b * z) * _
      rw [e, ← exp_add]
      exact max_le (by linarith [add_one_le_exp (b * z + (ν ^ 2 / 2 - 130))]) (exp_pos _).le
    · have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) b
      simp only [mgf, id] at this
      rw [integral_mul_const, this, ← exp_add, exp_le_exp, b2]
      push_cast
      linarith
  have x : exp (-13 : ℝ) ≤ 1 / 400 := by
    have : (400 : ℝ) ≤ exp 13 := by
      rw [show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 13)
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) this
  show toy.en * (_ + exp 130 * 0) ≤ _
  rw [mul_zero, add_zero]
  exact (mul_le_mul toy_en (m.trans x) (integral_nonneg fun z => le_max_right _ _) (by norm_num)).trans (by norm_num)
theorem toy_gamma {ν : ℝ} (h : ν ^ 2 ≤ 100) : exp (gamma toy 1 (exp 130) 2 2 ν) ≤ 1.03 := by
  have c := toy_clip h
  have g : gamma toy 1 (exp 130) 2 2 ν ≤ first toy (exp 130) ν := by
    unfold gamma; split_ifs; exacts [min_le_left _ _, le_rfl]
  refine (exp_le_exp.2 g).trans ?_
  have l := exp_le_exp.2 (log_le_log (by norm_num : (0 : ℝ) < 99 / 100) (by linarith : 99 / 100 ≤ 1 - toy.clip (exp 130) ν))
  rw [exp_log (by norm_num)] at l
  show exp (-2 * log _) ≤ _
  generalize log _ = y at l ⊢
  rw [show -2 * y = -(y + y) by ring, exp_neg, exp_add, inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith

theorem weighted_apply {α : Type} [Inhabited α] {f : α → ℝ} (h0 : ∑' x, ENNReal.ofReal (f x) ≠ 0) (h1 : ∑' x, ENNReal.ofReal (f x) ≠ ⊤) (x : α) :
    weighted f x = .ofReal (f x) / ∑' x, ENNReal.ofReal (f x) := by
  rw [weighted, dif_pos ⟨h0, h1⟩, PMF.normalize_apply, div_eq_mul_inv]
theorem phi_unit (V : ℝ) (x : Unit → ℝ) : phi (fun _ => V) x = dens V (x ()) := by simp [phi]
theorem len_unit {V : ℝ} (hV : 0 < V) : len (fun _ : Unit => V) (fun _ => 1 / 2) ^ 2 = 1 / (4 * V) := by
  rw [len, sq_sqrt (by positivity)]; simp; ring
/-- The ideal draw at the shift 1/2 gives each point and its mirror image the same mass. -/
theorem ideal_le {V : ℝ} (hV : 0 < V) (y : Unit → ℤ) : weighted (fun y : Unit → ℤ => dens V (y () + 1 / 2)) y ≤ 1 / 2 := by
  have s : Summable fun y : Unit → ℤ => dens V (y () + 1 / 2) := by
    have := (summable_dens hV (-(1 / 2))).comp_injective (Equiv.funUnique Unit ℤ).injective
    simpa only [sub_neg_eq_add, Function.comp_def, Equiv.funUnique_apply] using this
  have t : ∑' y : Unit → ℤ, ENNReal.ofReal (dens V (y () + 1 / 2)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => dens_nonneg _ _) s]; exact ENNReal.ofReal_ne_top
  have z : ∑' y : Unit → ℤ, ENNReal.ofReal (dens V (y () + 1 / 2)) ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (dens_pos hV _)).trans_le (ENNReal.le_tsum (f := fun y : Unit → ℤ => .ofReal (dens V (y () + 1 / 2))) y)).ne'
  have ne : y ≠ fun _ => -1 - y () := fun h => by have := congrFun h (); omega
  have two := ENNReal.sum_le_tsum (f := fun y : Unit → ℤ => ENNReal.ofReal (dens V (y () + 1 / 2))) {y, fun _ => -1 - y ()}
  rw [sum_pair ne, show (((-1 - y () : ℤ) : ℝ) + 1 / 2) = -(y () + 1 / 2) by push_cast; ring, dens_neg, ← two_mul] at two
  rw [weighted_apply z t]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div (2 : ℝ≥0∞), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
  exact two
/-- If the real draw gives 0 with a chance of 10/11 or more, the bound fails. -/
theorem fails {V : ℝ} (hV : 1 / 400 ≤ V) (p : (Unit → ℤ) → ℝ) (hp : .ofReal (10 / 11) ≤ weighted (fun y : Unit → ℤ => dens V (y ()) * p y) 0) :
    Fails (t := 2) 0 (fun _ => V) toy 1 (exp 130) 2 0 (fun _ _ => 1 / 2) fun _ => p := by
  have V0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have n : len (fun _ : Unit => V) (fun _ => 1 / 2) ^ 2 ≤ 100 := by rw [len_unit V0, div_le_iff₀ (by positivity)]; linarith
  have g := toy_gamma n
  have all (y : Unit → ℤ) : (0 : Matrix Empty Unit Fq) *ᵥ red y = 0 := Subsingleton.elim _ _
  unfold Fails sumOf
  simp only [Pi.zero_apply, if_pos (all _), phi_unit, Fin.sum_univ_two]
  set P := weighted fun y : Unit → ℤ => dens V (y ()) * p y
  set Q := weighted fun y : Unit → ℤ => dens V (y () + 1 / 2)
  have lo : ENNReal.ofReal (10 / 11) ^ 2 ≤ ((fun y : Fin 2 → Unit → ℤ => y 0 + y 1) <$> each 2 fun _ => P) 0 := by
    rw [map_eq_mean]
    refine le_trans ?_ (ENNReal.le_tsum 0)
    beta_reduce
    rw [each_apply, Fin.prod_univ_two, ind_pos (by simp), mul_one, sq]
    exact mul_le_mul' hp hp
  have hi : ((fun y : Fin 2 → Unit → ℤ => y 0 + y 1) <$> each 2 fun _ => Q) 0 ≤ 1 / 2 := by
    rw [map_eq_mean]
    simp only [each, mean_bind', mean_pure']
    refine mean_le _ fun a _ => ?_
    simp only [Fin.cons_zero, Fin.cons_one, add_eq_zero_iff_neg_eq, eq_comm (a := -a), mean_ind_eq]
    exact ideal_le V0 _
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  show _ < _ ^ (2 : ℝ) / _ ^ (2 - 1 : ℝ)
  rw [show (2 - 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
  refine lt_of_lt_of_le ?_ (ENNReal.div_le_div (pow_le_pow_left' lo 2) hi)
  rw [one_div (2 : ℝ≥0∞), div_eq_mul_inv _ (2⁻¹ : ℝ≥0∞), inv_inv, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity), exp_add]
  exact (mul_le_mul g g (exp_pos _).le (by norm_num)).trans_lt (by norm_num)
theorem half_clip {V : ℝ} (hV : 1 / 400 ≤ V) : toy.clip (exp 130) (len (fun _ : Unit => V) fun _ => 1 / 2) ≤ 1 / 2 := by
  have V0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  exact (toy_clip (by rw [len_unit V0, div_le_iff₀ (by positivity)]; linarith)).trans (by norm_num)

theorem needsBand : NeedsBand := by
  let r := min 1 (exp (theta (fun _ : Unit => (100 : ℝ)) (exp 130) (fun _ => 1 / 2) 0))
  have r0 : 0 < r := lt_min one_pos (exp_pos _)
  refine ⟨0, fun _ => 100, toy, 1, exp 130, 2, 2, toy_fit, fun _ => by norm_num, ?_, 0, fun _ _ => 1 / 2,
    fun _ y => if y = 0 then r else 0, fun _ => half_clip (by norm_num), fun _ y => ?_, fun _ => ⟨0, r0.trans_eq (if_pos rfl).symm⟩,
    fails (by norm_num) _ ?_⟩
  · have u : (0 : ℝ) < 1 / 4 * 100 := by norm_num
    show epsM _ (fun _ => dualVar (1 / 4 * 100)) ≤ 1 / 2 ^ 30
    rw [epsM, Fintype.sum_unique, Fintype.prod_unique, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
      Smoothing.th_zero (Smoothing.dualVar_pos u), Smoothing.dualVar_dualVar u, add_sub_cancel_left]
    exact (Smoothing.eps_le_of_ten_le (by norm_num)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
  · beta_reduce
    split_ifs with h
    · exact ⟨r0.le, h ▸ le_rfl⟩
    · exact ⟨le_rfl, (lt_min one_pos (exp_pos _)).le⟩
  · have s : ∑' y : Unit → ℤ, ENNReal.ofReal (dens 100 (y ()) * if y = 0 then r else 0) =
        .ofReal (dens 100 ((0 : Unit → ℤ) ()) * if (0 : Unit → ℤ) = 0 then r else 0) :=
      tsum_eq_single 0 fun y h => by rw [if_neg h, mul_zero, ENNReal.ofReal_zero]
    have z : ENNReal.ofReal (dens 100 ((0 : Unit → ℤ) ()) * if (0 : Unit → ℤ) = 0 then r else 0) ≠ 0 := by
      rw [if_pos rfl]; exact (ENNReal.ofReal_pos.2 (mul_pos (dens_pos (by norm_num) _) r0)).ne'
    rw [weighted_apply (s ▸ z) (s ▸ ENNReal.ofReal_ne_top), s, ENNReal.div_self z ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_le_one.2 (by norm_num)

theorem needsGood : NeedsGood := by
  let p : (Unit → ℤ) → ℝ := fun y => min 1 (exp (theta (fun _ : Unit => (1 / 400 : ℝ)) (exp 130) (fun _ => 1 / 2) y))
  have p0 (y) : 0 ≤ p y := (lt_min one_pos (exp_pos _)).le
  refine ⟨0, fun _ => 1 / 400, toy, 1, exp 130, 2, 2, toy_fit, fun _ => by norm_num, 0, fun _ _ => 1 / 2,
    fun _ => p, fun _ => half_clip le_rfl, fun _ y => ⟨p0 y, (sub_zero _).le, le_rfl⟩, fails le_rfl _ ?_⟩
  have V0 : (0 : ℝ) < 1 / 400 := by norm_num
  set c := dens (1 / 400) 0 with hc
  have c0 : 0 < c := dens_pos V0 _
  have d (x : ℝ) : dens (1 / 400) x = c * exp (-(200 * x ^ 2)) := by
    rw [hc, RimeCapped.dens, RimeCapped.dens, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  have top : dens (1 / 400) ((0 : Unit → ℤ) ()) * p 0 = c * exp (-180) := by
    have : theta (fun _ : Unit => (1 / 400 : ℝ)) (exp 130) (fun _ => 1 / 2) 0 = -180 := by
      rw [theta, phi_unit, phi_unit, d, d, mul_left_comm, mul_div_mul_left _ _ c0.ne', ← exp_add, ← exp_sub, log_exp]
      norm_num
    simp only [p, this, min_eq_right (exp_le_one_iff.2 (by norm_num : (-180 : ℝ) ≤ 0))]
    simp [hc]
  have u0 : 0 < 100 / π ^ 2 := by positivity
  have eu (k : ℝ) : 2 * π ^ 2 * (100 / π ^ 2) * k = 200 * k := by field_simp; ring
  have rest : Smoothing.eps (100 / π ^ 2) ≤ exp (-180) / 10 := by
    refine (Smoothing.eps_le u0).trans ?_
    rw [show 2 * π ^ 2 * (100 / π ^ 2) = 200 by simpa using eu 1, show (-200 : ℝ) = -180 + -20 by norm_num, exp_add]
    have a : exp (-20 : ℝ) ≤ 1 / 40 := by
      have : (40 : ℝ) ≤ exp 20 := by
        rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, exp_nat_mul]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 20)
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) this
    have b : exp (-180 : ℝ) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    have := exp_pos (-180); have := exp_pos (-20)
    generalize exp (-180 : ℝ) = x at *
    generalize exp (-20 : ℝ) = y at *
    have xy : x * y ≤ 1 / 40 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have sum : ∑' y : Unit → ℤ, ENNReal.ofReal (dens (1 / 400) (y ()) * p y) ≤ .ofReal (11 / 10 * (c * exp (-180))) := by
    have e0 (k : ℤ) : 0 ≤ if k = 0 then 0 else exp (-(2 * π ^ 2 * (100 / π ^ 2) * (k : ℝ) ^ 2)) := by split_ifs; exacts [le_rfl, (exp_pos _).le]
    have others : ∑' y : Unit → ℤ, (if y = 0 then 0 else ENNReal.ofReal (dens (1 / 400) (y ()) * p y)) ≤
        .ofReal (c * Smoothing.eps (100 / π ^ 2)) := by
      rw [Smoothing.eps, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg c0.le (e0 k))
        ((Smoothing.summable_eps u0).mul_left c), ← (Equiv.funUnique Unit ℤ).tsum_eq]
      refine ENNReal.tsum_le_tsum fun y => ?_
      split_ifs with h h'
      · exact zero_le
      · exact zero_le
      · exact absurd (funext fun _ => ‹_›) h
      · rw [eu, d]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    rw [ENNReal.tsum_eq_add_tsum_ite 0, top]
    refine (add_le_add_right (le_of_eq_of_le (tsum_congr fun y => by congr) others) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg c0.le (show 0 ≤ Smoothing.eps (100 / π ^ 2) from tsum_nonneg e0))]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_left rest c0.le])
  have w0 : 0 < c * exp (-180) := by positivity
  have z : ∑' y : Unit → ℤ, ENNReal.ofReal (dens (1 / 400) (y ()) * p y) ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (top ▸ w0)).trans_le
      (ENNReal.le_tsum (f := fun y : Unit → ℤ => .ofReal (dens (1 / 400) (y ()) * p y)) 0)).ne'
  rw [weighted_apply z (ne_top_of_le_ne_top ENNReal.ofReal_ne_top sum), top]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_left sum _)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
end EarnedNearer.Witness
