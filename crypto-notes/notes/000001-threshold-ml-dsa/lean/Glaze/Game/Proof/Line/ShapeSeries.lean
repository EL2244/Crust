import Glaze.Game.Proof.Line.Plan
/-! # The mean of the tilt by its series -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Shape
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal

/-- The mean of `exp (l y)`. -/
def mgf (l : ℝ) : ℝ := ∫ y, exp (l * y) ∂Qty.bare

theorem exp96 : exp 96 ≤ 2 ^ 139 := by
  have := Prem.exp_nat_le 96
  rw [Nat.cast_ofNat] at this
  exact this.trans (by norm_num)
theorem mul_le95 {l y : ℝ} (h0 : 0 ≤ l) (h4 : l ≤ 4) (hy : |y| ≤ 23.6) : |l * y| ≤ 95 := by
  rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg y]
theorem one_le_mgf {l : ℝ} (h : 0 ≤ l) : 1 ≤ mgf l := by
  have i : Integrable (fun y : ℝ => y) Qty.bare := Qty.integrable_bare continuous_id
  calc (1 : ℝ) ≤ ∫ y, (l * y + 1) ∂Qty.bare := by
        rw [integral_add (i.const_mul l) (integrable_const _), integral_const_mul]
        simpa using mul_nonneg h Qty.bare_facts.2.1
    _ ≤ _ := integral_mono (Qty.integrable_bare (by fun_prop)) (Qty.integrable_bare (by fun_prop)) fun y => add_one_le_exp _
theorem mgf_le {l : ℝ} (h0 : 0 ≤ l) (h4 : l ≤ 4) : mgf l ≤ 2 ^ 139 :=
  calc _ ≤ ∫ _, (2 : ℝ) ^ 139 ∂Qty.bare := integral_mono_ae (Qty.integrable_bare (by fun_prop)) (integrable_const _)
        (Qty.bare_bound.mono fun y hy => (exp_le_exp.2 (by linarith [(abs_le.1 (mul_le95 h0 h4 hy)).2])).trans exp96)
    _ = _ := by simp
theorem exp_near {a b : ℝ} (ha : a ≤ 96) (hb : b ≤ 96) : |exp a - exp b| ≤ 2 ^ 139 * |a - b| := by
  have := Cost.Leak.exp_lip (sub_nonneg.2 ha) (sub_nonneg.2 hb)
  rw [show 96 - a - (96 - b) = -(a - b) by ring, abs_neg] at this
  rw [show exp a - exp b = exp 96 * (exp (-(96 - a)) - exp (-(96 - b))) by rw [mul_sub, ← exp_add, ← exp_add]; ring_nf,
    abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul exp96 this (abs_nonneg _) (by positivity)
theorem mgf_lip {a b : ℝ} (a0 : 0 ≤ a) (a4 : a ≤ 4) (b0 : 0 ≤ b) (b4 : b ≤ 4) : |mgf a - mgf b| ≤ 2 ^ 144 * |a - b| := by
  rw [mgf, mgf, ← integral_sub (Qty.integrable_bare (by fun_prop)) (Qty.integrable_bare (by fun_prop)), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2 ^ 144 * |a - b|) (Qty.bare_bound.mono fun y hy => ?_)).trans (by simp)
  refine (exp_near (by linarith [(abs_le.1 (mul_le95 a0 a4 hy)).2]) (by linarith [(abs_le.1 (mul_le95 b0 b4 hy)).2])).trans ?_
  rw [← sub_mul, abs_mul]
  nlinarith [abs_nonneg (a - b), mul_le_mul_of_nonneg_left hy (abs_nonneg (a - b))]

theorem rest (w : ℝ) (n : ℕ) : |exp w - ∑ k ∈ range n, w ^ k / k.factorial| ≤ |w| ^ n / n.factorial * exp |w| := by
  have := (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w n).trans (Qty.exp_rest (norm_nonneg _) n)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1; push_cast; rfl
def coef (k : ℕ) : ℝ := (∫ y, (4 * y) ^ k ∂Qty.bare) / k.factorial
theorem coef_nonneg (k : ℕ) : 0 ≤ coef k := by
  have := Qty.halfMoment_pos k
  simp only [coef, mul_pow, integral_const_mul, Qty.bare_moment]
  positivity
theorem tail_le {n : ℕ} (h : 95 ^ n * 2 ^ 139 * 2 ^ 350 ≤ n.factorial) : (95 : ℝ) ^ n / n.factorial * 2 ^ 139 ≤ 2⁻¹ ^ 350 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos), inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast h
theorem series_near {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) : |mgf (4 * z) - ∑ k ∈ range 512, coef k * z ^ k| ≤ 2⁻¹ ^ 350 := by
  have e : ∑ k ∈ range 512, coef k * z ^ k = ∫ y : ℝ, ∑ k ∈ range 512, (4 * z * y) ^ k / k.factorial ∂Qty.bare := by
    rw [integral_finsetSum _ fun k _ => Qty.integrable_bare (by fun_prop)]
    refine sum_congr rfl fun k _ => ?_
    rw [coef, ← integral_div, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y => by simp only [mul_pow]; ring)
  have n := tail_le (by decide +kernel : 95 ^ 512 * 2 ^ 139 * 2 ^ 350 ≤ Nat.factorial 512)
  generalize 512 = N at *
  rw [e, mgf, ← integral_sub (Qty.integrable_bare (by fun_prop)) (Qty.integrable_bare (by fun_prop)), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2⁻¹ ^ 350) (Qty.bare_bound.mono fun y hy => ?_)).trans
    (by rw [probReal_univ, mul_one])
  have w := mul_le95 (l := 4 * z) (by linarith) (by linarith) hy
  refine (rest _ _).trans (le_trans ?_ n)
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) w _) (Nat.cast_nonneg _))
    ((exp_le_exp.2 (by linarith)).trans exp96) (exp_pos _).le (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))

/-- Horner's rule loses two units a step. -/
theorem horner {c : ℕ → ℝ} {a : ℕ → ℕ} {z : ℝ} {w T : ℕ} (T0 : 0 < T) (hw : (w : ℝ) = T * z) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h : ∀ k, |a k - T * c k| ≤ 1) (L : List ℕ) :
    |((L.foldr (fun k s => a k + s * w / T) 0 : ℕ) : ℝ) - T * L.foldr (fun k s => c k + s * z) 0| ≤ 2 * L.length := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.foldr_cons, List.length_cons]
    generalize L.foldr (fun k s => a k + s * w / T) 0 = s at *
    generalize L.foldr (fun k s => c k + s * z) 0 = r at *
    have d := Cost.Leak.div_lower (s * w) T T0
    have S0 : (0 : ℝ) < T := Nat.cast_pos.2 T0
    rw [Nat.cast_mul, hw, show (s : ℝ) * (T * z) / T = s * z by field_simp] at d
    have k1 := abs_le.1 (h k)
    have k2 : |(s - T * r) * z| ≤ 2 * L.length := by
      rw [abs_mul, abs_of_nonneg z0]; exact (mul_le_of_le_one_right (abs_nonneg _) z1).trans ih
    rw [abs_le] at k2 ⊢
    rw [Nat.cast_add (a k), Nat.cast_add_one]
    constructor <;> linarith [d.1, d.2, k1.1, k1.2, k2.1, k2.2]
theorem foldr_range (c : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    ∀ i, (List.range' i n).foldr (fun k s => c k + s * z) 0 = ∑ k ∈ range n, c (i + k) * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i
    rw [List.range'_succ, List.foldr_cons, ih, sum_range_succ', sum_mul, add_comm]
    simp only [add_zero, pow_zero, mul_one, pow_succ, mul_assoc, add_assoc, add_comm 1]
theorem fix_toNat {k : ℕ} {x : ℝ} (h : 0 ≤ x) : |((fix k x).toNat : ℝ) - 2 ^ k * x| ≤ 1 := by
  have p : 0 ≤ fix k x := Int.floor_nonneg.2 (by positivity)
  have e : ((fix k x).toNat : ℝ) = fix k x := by exact_mod_cast Int.toNat_of_nonneg p
  have a := Int.floor_le (2 ^ k * x); have b := Int.lt_floor_add_one (2 ^ k * x)
  rw [e, fix, abs_le]; constructor <;> linarith

theorem massBy_near {l : ℕ} {t : ℝ} (hl : l ≤ 2 ^ 642) (t0 : 0 ≤ t) (t4 : t ≤ 4) (h : |(l : ℝ) / 2 ^ 640 - t| ≤ 2⁻¹ ^ 610) :
    |(massBy l : ℝ) / 2 ^ 640 - mgf t| ≤ 2⁻¹ ^ 300 := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (l / 4 : ℕ) / 2 ^ 640 := ⟨_, rfl⟩
  have d := Cost.Leak.div_lower l 4 (by norm_num)
  have l1 : (l : ℝ) ≤ 2 ^ 642 := by exact_mod_cast hl
  rw [Nat.cast_ofNat] at d
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; linarith [d.2]
  have a := horner (c := coef) (a := coefAt) (w := l / 4) (T := 2 ^ 640) (z := z) (by positivity)
    (by rw [hz, Cost.Leak.cast640]; field_simp) z0 z1 (fun k => by rw [Cost.Leak.cast640]; exact fix_toNat (coef_nonneg k)) (List.range 512)
  rw [Cost.Leak.cast640, List.length_range, List.range_eq_range' (n := 512), foldr_range, ← List.range_eq_range'] at a
  simp only [zero_add] at a
  have b := series_near z0 z1
  have c := mgf_lip (a := 4 * z) (by linarith) (by linarith) t0 t4
  have e : |4 * z - t| ≤ 2⁻¹ ^ 609 := by
    rw [abs_le] at h ⊢
    rw [hz]; constructor <;> linarith [d.1, d.2]
  change |(massBy l : ℝ) - _| ≤ _ at a
  generalize ∑ k ∈ range 512, coef k * z ^ k = s at *
  rw [Nat.cast_ofNat] at a
  rw [abs_le] at a b ⊢
  have c := abs_le.1 (c.trans (mul_le_mul_of_nonneg_left e (by positivity)))
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end Glaze.Game.Line.Shape
