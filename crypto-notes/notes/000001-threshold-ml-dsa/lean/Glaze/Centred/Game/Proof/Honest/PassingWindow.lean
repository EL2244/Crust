import Glaze.Centred.Game.Proof.Figures.HonestLack
import Glaze.Centred.Game.Proof.Figures.Derived
-- A copy of `Glaze.Game.Proof.Honest.PassingWindow` for lists of rows, files and three widths.
/-! # The mass of the window under the sum of all honest scores and the coin -/
noncomputable section
namespace Glaze.Game.Run.Passing
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Prem Prem.Grid Qty Qty.Honest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {h : ℕ}

/-! ## Rows -/
theorem rows_rate : ∀ ρ ∈ rows, (1 ≤ ρ.T' ∧ ρ.T' ≤ 25) ∧ (1751 ≤ ρ.level ∧ ρ.level ≤ 5930) ∧ 148 * ρ.T' * (ρ.bt ^ 2 + 1) ≤ 10 ^ 6 * ρ.level ∧
    10 * ρ.level + 51900 ≤ 6931 * ρ.chain ∧ 354 ≤ ρ.bt ∧ ρ.chain ≤ 23 := by decide +kernel
theorem level_mem (r : ρ ∈ rows) : (1.751 : ℝ) ≤ ρ.level / 1000 ∧ (ρ.level / 1000 : ℝ) ≤ 5.93 := by
  have a : (1751 : ℝ) ≤ ρ.level := by exact_mod_cast (rows_rate ρ r).2.1.1
  have b : (ρ.level : ℝ) ≤ 5930 := by exact_mod_cast (rows_rate ρ r).2.1.2
  constructor <;> linarith
theorem B_low (r : ρ ∈ rows) : 0.035 ≤ ρ.B := by
  have a : (354 : ℝ) ≤ ρ.bt := by exact_mod_cast (rows_rate ρ r).2.2.2.2.1
  linarith [(B_near r).1]
/-- The variance of the sum of the scores is small beside the start of the window. -/
theorem spread_le (r : ρ ∈ rows) : 14.8 * spread ρ ρ.T' ≤ ρ.level / 1000 := by
  have a : (148 : ℝ) * ρ.T' * (ρ.bt ^ 2 + 1) ≤ 10 ^ 6 * ρ.level := by exact_mod_cast (rows_rate ρ r).2.2.1
  have b := pow_le_pow_left₀ (by linarith [B_low r]) (B_near r).2 2
  have u : unit ^ 2 ≤ 1 / 10 ^ 10 := (pow_le_pow_left₀ Grid.unit_mem.1.le Grid.unit_mem.2 2).trans (by norm_num)
  have c : ρ.B ^ 2 + s2 ≤ (ρ.bt ^ 2 + 1) / 10 ^ 8 := by unfold s2; nlinarith
  have := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg ρ.T' : (0 : ℝ) ≤ ρ.T')
  rw [spread]; linarith
theorem exp_le_rel {x y : ℝ} (k : ℕ) (e : x ≤ y - k) : exp x ≤ 0.368 ^ k * exp y :=
  (exp_le_exp.2 (by linarith)).trans (((exp_add (-k) y).trans_le (mul_le_mul_of_nonneg_right (exp_neg_le k) (exp_pos _).le)))
theorem start_near (ρ : Row) : ρ.level / 1000 - 1 / 10 ^ 12 ≤ ρ.start * unit ∧ ρ.start * unit ≤ ρ.level / 1000 + 1 / 10 ^ 12 := by
  obtain ⟨a, b⟩ := Honest.units_near (ρ.level / 1000)
  rw [Row.start]
  constructor <;> linarith [unit_near.2]
theorem exp_small {x : ℝ} (e : x ≤ 1 / 10 ^ 6) : exp x ≤ 1.000002 :=
  (exp_le_exp.2 e).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
theorem exp_window : 0.03 ≤ exp (-(Row.window * unit)) ∧ exp (-(Row.window * unit)) ≤ 0.0303 := by
  obtain ⟨a, b⟩ := Honest.units_near 3.5
  have u := unit_near.2
  have e : exp 3.5 ^ 2 = exp 1 ^ 7 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have l : 33.1 ≤ exp 3.5 := le_of_sq_le_sq (e ▸ le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7)) (exp_pos _).le
  have l' : exp 3.5 ≤ 33.2 := le_of_sq_le_sq (e ▸ (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 7).trans (by norm_num)) (by norm_num)
  have p := exp_pos (-(Row.window * unit))
  have m : exp (-(Row.window * unit)) * exp 3.5 = exp (3.5 - Row.window * unit) := by rw [← exp_add]; congr 1; ring
  have m₁ := add_one_le_exp (3.5 - Row.window * unit)
  have m₂ := exp_small (x := 3.5 - Row.window * unit) (by rw [Row.window]; linarith)
  rw [Row.window] at *
  constructor <;> nlinarith

/-! ## Moments of up to 25 scores -/
theorem mgf_free (ν : Measure ℝ) [IsProbabilityMeasure ν] (le : ∀ n, freeMass ρ.B ν n ≤ .ofReal 1.0001 * freeMass ρ.B (chiLaw 257) n)
    (h25 : h ≤ 25) {s : ℝ} (hs : s ≤ 100) :
    mean (freeSum ρ ν h) (fun x => weigh s x.1) ≤ .ofReal (1.003 * exp (spread ρ h * (s ^ 2 - s) / 2)) := by
  have one : ∑' n, freeMass ρ.B ν n * weigh s n ≤ .ofReal (1.0001 * (1.00001 * exp ((ρ.B ^ 2 + s2) * (s ^ 2 - s) / 2))) := by
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (le n) _).trans ?_
    simp only [mul_assoc (ENNReal.ofReal 1.0001)]
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := 1.0001) (by norm_num)]
    exact mul_le_mul_right ((mgf_chi ρ.B s).trans (factor_exp hs _)) _
  rw [mgf_freeSum]
  refine (pow_le_pow_left' one h).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← mul_assoc, mul_pow, ← exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ((pow_le_pow_right₀ (by norm_num) h25).trans (by norm_num)) (le_of_eq ?_)
    (exp_pos _).le (by norm_num))
  rw [spread]; congr 1; ring

/-! ## The ideal mass of the window -/
/-- The window on the integers. -/
def Spans (ρ : Row) (v : ℤ) : Prop := ρ.start ≤ v ∧ v < ρ.start + Row.window
theorem tsum_range (f : ℤ → ℝ≥0∞) (a : ℤ) (w : ℕ) : ∑' v, f v * ind (a ≤ v ∧ v < a + w) = ∑ i ∈ range w, f (a + i) := by
  induction w with
  | zero => simp [ind_neg]
  | succ w ih =>
    rw [sum_range_succ, ← ih, ← tsum_ite_eq (a + w) f, ← ENNReal.tsum_add]
    refine tsum_congr fun v => ?_
    split_ifs with e
    · rw [e, ind_pos (by omega), ind_neg (by omega), mul_zero, mul_one, zero_add]
    · rw [add_zero]; exact congrArg _ (ind_congr (by omega))
/-- The ideal masses are exponential. -/
theorem top_mem (r : ρ ∈ rows) (v : ℤ) : .ofReal (0.9999 * (unit * exp (-(v * unit)))) ≤ top ρ ρ.T' v ∧
    top ρ ρ.T' v ≤ .ofReal (1.0001 * (unit * exp (-(v * unit)))) := by
  obtain ⟨⟨t1, t2⟩, -⟩ := rows_rate ρ r
  have : Nonempty (Fin ρ.T') := ⟨⟨0, t1⟩⟩
  obtain ⟨e, he, w⟩ := comb_sum (ι := Fin ρ.T') (f := fun _ => freeMass ρ.B (chiLaw 257)) (k := 1) (fun _ => 0) (fun _ => ρ.B ^ 2)
    (fun _ => pow_le_pow_left₀ (by norm_num) (by linarith [B_low r]) 2)
    (fun _ n => by simpa only [zero_add, ← freeMass_chi] using Within.refl _) v
  rw [← uncut_eq, Fintype.card_fin, sum_const_zero, zero_add, sub_eq_add_neg, exp_add] at w
  replace w : Within (.ofReal 1.000001) (top ρ ρ.T' v) _ := w.mono (by
    rw [one_mul, factor_eq, ← pow_mul, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (((pow_le_pow_left₀ (by positivity) (show _ ≤ (1 + 1 / 10 ^ 8 : ℝ) by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) (show _ ≤ 50 by omega))).trans (by norm_num)))
  have e1 := abs_le.1 (he.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two (show (-40.5 : ℝ) ≤ -(20 : ℕ) by norm_num)).trans
    (show _ ≤ (1 / 10 ^ 6 : ℝ) by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)))
  have l := abs_le.1 combFigures'.2.2.1
  have t : (ρ.T' : ℝ) ≤ 25 := by exact_mod_cast t2
  have u : unit ^ 2 ≤ 1 / 10 ^ 10 := (pow_le_pow_left₀ Grid.unit_mem.1.le Grid.unit_mem.2 2).trans (by norm_num)
  have x1 : 1 ≤ exp (ρ.T' * unit ^ 2 / 24) := one_le_exp (by positivity)
  have x2 := exp_small (x := ρ.T' * unit ^ 2 / 24) (by nlinarith [sq_nonneg unit])
  have p := mul_pos Grid.unit_mem.1 (exp_pos (-(v * unit)))
  have y1 : 0.99999 * 1 * 0.99999 ≤ level combTable * exp (ρ.T' * unit ^ 2 / 24) * (1 + e) :=
    mul_le_mul (mul_le_mul (by linarith) x1 (by norm_num) (by linarith)) (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have y2 : level combTable * exp (ρ.T' * unit ^ 2 / 24) * (1 + e) ≤ 1 * 1.000002 * 1.000001 :=
    mul_le_mul (mul_le_mul (by linarith) x2 (by linarith) (by norm_num)) (by linarith) (by linarith) (by norm_num)
  refine ⟨(ENNReal.mul_le_mul_iff_right (a := .ofReal 1.000001) (by simp; norm_num) ENNReal.ofReal_ne_top).1 (le_trans ?_ w.2), w.1.trans ?_⟩ <;>
    rw [← ENNReal.ofReal_mul (by norm_num)] <;> refine ENNReal.ofReal_le_ofReal ?_
  · nlinarith [mul_le_mul_of_nonneg_left y1 p.le]
  · nlinarith [mul_le_mul_of_nonneg_left y2 p.le]
theorem top_window (r : ρ ∈ rows) : .ofReal (0.9695 * exp (-(ρ.level / 1000))) ≤ ∑' v, top ρ ρ.T' v * ind (Spans ρ v) ∧
    ∑' v, top ρ ρ.T' v * ind (Spans ρ v) ≤ .ofReal (0.9702 * exp (-(ρ.level / 1000))) := by
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Row.window by linarith [window_mem.1])
  obtain ⟨y1, y2⟩ := exp_window
  obtain ⟨s1, s2⟩ := start_near ρ
  have u := unit_near
  let E (i : ℕ) : ℝ := exp (-(((ρ.start + i : ℤ) : ℝ) * unit))
  have step (i : ℕ) : E (i + 1) = E i * exp (-unit) := by simp only [E]; rw [← exp_add]; congr 1; push_cast; ring
  have all : ∑ i ∈ range w, (E i - E (i + 1)) = exp (-(ρ.start * unit)) * (1 - exp (-(Row.window * unit))) := by
    rw [sum_range_sub', mul_sub, ← exp_add, hw, mul_one]; simp only [E]; congr 2 <;> push_cast <;> ring
  have x : exp (-(ρ.start * unit)) = exp (ρ.level / 1000 - ρ.start * unit) * exp (-(ρ.level / 1000)) := by rw [← exp_add]; congr 1; ring
  have x1 := add_one_le_exp (ρ.level / 1000 - ρ.start * unit)
  have x2 := exp_small (x := ρ.level / 1000 - ρ.start * unit) (by linarith)
  have p := exp_pos (-(ρ.level / 1000 : ℝ))
  simp only [Spans, hw, tsum_range]
  constructor
  · refine le_trans ?_ (sum_le_sum fun i _ => (top_mem r _).1)
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := Grid.unit_mem.1; positivity, ← mul_sum]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left (all.ge.trans (sum_le_sum fun i _ => ?_)) (by norm_num)))
    · have : 0.99999 * 0.9697 ≤ exp (ρ.level / 1000 - ρ.start * unit) * (1 - exp (-(Row.window * unit))) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (exp_pos _).le
      rw [x]; nlinarith
    · rw [step]; nlinarith [add_one_le_exp (-unit), (exp_pos _ : 0 < E i)]
  · refine (sum_le_sum fun i _ => (top_mem r _).2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := Grid.unit_mem.1; positivity, ← mul_sum]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((sum_le_sum (g := fun i => exp unit * (E i - E (i + 1)))
      fun i _ => ?_).trans_eq (by rw [← mul_sum, all])) (by norm_num)).trans ?_)
    · rw [step, mul_sub, mul_left_comm (exp unit), ← exp_add unit (-unit), add_neg_cancel, exp_zero]
      nlinarith [add_one_le_exp unit, (exp_pos _ : 0 < E i)]
    · have : exp unit * (exp (ρ.level / 1000 - ρ.start * unit) * (1 - exp (-(Row.window * unit)))) ≤ 1.000002 * (1.000002 * 0.97) :=
        mul_le_mul (exp_small (by linarith)) (mul_le_mul x2 (by linarith) (by linarith) (by norm_num))
          (mul_nonneg (exp_pos _).le (by linarith)) (by norm_num)
      rw [x]; nlinarith

/-! ## The terms that the coin lacks -/
theorem tsum_terms_le {I : Set ℤ} {a : ℤ} (sub : I ⊆ Set.Ici a) (μ : ℤ → ℝ≥0∞) : ∑' v, terms I μ v ≤ 2 ^ (-a) * ∑' n, μ n := by
  have := tsum_terms (Set.Ici a) μ fun _ => 1
  simp only [mul_one, sum_share] at this
  exact (ENNReal.tsum_le_tsum (terms_subset sub μ)).trans_eq (by rw [this, ENNReal.tsum_mul_right, tsum_halves])
theorem low_mass (r : ρ ∈ rows) :
    ∑' v, terms (Set.Iio 0) (uncut ρ ρ.T') v * ind (ρ.start ≤ v) ≤ .ofReal (0.001 * exp (-(ρ.level / 1000))) := by
  have u := Grid.unit_mem.1
  rw [tsum_terms']
  refine (ENNReal.tsum_le_tsum (g := fun n => .ofReal (1.0045 * exp (-(17 * (ρ.start * unit)))) * (uncut ρ ρ.T' n * weigh 17 n))
    fun n => ?_).trans ?_
  · rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    by_cases c : ρ.start ≤ n
    · simp only [← sub_le_iff_le_add' (b := n)]
      refine (comb_tail _ _).trans ?_
      rw [weigh, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
      have := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ).2 c) u.le
      push_cast; linarith
    · refine (ENNReal.tsum_eq_zero.2 fun K => sum_eq_zero fun J _ => ?_).trans_le zero_le
      rw [ind_neg (by have := Set.mem_Iio.1 K.2; have := comb_mem J; omega), mul_zero]
  have e : ∑' n, uncut ρ ρ.T' n * weigh 17 n = mean ((freeSum ρ (chiLaw 257) ρ.T').map (·.1)) (weigh 17) := by simp only [mean, uncut]
  rw [ENNReal.tsum_mul_left, e, mean_map]
  refine (mul_le_mul_right (mgf_free _ (fun n => le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num))) (rows_rate ρ r).1.2
    (by norm_num)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← exp_add]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (exp_le_rel (y := -(ρ.level / 1000)) 7 ?_) (by norm_num)).trans ?_)
  · push_cast; linarith [(start_near ρ).1, spread_le r, (level_mem r).1]
  · linarith [exp_pos (-(ρ.level / 1000 : ℝ))]
theorem high_mass (r : ρ ∈ rows) : ∑' v, terms (Set.Ici ρ.chain) (uncut ρ h) v ≤ .ofReal (0.0057 * exp (-(ρ.level / 1000))) := by
  have a : (10 : ℝ) * ρ.level + 51900 ≤ 6931 * ρ.chain := by exact_mod_cast (rows_rate ρ r).2.2.2.1
  refine (tsum_terms_le subset_rfl _).trans ?_
  rw [show ∑' n, uncut ρ h n = 1 from PMF.tsum_coe _, mul_one, ← ofReal_two_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos two_pos]
  refine ENNReal.ofReal_le_ofReal ((exp_le_rel (y := -(ρ.level / 1000) - 0.19) 5 ?_).trans ?_)
  · push_cast; nlinarith [log_two_gt_d9, (Nat.cast_nonneg ρ.chain : (0 : ℝ) ≤ ρ.chain)]
  · have e : exp (-(ρ.level / 1000) - 0.19 : ℝ) * exp 0.19 = exp (-(ρ.level / 1000)) := by rw [← exp_add, sub_add_cancel]
    nlinarith [exp_pos (-(ρ.level / 1000) - 0.19 : ℝ), add_one_le_exp 0.19]
theorem beyond_mass : ∑' n, beyond ρ h n ≤ h * .ofReal (2⁻¹ ^ 78 + 2⁻¹ ^ 78) := by
  have a := mean_ind_snd (freeSum ρ (chiLaw 257) h) true fun _ => 1
  have b := mean_ind_snd (freeScore ρ (chiLaw 257)) true fun _ => 1
  simp only [mul_one, freeScore_apply, freeMass] at a b
  simp only [beyond]
  rw [← a, freeSum, mean_map]
  refine (mean_mono _ (g' := fun n => ∑ i, ind ((n i).2 = true)) fun n _ => by
    simpa using ind_exists_mem_le univ fun i => (n i).2 = true).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [mean_each_update _ i]
  simp only [Function.update_self, mean_const]
  rw [b, ← lintegral_tsum fun n => (Extra.measurable_joint ρ.B n).aemeasurable]
  simp only [PMF.tsum_coe]
  rw [lintegral_one, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := sphereLaw 257), mul_one, Measure.restrict_apply_univ,
    radii_true, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans_eq (congrArg₂ _ chi_low chi_high))
  exact (not_and_or.1 hx).imp (fun c => (not_le.1 c).le) not_lt.1
theorem cut_mass (r : ρ ∈ rows) : ∑' v, terms (Set.Ico 0 ρ.chain) (beyond ρ ρ.T') v ≤ .ofReal (0.0001 * exp (-(ρ.level / 1000))) := by
  have t : (ρ.T' : ℝ) ≤ 25 := by exact_mod_cast (rows_rate ρ r).1.2
  refine (tsum_terms_le Set.Ico_subset_Ici_self _).trans ?_
  rw [neg_zero, zpow_zero, one_mul]
  refine beyond_mass.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : 1 ≤ exp (-(ρ.level / 1000)) * exp (6 : ℕ) := by rw [← exp_add]; exact one_le_exp (by push_cast; linarith [(level_mem r).2])
  nlinarith [mul_le_mul_of_nonneg_left (exp_nat_le 6) (exp_pos (-(ρ.level / 1000 : ℝ))).le]

/-! ## The true mass of the window -/
/-- The chance that `h` free scores, the coin and `δ` sum to a value in the window, modulo the prime. -/
def passMass (ρ : Row) (h : ℕ) (δ : ℤ) : ℝ≥0∞ := mean (total ρ h) fun v => ind (ρ.InWindow (v.1 + δ : ℤ))
theorem inWindow (r : ρ ∈ rows) {v : ℤ} (c : Spans ρ v) : ρ.InWindow v := by
  have := window_mem; have := start_mem r; have := c.1; have := c.2
  rw [Row.InWindow, ZMod.val_intCast, prime_eq]; omega
theorem le_passMass (r : ρ ∈ rows) : .ofReal (0.962 * exp (-(ρ.level / 1000))) ≤ passMass ρ ρ.T' 0 := by
  have p := exp_pos (-(ρ.level / 1000 : ℝ))
  have one (v : ℤ) : top ρ ρ.T' v * ind (Spans ρ v) ≤ (total ρ ρ.T').map (·.1) v * ind (ρ.InWindow v) +
      (terms (Set.Iio 0) (uncut ρ ρ.T') v * ind (ρ.start ≤ v) + terms (Set.Ico 0 ρ.chain) (beyond ρ ρ.T') v +
        terms (Set.Ici ρ.chain) (uncut ρ ρ.T') v) := by
    by_cases c : Spans ρ v
    swap
    · rw [ind_neg c, mul_zero]; exact zero_le
    have a : ρ.start - 0 ≤ v := by simpa using c.1
    have b : v < ρ.start + Row.window - 0 := by simpa using c.2
    have := top_le ρ.T' a b
    rw [Game.lack, if_pos a, if_pos b] at this
    rwa [ind_pos c, ind_pos (inWindow r c), ind_pos c.1, mul_one, mul_one, mul_one]
  have all := (top_window r).1.trans (ENNReal.tsum_le_tsum one)
  simp only [ENNReal.tsum_add] at all
  replace all := all.trans (add_le_add le_rfl (add_le_add (add_le_add (low_mass r) (cut_mass r)) (high_mass r)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at all
  simp only [passMass, add_zero]
  refine ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans ?_ all)).trans_eq (mean_map _ _ fun v : ℤ => ind (ρ.InWindow v))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
/-- A pass that is no term of the comb in the window needs a far sum of the scores. -/
theorem far_of_window (r : ρ ∈ rows) (K : ℕ) (J : Fin 128) (n : ℤ)
    (a : ρ.InWindow ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0 + n : ℤ)) :
    (K < ρ.chain ∧ Spans ρ ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0 + n)) ∨
      6782000000000 ≤ n ∨ n ≤ -6782000000000 := by
  have := comb_mem J; have := window_mem; have := start_mem r; have := (rows_rate ρ r).2.2.2.2.2
  rw [Row.InWindow, ZMod.val_intCast, prime_eq] at a
  by_cases k : K < ρ.chain
  · simp only [if_pos k, Spans] at a ⊢
    omega
  · simp only [if_neg k, Row.far, prime_eq] at a
    omega
theorem passMass_le (r : ρ ∈ rows) : passMass ρ ρ.T' 0 ≤ .ofReal (0.973 * exp (-(ρ.level / 1000))) := by
  have := shells_prob
  have t := (rows_rate ρ r).1.2
  have p := exp_pos (-(ρ.level / 1000 : ℝ))
  have split : passMass ρ ρ.T' 0 ≤ mean (total ρ ρ.T') (fun v => ind (v.2 = true) * ind (Spans ρ v.1)) + mean (freeSum ρ shells ρ.T')
      fun n => .ofReal (exp (-22.8)) * weigh 2 n.1 + .ofReal (exp (-22.8)) * weigh (-2) n.1 := by
    simp only [passMass, add_zero, total, mean_bind', mean_pure']
    rw [← mean_add]
    refine mean_mono _ fun n _ => ?_
    rw [← mean_add_const, Row.coin]
    simp only [mean_bind', mean_pure']
    refine mean_mono _ fun bits _ => mean_mono _ fun J _ => ind_le fun a => ?_
    have u := unit_near.1
    simp only [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    rcases far_of_window r _ J n.1 a with b | b | b
    · rw [ind_pos (decide_eq_true b.1), ind_pos b.2, mul_one]; exact le_self_add
    · have b : (6782000000000 : ℝ) ≤ n.1 := by exact_mod_cast b
      exact le_add_left (le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith))))
    · have b : (n.1 : ℝ) ≤ -6782000000000 := by exact_mod_cast b
      exact le_add_left (le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith))))
  have main (v : ℤ) : total ρ ρ.T' (v, true) ≤ .ofReal 1.0026 * top ρ ρ.T' v := by
    have a := total_apply (ι := Fin ρ.T') ρ v true
    have b := uncut_eq (ι := Fin ρ.T') ρ
    rw [Fintype.card_fin] at a b
    rw [a, coin_terms, top, b]
    refine (terms_subset (Set.subset_univ _) _ v).trans (terms_le (fun n => (sumMass_le (c := fun _ => .ofReal 1.0001)
      (fun _ => freeMass_shells_le ρ.B) n).trans (mul_le_mul_left ?_ _)) v)
    rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num) t).trans (by norm_num))
  have tail {s : ℝ} (s1 : s ≤ 100) (s2 : (s ^ 2 - s) / 2 ≤ 3) : .ofReal (exp (-22.8)) * mean (freeSum ρ shells ρ.T') (fun n => weigh s n.1) ≤
      .ofReal (0.0001 * exp (-(ρ.level / 1000))) := by
    refine (mul_le_mul_right (mgf_free _ (freeMass_shells_le ρ.B) t s1) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (exp_le_rel (y := -(ρ.level / 1000)) 15 ?_) (by norm_num)).trans (by linarith))
    have := mul_le_mul_of_nonneg_left s2 (show 0 ≤ spread ρ ρ.T' by unfold spread Prem.s2; positivity)
    push_cast; linarith [spread_le r, (level_mem r).2]
  rw [mean_ind_snd _ true fun v => ind (Spans ρ v), mean_add, mean_mul, mean_mul] at split
  refine split.trans ((add_le_add ((ENNReal.tsum_le_tsum fun v => (mul_le_mul_left (main v) _).trans_eq (mul_assoc ..)).trans
    (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right (top_window r).2 _)))
    (add_le_add (tail (by norm_num) (by norm_num)) (tail (by norm_num) (by norm_num)))).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
/-- The coin passes `t` off its last case with a chance near `e^(-t)`, and its last case is rare. -/
theorem coin_tail (ρ : Row) (t : ℤ) :
    mean ρ.coin (fun E => ind (E.2 = true) * ind (t - E.1 ≤ 0)) ≤ .ofReal (1.0045 * exp (-(t * unit))) := by
  rw [mean_ind_snd _ true fun e => ind (t - e ≤ 0), coin_terms ρ (fun w => ind (w ≤ 0)) t, terms]
  exact le_trans (le_of_eq (tsum_congr fun K => sum_congr rfl fun J _ => congrArg _ (ind_congr (by omega)))) (comb_tail (Set.Ico 0 ρ.chain) t)
theorem coin_last (r : ρ ∈ rows) : mean ρ.coin (fun E => ind (E.2 = false)) ≤ .ofReal 0.002 := by
  have c : 9 ≤ ρ.chain := by have := rows_rate ρ r; omega
  simp only [Row.coin, mean_bind', mean_pure', mean_const]
  rw [mean_leading ρ.chain fun K => ind (decide (K < ρ.chain) = false), sum_eq_zero fun K k => by
    rw [ind_neg (by simpa using k), mul_zero], zero_add, ind_pos (by simp), mul_one]
  refine (pow_le_pow_right_of_le_one' (by simp) c).trans ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- With the start of the window and 1.5 nats added, an attempt passes unless coin and scores reach 2 nats or the scores fall under -1.5. -/
theorem le_shifted (r : ρ ∈ rows) : .ofReal 0.722 ≤ passMass ρ ρ.T' (ρ.start + units 1.5) := by
  have := shells_prob
  obtain ⟨u1, u2⟩ := unit_near
  have d : 892000000000 ≤ units 1.5 ∧ units 1.5 ≤ 892300000000 := by
    obtain ⟨a, b⟩ := Honest.units_near 1.5
    constructor <;> rw [← Int.cast_le (R := ℝ)] <;> refine le_of_mul_le_mul_right ?_ Grid.unit_mem.1 <;> push_cast <;> linarith
  have one (n : ℤ) : 1 ≤ mean ρ.coin (fun E => ind (ρ.InWindow (E.1 + n + (ρ.start + units 1.5) : ℤ))) +
      (.ofReal (1.0045 * exp (-1.998)) * weigh 1 n + (.ofReal (exp (-5.998)) * weigh (-4) n + .ofReal 0.002)) := by
    simp only [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    by_cases c : n ≤ -892000000000
    · have c : (n : ℝ) ≤ -892000000000 := by exact_mod_cast c
      exact le_add_left (le_add_left (le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))))
    have split : 1 ≤ mean ρ.coin fun E => ind (ρ.InWindow (E.1 + n + (ρ.start + units 1.5) : ℤ)) +
        (ind (E.2 = true) * ind (1188700000000 - n - E.1 ≤ 0) + ind (E.2 = false)) := by
      simp only [Row.coin, mean_bind', mean_pure']
      refine le_mean _ fun bits _ => le_mean _ fun J _ => ?_
      generalize ((List.ofFn bits).takeWhile id).length = K
      by_cases k : K < ρ.chain
      swap
      · rw [ind_pos (decide_eq_false k)]; exact le_add_left le_add_self
      rw [if_pos k, ind_pos (decide_eq_true k), one_mul]
      by_cases f : 1188700000000 - n - ((K : ℤ) * (3 * 2 ^ 37) + combIntegers.getD J 0) ≤ 0
      · rw [ind_pos f]; exact le_add_left le_self_add
      have := comb_mem J; have := window_mem
      rw [ind_pos (inWindow r (by rw [Spans]; omega))]; exact le_self_add
    rw [mean_add, mean_add] at split
    refine split.trans (add_le_add le_rfl (add_le_add ((coin_tail ρ _).trans ?_) (le_add_left (coin_last r))))
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
    push_cast; nlinarith
  have all := le_mean (freeSum ρ shells ρ.T') fun x _ => one x.1
  rw [mean_add, mean_add, mean_add, mean_mul, mean_mul, mean_const] at all
  have t := (rows_rate ρ r).1.2
  have high := mul_le_mul_right (mgf_free (ρ := ρ) _ (freeMass_shells_le ρ.B) t (show (1 : ℝ) ≤ 100 by norm_num)) (.ofReal (1.0045 * exp (-1.998)))
  have low := mul_le_mul_right (mgf_free (ρ := ρ) _ (freeMass_shells_le ρ.B) t (show (-4 : ℝ) ≤ 100 by norm_num)) (.ofReal (exp (-5.998)))
  replace all := all.trans (add_le_add le_rfl (add_le_add high (add_le_add low le_rfl)))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at all
  simp only [passMass, total, mean_bind', mean_pure']
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans ?_ all)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_one]
  have a := exp_le_rel (x := -1.998) (y := 0.002) 2 (by norm_num)
  have a' : exp 0.002 ≤ 1.0021 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have b : exp (-5.998) * exp (spread ρ ρ.T' * ((-4) ^ 2 - -4) / 2) ≤ 0.137 := by
    have c := exp_le_rel (x := -5.998 + spread ρ ρ.T' * ((-4) ^ 2 - -4) / 2) (y := 0.009) 2 (by push_cast; linarith [spread_le r, (level_mem r).2])
    have d : exp 0.009 ≤ 1.01 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [← exp_add]; linarith
  rw [one_pow, sub_self, mul_zero, zero_div, exp_zero]
  nlinarith

end Glaze.Game.Run.Passing
