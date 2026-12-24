import Pingo.Scores.Proof.Shells

/-! # The ends of the shells in dimension 257, and the floor at 8

Integration by parts gives the tail of the chi distribution as a polynomial times `e^{-r²/2}` plus a normal tail. Rational bounds on
the exponential and on `√(π/2)` then place each end between two multiples of `2⁻¹²`. -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Finset Filter Glaze
open scoped ENNReal Topology

/-- `∫_r^∞ x^k e^{-x²/2} dx`. -/
def upperPart (k : ℕ) (r : ℝ) : ℝ := ∫ x in Set.Ioi r, x ^ k * exp (-x ^ 2 / 2)

theorem integrable_part (k : ℕ) : Integrable fun x : ℝ => x ^ k * exp (-x ^ 2 / 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := k) (by norm_num) (neg_one_lt_zero.trans_le k.cast_nonneg)
  refine h.congr (.of_forall fun x => ?_)
  simp only [rpow_natCast]; congr 2; ring

theorem upperPart_step (k : ℕ) (r : ℝ) : upperPart (k + 2) r = r ^ (k + 1) * exp (-r ^ 2 / 2) + (k + 1) * upperPart k r := by
  have d : ∀ x ∈ Set.Ici r, HasDerivAt (fun x : ℝ => -(x ^ (k + 1) * exp (-x ^ 2 / 2)))
      (x ^ (k + 2) * exp (-x ^ 2 / 2) - (k + 1) * (x ^ k * exp (-x ^ 2 / 2))) x := fun x _ => by
    refine (((hasDerivAt_pow (k + 1) x).fun_mul (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp)).fun_neg).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have t : Tendsto (fun x : ℝ => -(x ^ (k + 1) * exp (-x ^ 2 / 2))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (squeeze_zero' ?_ ?_ (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1))).neg <;>
      filter_upwards [eventually_ge_atTop 2] with x hx
    · positivity
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
  have := integral_Ioi_of_hasDerivAt_of_tendsto' d
    (((integrable_part _).sub ((integrable_part k).const_mul _)).integrableOn) t
  rw [integral_sub (integrable_part _).integrableOn ((integrable_part k).const_mul _).integrableOn, integral_const_mul] at this
  unfold upperPart; linarith

/-- The polynomial part after `j` steps. -/
def poly (r : ℚ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => r ^ (2 * j + 1) + (2 * j + 1) * poly r j
/-- The product of the odd numbers below `2 j`. -/
def odds : ℕ → ℚ
  | 0 => 1
  | j + 1 => (2 * j + 1) * odds j

theorem upperPart_even (r : ℚ) (j : ℕ) : upperPart (2 * j) r = poly r j * exp (-(r : ℝ) ^ 2 / 2) + odds j * upperPart 0 r := by
  induction j with
  | zero => simp [poly, odds]
  | succ j ih => rw [Nat.mul_succ, upperPart_step, ih, poly, odds]; push_cast; ring

theorem poly_zero : ∀ j, poly 0 j = 0
  | 0 => rfl
  | j + 1 => by simp [poly, poly_zero j]
theorem odds_pos : ∀ j, 0 < odds j
  | 0 => one_pos
  | j + 1 => mul_pos (by positivity) (odds_pos j)

theorem upperPart_zero_zero : upperPart 0 0 = √(π / 2) := by
  have := integral_gaussian_Ioi (1 / 2)
  rw [show π / (1 / 2) = π / 2 * 2 ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq zero_le_two, mul_div_cancel_right₀ _ two_ne_zero] at this
  rw [← this, upperPart]
  congr 1; funext x; rw [pow_zero, one_mul]; congr 1; ring

theorem upperPart_zero_mem {r : ℝ} (h : 2 ≤ r) : 0 ≤ upperPart 0 r ∧ upperPart 0 r ≤ exp (-r ^ 2 / 2) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity, ?_⟩
  have n : -r / 2 < 0 := by linarith
  refine (setIntegral_mono_on (integrable_part 0).integrableOn (integrableOn_exp_mul_Ioi n r) measurableSet_Ioi
    fun x hx => ?_).trans ?_
  · rw [pow_zero, one_mul]; exact exp_le_exp.2 (by have : r < x := hx; nlinarith)
  · rw [integral_exp_mul_Ioi n, show -r / 2 * r = -r ^ 2 / 2 by ring, neg_div (b := r), neg_div_neg_eq, div_le_iff₀ (by linarith)]
    nlinarith [exp_pos (-r ^ 2 / 2)]

theorem lintegral_chi {r : ℝ} (h : 0 ≤ r) : ∫⁻ x in Set.Ioi r, .ofReal (chiDensity 257 x) = .ofReal (upperPart 256 r) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_part 256).integrableOn (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx => mul_nonneg (pow_nonneg (h.trans (le_of_lt hx)) _) (exp_pos _).le)).symm

theorem upperPart_nonneg {r : ℝ} (h : 0 ≤ r) (k : ℕ) : 0 ≤ upperPart k r :=
  setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (pow_nonneg (h.trans (le_of_lt hx)) _) (exp_pos _).le

theorem chiTotal_eq : chiTotal 257 = odds 128 * √(π / 2) := by
  have := upperPart_even 0 128
  rw [poly_zero, Rat.cast_zero, zero_mul, zero_add, upperPart_zero_zero] at this
  rw [chiTotal, lintegral_chi le_rfl, ENNReal.toReal_ofReal (upperPart_nonneg le_rfl _), this]

theorem tail_part {r : ℝ} (h : 0 ≤ r) : tail 257 r = upperPart 256 r / chiTotal 257 := by
  rw [tail, measureReal_def, chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi h), lintegral_chi h, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (upperPart_nonneg h _), chiTotal, div_eq_inv_mul]

theorem root_mem : 1.253314 ≤ √(π / 2) ∧ √(π / 2) ≤ 1.2533143 :=
  ⟨le_sqrt_of_sq_le (by linarith [pi_gt_d6]), sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d6]⟩⟩

/-- The first twelve terms of the exponential series. -/
def series (y : ℚ) : ℚ := ∑ i ∈ range 12, y ^ i / i.factorial
/-- A lower bound on `e^x`. -/
def expLo (x : ℚ) : ℚ := ((⌊series (x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64) ^ 4096
/-- An upper bound on `e^x`. -/
def expHi (x : ℚ) : ℚ := ((⌈(series (x / 4096) + (x / 4096) ^ 12) * 2 ^ 64⌉ : ℚ) / 2 ^ 64) ^ 4096

theorem exp_split (x : ℝ) : exp x = exp (x / 4096) ^ 4096 := by rw [← exp_nat_mul]; congr 1; push_cast; ring

theorem expLo_le {x : ℚ} (h : 0 ≤ x) : (expLo x : ℝ) ≤ exp x := by
  have s : 0 ≤ series (x / 4096) := sum_nonneg fun i _ => by positivity
  have a : ((⌊series (x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64) ≤ series (x / 4096) := by
    rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
  have p : (0 : ℚ) ≤ (⌊series (x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64 :=
    div_nonneg (by exact_mod_cast Int.floor_nonneg.2 (by positivity)) (by positivity)
  have b : ((series (x / 4096) : ℚ) : ℝ) ≤ exp (x / 4096) := by
    rw [series]; push_cast
    exact sum_le_exp_of_nonneg (div_nonneg (Rat.cast_nonneg.2 h) (by norm_num)) 12
  rw [expLo, Rat.cast_pow, exp_split]
  exact pow_le_pow_left₀ (Rat.cast_nonneg.2 p) ((Rat.cast_le.2 a).trans b) _

theorem le_expHi {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 4096) : exp x ≤ (expHi x : ℝ) := by
  have a : series (x / 4096) + (x / 4096) ^ 12 ≤ (⌈(series (x / 4096) + (x / 4096) ^ 12) * 2 ^ 64⌉ : ℚ) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have x0 : (0 : ℝ) ≤ x / 4096 := div_nonneg (Rat.cast_nonneg.2 h) (by norm_num)
  have b : exp (x / 4096) ≤ ((series (x / 4096) + (x / 4096) ^ 12 : ℚ) : ℝ) := by
    rw [series]; push_cast
    refine (exp_bound' x0 (by rw [div_le_one (by norm_num)]; exact_mod_cast h') (n := 12) (by norm_num)).trans
      (add_le_add_right ?_ _)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
  rw [expHi, Rat.cast_pow, exp_split]
  exact pow_le_pow_left₀ (exp_pos _).le (b.trans (Rat.cast_le.2 a)) _

/-- The uncut tail chance at the end of shell `l`. -/
def level (l : ℕ) : ℚ := 2⁻¹ ^ 86 + (1 - 2⁻¹ ^ 86) * (start (l + 1) / 2 ^ 32)

theorem level_cast (l : ℕ) : (level l : ℝ) = cut + (1 - cut) * chance (l + 1) := by
  rw [level, cut, chance, ranks, Nat.cast_pow]; push_cast; rfl

theorem tail_le {r t : ℚ} (h : 2 ≤ r) (t0 : 0 ≤ t) (c : poly r 128 + odds 128 ≤ t * odds 128 * 1.253314 * expLo (r ^ 2 / 2)) :
    tail 257 r ≤ t := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have c' := (Rat.cast_le (K := ℝ)).2 c
  have e := expLo_le (x := r ^ 2 / 2) (by positivity)
  push_cast at c' e
  rw [tail_part (by linarith), div_le_iff₀ (chiTotal_pos (by norm_num)), upperPart_even r 128, chiTotal_eq]
  have u := mul_le_mul_of_nonneg_left (upperPart_zero_mem r2).2 o.le
  have k : poly r 128 + odds 128 ≤ t * (odds 128 * √(π / 2)) * exp ((r : ℝ) ^ 2 / 2) :=
    c'.trans (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root_mem.1 (by positivity)) (exp_pos _).le))
  have := mul_le_mul_of_nonneg_right k (exp_pos (-(r : ℝ) ^ 2 / 2)).le
  rw [mul_assoc, ← exp_add, show (r : ℝ) ^ 2 / 2 + -(r : ℝ) ^ 2 / 2 = 0 by ring, exp_zero, mul_one] at this
  linarith

theorem lt_tail {r t : ℚ} (h : 2 ≤ r) (h' : r ≤ 64) (t0 : 0 ≤ t)
    (c : t * odds 128 * 1.2533143 * expHi (r ^ 2 / 2) < poly r 128) : t < tail 257 r := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have c' := (Rat.cast_lt (K := ℝ)).2 c
  have e := le_expHi (x := r ^ 2 / 2) (by positivity) (by nlinarith)
  push_cast at c' e
  rw [tail_part (by linarith), lt_div_iff₀ (chiTotal_pos (by norm_num)), upperPart_even r 128, chiTotal_eq]
  have u := mul_nonneg o.le (upperPart_zero_mem r2).1
  have k : t * (odds 128 * √(π / 2)) * exp ((r : ℝ) ^ 2 / 2) < poly r 128 :=
    lt_of_le_of_lt (by rw [← mul_assoc]; gcongr; exacts [root_mem.2]) c'
  have := mul_lt_mul_of_pos_right k (exp_pos (-(r : ℝ) ^ 2 / 2))
  rw [mul_assoc, ← exp_add, show (r : ℝ) ^ 2 / 2 + -(r : ℝ) ^ 2 / 2 = 0 by ring, exp_zero, mul_one] at this
  linarith

theorem checked : ∀ l < 16, let r : ℚ := ends l / 2 ^ 12; let s : ℚ := (ends l - 1) / 2 ^ 12
    2 ≤ s ∧ r ≤ 64 ∧ 0 ≤ level l ∧ poly r 128 + odds 128 ≤ level l * odds 128 * 1.253314 * expLo (r ^ 2 / 2) ∧
      level l * odds 128 * 1.2533143 * expHi (s ^ 2 / 2) < poly s 128 := by decide +kernel

theorem ends' : Ends := fun l hl => by
  obtain ⟨a, b, c, d, e⟩ := checked l hl
  have le : ((ends l - 1) / 2 ^ 12 : ℚ) ≤ ends l / 2 ^ 12 := by gcongr; linarith
  have h1 := edge_le (n := 257) (by norm_num) (Rat.cast_nonneg.2 (zero_le_two.trans (a.trans le)))
    ((tail_le (a.trans le) c d).trans_eq (level_cast l))
  have h2 := lt_edge (n := 257) (by norm_num) ((level_cast l).symm.trans_lt (lt_tail a (le.trans b) c e))
  push_cast at h1 h2
  rw [Int.ceil_eq_iff, reach]
  push_cast
  constructor <;> linarith

theorem eight_lt : 8 < reach 257 0 := by
  have := Int.ceil_eq_iff.1 (ends' 0 (by norm_num))
  norm_num [ends] at this; linarith [this.1]

theorem reach_le (l : ℕ) : reach 257 l ≤ 24.018 := by
  have := Int.ceil_eq_iff.1 (ends' 15 (by norm_num))
  have m : reach 257 l ≤ reach 257 15 := edge_le (by norm_num) (reach_nonneg (by norm_num) _) (by
    rw [reach, (edge_spec (by norm_num) _).2, chance_of_le le_rfl]
    nlinarith [(chance_mem (l + 1)).1, cut_mem.2])
  norm_num [ends] at this; linarith [this.2]

/-! ## The floor at 8 -/

theorem below_eight : (chiLaw 257).real (Set.Ioc 0 8) ≤ 2⁻¹ ^ 114 := by
  have b : ∀ x ∈ Set.Icc (0 : ℝ) 8, chiDensity 257 x ≤ 8 ^ 256 * exp (-32) := fun x hx => by
    have a : (x / 8) ^ 256 ≤ exp (x / 8 - 1) ^ 256 :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [add_one_le_exp (x / 8 - 1)]) _
    rw [← exp_nat_mul] at a
    rw [chiDensity, show x ^ (257 - 1) = 8 ^ 256 * (x / 8) ^ 256 by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)], mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_) (by positivity)
    rw [← exp_add]; exact exp_le_exp.2 (by push_cast; nlinarith [hx.1, hx.2])
  have i := intervalIntegral.integral_mono_on (μ := volume) (by norm_num) ((continuous_chiDensity 257).intervalIntegrable 0 8)
    intervalIntegrable_const b
  have c := (Rat.cast_le (K := ℝ)).2 (show (8 : ℚ) * 8 ^ 256 ≤ 2⁻¹ ^ 114 * odds 128 * 1.253314 * expLo 32 by decide +kernel)
  have e := expLo_le (x := 32) (by norm_num)
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
    Rat.cast_ofNat, Rat.cast_ofScientific] at c
  rw [Rat.cast_ofNat] at e
  rw [chi_Ioc (by norm_num) le_rfl (by norm_num), div_le_iff₀ (chiTotal_pos (by norm_num)), chiTotal_eq]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc] at i
  have k : 8 * 8 ^ 256 ≤ 2⁻¹ ^ 114 * (odds 128 * √(π / 2)) * exp 32 :=
    c.trans (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root_mem.1 (by positivity)) (exp_pos _).le))
  refine i.trans ((mul_le_mul_of_nonneg_right k (exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem within'_succ (l : ℕ) : within' 257 (l + 1) = within 257 (l + 1) := by
  rw [within', max_eq_right (eight_lt.le.trans (edge_mono (by norm_num) (Nat.le_add_left 1 l))), within]

theorem within_prob {n l : ℕ} (hn : 0 < n) (h : l < 16) : IsProbabilityMeasure (within n l) := by
  haveI := chiLaw_prob hn
  refine cond_isProbabilityMeasure ?_
  rw [reach, chi_edges hn l.le_succ]
  simpa using mul_pos (sub_pos.2 cut_mem.2) (sub_pos.2 (chance_lt h))

theorem within'_zero : IsProbabilityMeasure (within' 257 0) ∧
    within' 257 0 ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 110) • within 257 0 := by
  haveI := chiLaw_prob (n := 257) (by norm_num)
  have z := edge_zero (n := 257) (by norm_num)
  have m := chi_edges (n := 257) (by norm_num) (Nat.zero_le 1)
  have c1 : chance 1 = 3 / 4 := by norm_num [chance, start, ranks]
  rw [z, chance_zero, c1] at m
  have s : (chiLaw 257).real (Set.Ioc 0 8) + (chiLaw 257).real (Set.Ioc 8 (reach 257 0)) = (1 - cut) * (1 - 3 / 4) := by
    rw [← measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) eight_lt.le, measureReal_def, reach, m,
      ENNReal.toReal_ofReal (by nlinarith [cut_mem.2])]
  have b := below_eight
  have cu : cut ≤ 1 / 100 := by unfold cut; norm_num
  set a := (chiLaw 257).real (Set.Ioc 8 (reach 257 0)) with ha
  have small : (2⁻¹ : ℝ) ^ 114 ≤ 1 / 100 := by norm_num
  have a0 : 0.23 ≤ a := by linarith
  have ea : chiLaw 257 (Set.Ioc 8 (reach 257 0)) = .ofReal a := (ofReal_measureReal).symm
  rw [within', z, max_eq_left (by norm_num)]
  refine ⟨cond_isProbabilityMeasure (by rw [ea]; simp; linarith), Measure.le_iff'.2 fun t => ?_⟩
  rw [within, z, ProbabilityTheory.cond, ProbabilityTheory.cond, ea, reach, m, smul_smul, Measure.smul_apply, Measure.smul_apply,
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by nlinarith), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (by norm_num)) le_rfl t)
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by nlinarith), ← s]
  have : (2⁻¹ : ℝ) ^ 114 ≤ 2⁻¹ ^ 110 * 0.23 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left a0 (show (0 : ℝ) ≤ 2⁻¹ ^ 110 by positivity)]

theorem within'_prob : ∀ l < 16, IsProbabilityMeasure (within' 257 l)
  | 0, _ => within'_zero.1
  | l + 1, h => within'_succ l ▸ within_prob (by norm_num) h

theorem within'_le : ∀ l, within' 257 l ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 110) • within 257 l
  | 0 => within'_zero.2
  | l + 1 => Measure.le_iff'.2 fun t => by
    rw [within'_succ, Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (by positivity)))

theorem latent'_eq (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) (σ : ℤ) : latent' 257 O σ =
    ∑ l ∈ range 16, ENNReal.ofReal (chance l - chance (l + 1)) • spread O (within' 257 l) :=
  bind_shell (fun l => spread O (within' 257 l)) σ

theorem latentFloor : LatentFloor := by
  refine ⟨within'_prob, fun O σ => ⟨⟨?_⟩, ?_⟩⟩
  · rw [latent'_eq, Measure.finset_sum_apply, sum_congr rfl fun l hl => show _ = ENNReal.ofReal (chance l - chance (l + 1)) by
      haveI := within'_prob l (mem_range.1 hl); haveI := spread_prob (by norm_num) O (within' 257 l)
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one],
      ← ENNReal.ofReal_sum_of_nonneg fun l _ => sub_nonneg.2 (chance_anti l.le_succ), sum_range_sub', chance_zero,
      chance_of_le le_rfl, sub_zero, ENNReal.ofReal_one]
  · have h := (latentDensity 257 O σ (by norm_num)).2.2
    rw [latent_eq (by norm_num), ← sum_within (by norm_num), ← spread_sum (by norm_num)] at h
    refine Measure.le_iff'.2 fun t => ?_
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), mul_smul, Measure.smul_apply, latent'_eq]
    refine le_trans ?_ (mul_le_mul_right (h t) _)
    simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, mul_sum]
    exact sum_le_sum fun l _ => (mul_le_mul_right (spread_le (by norm_num) O (within'_le l) t) _).trans_eq (mul_left_comm ..)

end Pingo.Scores.Proof
