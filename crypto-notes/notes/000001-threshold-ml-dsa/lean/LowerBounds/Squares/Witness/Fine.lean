import LowerBounds.Squares.Main

/-!
# A finely rounded normal nonce: one attempt

A normal vector, rounded away from zero to a grid of step `2 ^ (-191)` and written with 200 signs a coordinate. One
attempt with this nonce and its normal simulation have all but `2 ^ (-165)` of their mass in common.
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

noncomputable section

namespace LowerBounds.Squares.Witness

open MeasureTheory ProbabilityTheory LowerBounds.Squares Classical
open scoped ENNReal NNReal

/-- The odd integer that `t` signs write. -/
def val {t : ℕ} (p : Fin t → Bool) : ℤ := ∑ k : Fin t, 2 ^ (k : ℕ) * if p k then 1 else -1

lemma abs_val_lt {t : ℕ} (p : Fin t → Bool) : |val p| < 2 ^ t := by
  induction t with
  | zero => simp [val]
  | succ t ih =>
    have := ih (fun k => p k.castSucc)
    simp only [val, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at this ⊢
    rw [abs_lt] at this ⊢
    split_ifs <;> constructor <;> omega

lemma exists_val (t : ℕ) (n : ℤ) (h : |2 * n + 1| < 2 ^ (t + 1)) : ∃ p : Fin (t + 1) → Bool, val p = 2 * n + 1 := by
  induction t generalizing n with
  | zero =>
    rw [abs_lt] at h
    rcases (by omega : n = 0 ∨ n = -1) with rfl | rfl
    · exact ⟨fun _ => true, by simp [val]⟩
    · exact ⟨fun _ => false, by simp [val]⟩
  | succ t ih =>
    rw [abs_lt, pow_succ, pow_succ] at h
    rcases le_or_gt 0 n with h0 | h0
    · obtain ⟨p, hp⟩ := ih (n - 2 ^ t) (by rw [abs_lt, pow_succ]; omega)
      refine ⟨Fin.snoc p true, ?_⟩
      simp only [val, Fin.sum_univ_castSucc (n := t + 1), Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last] at hp ⊢
      rw [hp, pow_succ]; simp; ring
    · obtain ⟨p, hp⟩ := ih (n + 2 ^ t) (by rw [abs_lt, pow_succ]; omega)
      refine ⟨Fin.snoc p false, ?_⟩
      simp only [val, Fin.sum_univ_castSucc (n := t + 1), Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last] at hp ⊢
      rw [hp, pow_succ]; simp; ring

/-- A pattern of 200 signs. -/
def Pat := Fin (199 + 1) → Bool

instance : Fintype Pat := inferInstanceAs (Fintype (Fin (199 + 1) → Bool))
instance : Nonempty Pat := ⟨fun _ => true⟩
instance : MeasurableSpace Pat := ⊤
instance : DiscreteMeasurableSpace Pat := ⟨fun _ => trivial⟩

/-- Half the step of the grid. -/
def δ : ℝ := 1 / 2 ^ 192
/-- The real number that 200 signs write. -/
def real (p : Pat) : ℝ := val (t := 199 + 1) p * δ
/-- Half of the odd integer next to `x / δ`, away from zero. -/
def idx (x : ℝ) : ℤ := if 0 ≤ x then ⌈x / (2 * δ)⌉ else -⌈-x / (2 * δ)⌉ - 1
/-- A pattern that writes `2 n + 1`, if there is one. -/
def pat (n : ℤ) : Pat := Classical.epsilon fun p : Pat => val (t := 199 + 1) p = 2 * n + 1
/-- Rounding to the grid. -/
def round (x : ℝ) : Pat := pat (idx x)

lemma δ_pos : 0 < δ := by unfold δ; positivity

lemma measurable_round : Measurable round := by
  have : Measurable idx := Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)
  exact (Measurable.of_discrete (f := pat)).comp this

lemma abs_real_le (p : Pat) : |real p| ≤ 256 := by
  have h : |(val (t := 199 + 1) p : ℝ)| ≤ 2 ^ (199 + 1) := by exact_mod_cast (abs_val_lt p).le
  rw [real, abs_mul, abs_of_pos δ_pos]
  calc _ ≤ 2 ^ (199 + 1) * δ := by have := δ_pos; gcongr
    _ = _ := by norm_num [δ]

lemma round_close {x : ℝ} (hx : |x| ≤ 200) : |real (round x) - x| ≤ 3 * δ ∧ x ^ 2 + δ ^ 2 ≤ real (round x) ^ 2 := by
  have d0 := δ_pos
  have key : |((2 * idx x + 1 : ℤ) : ℝ) * δ - x| ≤ 3 * δ ∧ x ^ 2 + δ ^ 2 ≤ (((2 * idx x + 1 : ℤ) : ℝ) * δ) ^ 2 := by
    unfold idx
    split_ifs with h
    · have h1 := (div_le_iff₀ (by positivity)).mp (Int.le_ceil (x / (2 * δ)))
      have h2 := Int.ceil_lt_add_one (x / (2 * δ))
      rw [div_add_one (by positivity), lt_div_iff₀ (by positivity)] at h2
      push_cast
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith⟩
    · have h1 := (div_le_iff₀ (by positivity)).mp (Int.le_ceil (-x / (2 * δ)))
      have h2 := Int.ceil_lt_add_one (-x / (2 * δ))
      rw [div_add_one (by positivity), lt_div_iff₀ (by positivity)] at h2
      push_cast
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith⟩
  have ex : ∃ p : Pat, val (t := 199 + 1) p = 2 * idx x + 1 := exists_val 199 _ (by
    have h1 : |((2 * idx x + 1 : ℤ) : ℝ)| * δ ≤ 200 + 3 * δ := by
      rw [← abs_of_pos d0, ← abs_mul, abs_of_pos d0]
      have := abs_sub_abs_le_abs_sub (((2 * idx x + 1 : ℤ) : ℝ) * δ) x
      linarith [key.1]
    have h2 : |((2 * idx x + 1 : ℤ) : ℝ)| < 2 ^ (199 + 1) :=
      lt_of_mul_lt_mul_right (h1.trans_lt (by norm_num [δ])) d0.le
    exact_mod_cast h2)
  have e : val (t := 199 + 1) (round x) = 2 * idx x + 1 := Classical.epsilon_spec ex
  rwa [real, e]

variable {n : Type} [Fintype n]

/-- The rounded vector. -/
def fine (X : n → ℝ) (i : n) : ℝ := real (round (X i))
/-- Vectors of squared length at most 40,000 variances. -/
def ball (a : ℝ≥0) : Set (n → ℝ) := {v | relSq (fun _ => a) v ≤ 200 ^ 2}

@[fun_prop] lemma measurable_fine : Measurable (fine : (n → ℝ) → n → ℝ) :=
  Measurable.of_eval fun i => (Measurable.of_discrete (f := real)).comp (measurable_round.comp (by fun_prop))

lemma measurableSet_ball (a : ℝ≥0) : MeasurableSet (ball a : Set (n → ℝ)) := measurableSet_le (by fun_prop) measurable_const

lemma coord_le {a : ℝ≥0} (ha : 0 < a) {v : n → ℝ} {R : ℝ} (hv : relSq (fun _ => a) v ≤ R) (i : n) : v i ^ 2 ≤ R * a := by
  have := (Finset.single_le_sum (f := fun i => v i ^ 2 / (a : ℝ)) (fun i _ => by positivity) (Finset.mem_univ i)).trans hv
  rwa [div_le_iff₀ (show (0 : ℝ) < a from ha)] at this

variable (hK : Fintype.card n = 2816)
include hK

lemma tail_small {a : ℝ≥0} (ha : 0 < a) {x : n → ℝ} (hx : relSq (fun _ => a) x ≤ 1 ^ 2) {G : (n → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ v in (ball a)ᶜ, ENNReal.ofReal (Real.exp (-∑ i, x i * v i / a)) * G v ∂normal (fun _ => a) ≤
      ENNReal.ofReal (1 / 2 ^ 400) * ∫⁻ v, G v ∂normalAt (fun i => -(2 * a * x i / a)) (fun _ => 2 * a) := by
  refine (tail_bound (a := fun _ => a) (b := fun _ => a) (c := fun _ => a + a) (s := fun _ => a) (h := 2)
    (fun _ => ha) (fun _ => ha) (fun _ => rfl) two_pos (fun _ => by field_simp; ring) x hx hG).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have l2 := Real.log_two_lt_d9
  have : tail (Fintype.card n) ((2 : ℝ≥0) : ℝ) 200 1 ≤ Real.exp (-(400 : ℕ)) := by
    rw [hK]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  refine this.trans ?_
  rw [Real.exp_neg, ← Real.exp_one_pow, one_div]
  gcongr
  linarith [Real.add_one_le_exp 1]

lemma ball_compl_le {a : ℝ≥0} (ha : 0 < a) : normal (fun _ : n => a) (ball a)ᶜ ≤ ENNReal.ofReal (1 / 2 ^ 400) := by
  simpa using tail_small hK ha (x := 0) (by simp [relSq]) (G := fun _ => 1) measurable_const

lemma relSq_real (p : n → Pat) : relSq (fun _ => 1) (fun i => real (p i)) ≤ 16384 ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ (256 ^ 2) fun i _ => ?_).trans (by simp [hK]; norm_num)
  simpa using sq_le_sq' (abs_le.mp (abs_real_le _)).1 (abs_le.mp (abs_real_le _)).2

/-- The rounded vector keeps the full mean square. -/
lemma mean_fine : ENNReal.ofReal 2816 ≤ ∫⁻ X : n → ℝ, ENNReal.ofReal (relSq (fun _ => 1) (fine X)) ∂normal fun _ => 1 := by
  have d0 := δ_pos
  have mom : ∀ (β : ℝ≥0), ∫⁻ v : n → ℝ, ENNReal.ofReal (relSq (fun _ => 1) v + 2816 * δ ^ 2)
      ∂normalAt (fun _ => 0) (fun _ => β) = ENNReal.ofReal (2816 * β + 2816 * δ ^ 2) := fun β => by
    have i0 : Integrable (fun t : ℝ => t ^ 2 / ((1 : ℝ≥0) : ℝ)) (gaussianReal 0 β) := by
      simpa using integrable_sq_gaussianReal 0 β 0
    have i1 : ∀ i, Integrable (fun v : n → ℝ => v i ^ 2 / ((1 : ℝ≥0) : ℝ)) (normalAt (fun _ => 0) fun _ => β) :=
      fun i => integrable_comp_eval (μ := fun _ => gaussianReal 0 β) (i := i) i0
    have i2 : Integrable (relSq (fun _ : n => 1)) (normalAt (fun _ => 0) fun _ => β) :=
      integrable_finsetSum _ fun i _ => i1 i
    have i3 : Integrable (fun v : n → ℝ => relSq (fun _ => 1) v + 2816 * δ ^ 2) (normalAt (fun _ => 0) fun _ => β) :=
      i2.add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun v => add_nonneg
      (Finset.sum_nonneg fun i _ => by positivity) (by positivity)), integral_add i2 (integrable_const _)]
    unfold relSq
    rw [integral_finsetSum _ fun i _ => i1 i]
    have : ∀ i, ∫ v : n → ℝ, v i ^ 2 / ((1 : ℝ≥0) : ℝ) ∂normalAt (fun _ => 0) (fun _ => β) = β := fun i => by
      have := integral_comp_eval (μ := fun _ : n => gaussianReal 0 β) (i := i) i0.aestronglyMeasurable
      refine this.trans ?_
      simpa using integral_sq_gaussianReal 0 β 0
    simp only [this]
    simp [hK]
  have t1 := tail_small hK one_pos (x := 0) (by simp [relSq])
    (G := fun v => ENNReal.ofReal (relSq (fun _ => 1) v + 2816 * δ ^ 2)) (by fun_prop)
  simp only [Pi.zero_apply, zero_mul, zero_div, Finset.sum_const_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, mul_zero, mom] at t1
  have t2 : ∫⁻ v in ball 1, ENNReal.ofReal (relSq (fun _ : n => 1) v + 2816 * δ ^ 2) ∂normal (fun _ => 1) ≤
      ∫⁻ X : n → ℝ, ENNReal.ofReal (relSq (fun _ => 1) (fine X)) ∂normal fun _ => 1 := by
    refine (setLIntegral_mono' (measurableSet_ball 1) fun v hv => ENNReal.ofReal_le_ofReal ?_).trans
      (setLIntegral_le_lintegral _ _)
    have e : (2816 : ℝ) * δ ^ 2 = ∑ _i : n, δ ^ 2 := by simp [hK]
    simp only [relSq, e, ← Finset.sum_add_distrib, NNReal.coe_one, div_one]
    exact Finset.sum_le_sum fun i _ => (round_close (abs_le_of_sq_le_sq' (by simpa using coord_le one_pos hv i)
      (by norm_num) |> abs_le.mpr)).2
  have t3 := lintegral_add_compl (μ := normal fun _ : n => 1)
    (fun v => ENNReal.ofReal (relSq (fun _ => 1) v + 2816 * δ ^ 2)) (measurableSet_ball 1)
  have t4 := mom 1
  change ∫⁻ v, _ ∂normal (fun _ => 1) = _ at t4
  rw [t4] at t3
  have t5 := t3.ge.trans (add_le_add t2 t1)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)] at t5
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (2816 * δ ^ 2)) ENNReal.ofReal_ne_top).mp ?_
  refine le_trans (by simp) (t5.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)))
  norm_num [δ]

lemma test_fine {ν : n → ℝ} (hν : relSq (fun _ => 1) ν ≤ (1 / 2 ^ 22) ^ 2) (p : n → Pat) :
    1 / 2 * Real.exp (logRatio (fun _ => 1) (fun i => real (p i)) ν) ≤ 1 := by
  have h1 : logRatio (fun _ => 1) (fun i => real (p i)) ν ≤ Real.log 2 := by
    refine (logRatio_le_linear (fun _ => one_pos) _ _).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (256 * (1 / 2 ^ 22)) fun i _ => ?_).trans
      (by simp only [Finset.card_univ, hK, nsmul_eq_mul]; linarith [Real.log_two_gt_d9])
    have h2 : |ν i| ≤ 1 / 2 ^ 22 := abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using coord_le one_pos hν i) (by positivity))
    simp only [NNReal.coe_one, div_one]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_real_le _) h2 (abs_nonneg _) (by norm_num)
  have := Real.exp_le_exp.mpr h1
  rw [Real.exp_log two_pos] at this
  linarith

end LowerBounds.Squares.Witness

end
