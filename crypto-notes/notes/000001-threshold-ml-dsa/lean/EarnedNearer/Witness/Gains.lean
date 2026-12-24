import EarnedNearer.Witness.Claims
import EarnedNearer.Proof.Costs
/-! # The costs at the numbers of one row -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped

theorem mean_exp (c l : ℝ) : ∫ n, exp (c + l * n) ∂gaussianReal 0 1 = exp (c + l ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) l
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  simp only [exp_add, integral_const_mul, h]
theorem integrable_exp (c l : ℝ) : Integrable (fun n => exp (c + l * n)) (gaussianReal 0 1) := by
  simp only [exp_add]; exact (integrable_exp_mul_gaussianReal l).const_mul _
theorem ramp_le_exp {l : ℝ} (hl : 0 < l) (b c : ℝ) : ramp b c ≤ exp (l * c - 1 + (l * b) ^ 2 / 2) / l := by
  rw [← mean_exp, ← integral_div]
  refine integral_mono (integrable_ramp b c) ((integrable_exp _ _).div_const l) fun n => max_le ?_ (by positivity)
  rw [le_div_iff₀ hl]
  have := add_one_le_exp (l * c - 1 + l * b * n)
  linarith
theorem pair_le_exp {l : ℝ} (hl : 0 < l) (c b b' : ℝ) : ∫ u, ramp b' (c + b * u) ^ 2 ∂gaussianReal 0 1 ≤
    exp (2 * l * c - 2 + l ^ 2 * (b' ^ 2 + 2 * b ^ 2)) / l ^ 2 := by
  rw [show 2 * l * c - 2 + l ^ 2 * (b' ^ 2 + 2 * b ^ 2) = 2 * l * c - 2 + (l * b') ^ 2 + (2 * l * b) ^ 2 / 2 by ring, ← mean_exp,
    ← integral_div]
  refine integral_mono (integrable_ramp_sq c b b') ((integrable_exp _ _).div_const _) fun u => ?_
  refine (pow_le_pow_left₀ (ramp_nonneg _ _) (ramp_le_exp hl _ _) 2).trans_eq ?_
  rw [div_pow, ← exp_nat_mul]
  congr 2
  push_cast
  ring
/-- Both tails of a standard normal value. -/
theorem tails (x : ℝ) : (gaussianReal 0 1).real {z | x < |z|} ≤ 2 * exp (-(|x| * x) + x ^ 2 / 2) := by
  have m : MeasurableSet {z : ℝ | x < |z|} := measurableSet_lt measurable_const (by fun_prop)
  have i := (integrable_exp (-(|x| * x)) x).add (integrable_exp (-(|x| * x)) (-x))
  rw [← integral_indicator_one m]
  refine (integral_mono ((integrable_const 1).indicator m) i fun z => ?_).trans_eq ?_
  · by_cases c : x < |z|
    · rw [Set.indicator_of_mem (by exact c), Pi.one_apply, Pi.add_apply]
      have k : |x| * x ≤ |x * z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left c.le (abs_nonneg x)
      rcases le_abs.1 k with k | k
      · exact le_add_of_le_of_nonneg (one_le_exp (by linarith)) (exp_pos _).le
      · exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp (by linarith))
    · rw [Set.indicator_of_notMem (by exact c), Pi.add_apply]; positivity
  · rw [integral_add' (integrable_exp _ _) (integrable_exp _ _), mean_exp, mean_exp, neg_sq, two_mul]
theorem exp_le_pow (n : ℕ) {x : ℝ} (h : x ≤ -(n / 2)) : exp x ≤ 0.6066 ^ n := by
  have a : exp (-(1 / 2)) ≤ 0.6066 := by
    refine pow_le_pow_left₀ (exp_pos _).le (le_refl _) 1 |>.trans' (by rw [pow_one]) |>.trans ?_
    rw [pow_one]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num]
    exact exp_neg_one_lt_d9.le.trans (by norm_num)
  refine (exp_le_exp.2 h).trans ?_
  rw [show -((n : ℝ) / 2) = n * -(1 / 2) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le a n
/-- A lower bound on the positive part, from one interval of the density. -/
theorem le_ramp {b c x w δ : ℝ} (b0 : 0 ≤ b) (x0 : 0 ≤ x) (w0 : 0 ≤ w) (δ0 : 0 ≤ δ) (h : δ ≤ c + b * x) :
    δ * (w * (0.3989 * exp (-(x + w) ^ 2 / 2))) ≤ ramp b c := by
  have r : √(2 * π) ≤ 2.5067 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have r' : 0.3989 ≤ (√(2 * π))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]; exact r.trans (by norm_num)
  have mass : w * (0.3989 * exp (-(x + w) ^ 2 / 2)) ≤ (gaussianReal 0 1).real (Set.Icc x (x + w)) := by
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ z)]
    have k := setIntegral_mono_on (μ := volume) (s := Set.Icc x (x + w)) (f := fun _ => 0.3989 * exp (-(x + w) ^ 2 / 2))
      (g := gaussianPDFReal 0 1) (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun z hz => by
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        refine mul_le_mul r' (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
        have := pow_le_pow_left₀ (x0.trans hz.1) hz.2 2
        linarith
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left] at k
  refine (mul_le_mul_of_nonneg_left mass δ0).trans ?_
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const δ measurableSet_Icc]
  refine integral_mono ((integrable_const δ).indicator measurableSet_Icc) (integrable_ramp b c) fun z => ?_
  by_cases c : z ∈ Set.Icc x (x + w)
  · rw [Set.indicator_of_mem c]
    exact le_max_of_le_left (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left c.1 b0)))
  · rw [Set.indicator_of_notMem c]; exact le_max_right _ _

theorem eps_le : (1 / 2 ^ 1500 : ℝ) ≤ 1 / 2 ^ 30 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
theorem fit : Fit choice 70 1.1757 9 3 :=
  ⟨⟨by norm_num [choice], ⟨by unfold choice; positivity, eps_le⟩, by norm_num [choice], by norm_num [choice], by norm_num⟩,
    ⟨by norm_num, by norm_num [choice], by unfold choice; positivity⟩, by norm_num⟩
/-- The error of narrowing at ε₁ = 2^-1500 and ζ' = 2^-8. -/
theorem en_le {κ : Choice} (e : κ.ε = 1 / 2 ^ 1500) (z : κ.ζ' = 1 / 2 ^ 8) (h1 : κ.ζ * κ.g0 ^ 2 / (2 * (1 - κ.ζ)) ≤ 985) (h2 : 70 ≤ κ.g0) :
    κ.en ≤ 1.004 := by
  have root : √(1 / 2 ^ 8 : ℝ) = 1 / 16 := by rw [show (1 / 2 ^ 8 : ℝ) = (1 / 16) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have g : exp (κ.ζ * κ.g0 ^ 2 / (2 * (1 - κ.ζ))) ≤ 2 ^ 1422 := by
    have := log_two_gt_d9
    rw [← exp_log (by positivity : (0 : ℝ) < 2 ^ 1422), log_pow]
    exact exp_le_exp.2 (h1.trans (by norm_num; linarith))
  have s : (1 / 2 ^ 1500 : ℝ) * 2 ^ 1422 = 1 / 2 ^ 78 := by
    rw [show 1500 = 78 + 1422 from rfl, pow_add]
    have : (2 : ℝ) ^ 1422 ≠ 0 := by positivity
    generalize (2 : ℝ) ^ 1422 = y at *
    field_simp
  have c := eps_le
  have c0 : (0 : ℝ) ≤ 1 / 2 ^ 1500 := by positivity
  have a := mul_le_mul_of_nonneg_left g c0
  rw [s] at a
  have T : (gaussianReal 0 1).real {x : ℝ | κ.g0 * (1 / 16) < |x|} ≤ 2 * 0.6066 ^ 19 := by
    refine (tails _).trans (mul_le_mul_of_nonneg_left (exp_le_pow 19 ?_) zero_le_two)
    rw [abs_of_nonneg (by linarith)]
    push_cast
    nlinarith
  have T0 : 0 ≤ (gaussianReal 0 1).real {x : ℝ | κ.g0 * (1 / 16) < |x|} := measureReal_nonneg
  rw [Choice.en, Choice.narrow, e, z, root]
  generalize (1 / 2 ^ 1500 : ℝ) = ε at *
  generalize exp (κ.ζ * κ.g0 ^ 2 / (2 * (1 - κ.ζ))) = E at *
  generalize (gaussianReal 0 1).real {x : ℝ | κ.g0 * (1 / 16) < |x|} = w at *
  have k := mul_le_mul c T T0 (by norm_num)
  clear s g h1 h2 root e z
  rw [div_le_iff₀ (by linarith), div_div_eq_mul_div, div_one]
  norm_num at *
  linarith
theorem e1_le : choice.e1 ≤ 1.000001 := by
  have c := eps_le
  show (1 + 1 / 2 ^ 1500 : ℝ) / (1 - 1 / 2 ^ 1500) ≤ _
  generalize (1 / 2 ^ 1500 : ℝ) = ε at *
  rw [div_le_iff₀ (by linarith)]
  linarith
theorem log_bounds : 0.1615 ≤ log 1.1757 ∧ log 1.1757 ≤ 0.162 := by
  refine ⟨?_, ?_⟩
  · have := le_log_one_add_of_nonneg (x := 0.1757) (by norm_num)
    norm_num at this ⊢
    linarith
  · rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
theorem root_sq : √(1 - choice.ζ') ^ 2 = 255 / 256 := by rw [sq_sqrt (by norm_num [choice])]; norm_num [choice]
theorem clip_ramp : choice.clip 1.1757 0.03 =
    choice.en * (ramp (0.03 / √(1 - choice.ζ')) (0.03 ^ 2 / 2 - log 1.1757) + 1.1757 * (1 / 2 ^ 57)) := by
  unfold Choice.clip ramp Choice.wide
  congr 3 with z
  congr 1
  ring
theorem clip_le : choice.clip 1.1757 0.03 ≤ 2e-9 := by
  have en : choice.en ≤ 1.004 := en_le rfl rfl (by norm_num [choice]) (by norm_num [choice])
  have r := ramp_le_exp (l := 170) (by norm_num) (0.03 / √(1 - choice.ζ')) (0.03 ^ 2 / 2 - log 1.1757)
  have r0 := ramp_nonneg (0.03 / √(1 - choice.ζ')) (0.03 ^ 2 / 2 - log 1.1757)
  have e := exp_le_pow 30 (x := 170 * (0.03 ^ 2 / 2 - log 1.1757) - 1 + (170 * (0.03 / √(1 - choice.ζ'))) ^ 2 / 2) (by
    rw [mul_pow, div_pow, root_sq]; push_cast; linarith [log_bounds.1])
  rw [clip_ramp]
  refine (mul_le_mul en (add_le_add (r.trans (div_le_div_of_nonneg_right e (by norm_num))) le_rfl) (by positivity) (by norm_num)).trans ?_
  norm_num
theorem exp_ge : 0.36787944116 ^ 17 * 1.35 ≤ exp (-(5.57 + 0.2) ^ 2 / 2) := by
  rw [show (-(5.57 + 0.2) ^ 2 / 2 : ℝ) = (17 : ℕ) * -1 + 0.35355 by norm_num, exp_add, exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_neg_one_gt_d9.le 17) (by linarith [add_one_le_exp (0.35355 : ℝ)]) (by norm_num)
    (by positivity)
theorem le_slope : 0.03 ≤ 0.03 / √(1 - choice.ζ') :=
  le_div_self (by norm_num) (sqrt_pos.2 (by norm_num [choice])) (sqrt_le_one.2 (by norm_num [choice]))
theorem le_clipped : 4e-9 ≤ choice.meanOf 1.1757 (clipped 384) 0.03 := by
  have s := le_slope
  have r := le_ramp (b := 0.03 / √(1 - choice.ζ')) (c := 0.03 ^ 2 / 2 - log 1.1757 - 1 / 384) (x := 5.57) (w := 0.2) (δ := 0.0029)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith [log_bounds.2])
  have e := exp_ge
  have k : 384 * ramp (0.03 / √(1 - choice.ζ')) (0.03 ^ 2 / 2 - log 1.1757 - 1 / 384) ≤ choice.meanOf 1.1757 (clipped 384) 0.03 := by
    rw [ramp, ← integral_const_mul]
    refine integral_mono ((integrable_ramp _ _).const_mul _) ((ramp_clipped (by norm_num)).integrable _ _ _) fun z => ?_
    have w : 0.03 ^ 2 / 2 - log 1.1757 - 1 / 384 + 0.03 / √(1 - choice.ζ') * z = choice.wide 1.1757 0.03 z - 1 / 384 := by
      unfold Choice.wide; ring
    dsimp only
    rw [w, mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    refine max_le ?_ ((ramp_clipped (by norm_num)).nonneg _)
    unfold clipped
    split_ifs with c
    · linarith [exp_pos (-384 * choice.wide 1.1757 0.03 z)]
    · linarith
  norm_num at e r ⊢
  norm_num at k
  linarith
theorem le_clip : 2.4e-11 ≤ choice.clip 1.1757 0.03 := by
  have s := le_slope
  have r := le_ramp (b := 0.03 / √(1 - choice.ζ')) (c := 0.03 ^ 2 / 2 - log 1.1757) (x := 5.57) (w := 0.2) (δ := 0.00555)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith [log_bounds.2])
  have e := exp_ge
  have en := fit.e1_ge.trans fit.e1_le_en
  have r0 := ramp_nonneg (0.03 / √(1 - choice.ζ')) (0.03 ^ 2 / 2 - log 1.1757)
  rw [clip_ramp]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) en)
  refine le_add_of_le_of_nonneg (le_trans ?_ r) (by positivity)
  norm_num at e ⊢
  linarith
theorem pair_le : pairMean choice 1.1757 3 0.03 ≤ 6e-8 ^ 2 := by
  rw [pairMean_eq]
  refine (pair_le_exp (l := 135) (by norm_num) _ _ _).trans ?_
  refine (div_le_div_of_nonneg_right (exp_le_pow 47 ?_) (by norm_num)).trans (by norm_num)
  rw [div_pow, div_pow, mul_pow, mul_pow, root_sq, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
  push_cast
  linarith [log_bounds.1]
theorem norm2_le : norm2 choice 70 1.1757 3 0.03 ≤ 6.1e-8 := by
  have en : enHalf choice 70 ≤ 1.004 := en_le rfl rfl (by norm_num [choice]) (by norm_num [choice])
  have en0 := fit.e1_ge.trans fit.e1_le_enHalf
  have e0 := fit.e1_ge
  have p : √(pairMean choice 1.1757 3 0.03) ≤ 6e-8 := sqrt_le_iff.2 ⟨by norm_num, pair_le⟩
  have x : exp (0.03 ^ 2 / 2) ≤ 3 := (exp_le_exp.2 (by norm_num)).trans (exp_one_lt_d9.le.trans (by norm_num))
  have e1 := e1_le
  show choice.e1 ^ (2 * 3) * enHalf choice 70 * √(pairMean choice 1.1757 3 0.03) + choice.e1 * (1 / 2 ^ 57) * 1.1757 * exp (0.03 ^ 2 / 2) ≤ _
  calc _ ≤ (1.000001 : ℝ) ^ (2 * 3) * 1.004 * 6e-8 + 1.000001 * (1 / 2 ^ 57) * 1.1757 * 3 := by gcongr
    _ ≤ _ := by norm_num

theorem gains : Gains := by
  have hi := clip_le
  have lo := le_clip
  have a : choice.a = 384 := rfl
  have f : 1 / 2 ^ 27 ≤ first choice 1.1757 0.03 := by
    have l := log_le_sub_one_of_pos (x := 1 - choice.clip 1.1757 0.03) (by linarith)
    rw [first, a]
    norm_num at lo ⊢
    linarith
  refine ⟨fit, hi.trans (by norm_num), ?_, f, ?_⟩
  · have l := one_sub_inv_le_log_of_pos (x := 1 - choice.clip 1.1757 0.03) (by linarith)
    have i : (1 - choice.clip 1.1757 0.03)⁻¹ ≤ 1 + 1e-8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num at hi ⊢
      linarith
    have x : exp (1 / 2 ^ 10) ≤ 1.002 := by
      have := exp_bound_div_one_sub_of_interval' (x := 1 / 2 ^ 10) (by norm_num) (by norm_num)
      exact this.le.trans (by norm_num)
    have n0 := fit.norm2_nonneg 0.03
    have n := norm2_le
    rw [gamma, if_pos (by rw [first, a]; push_cast; linarith), a]
    refine (min_le_right _ _).trans ?_
    calc _ ≤ ((3 : ℕ) : ℝ) * 384 ^ 2 / 2 * 1.002 * 6.1e-8 ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  · rw [releaseCost_eq]
    refine le_min ?_ (le_trans (by norm_num) f)
    have m := le_clipped
    have en := fit.e1_ge.trans fit.e1_le_en
    have x : 1 ≤ exp (2 * choice.a * choice.clip 1.1757 0.03) := one_le_exp (by rw [a]; positivity)
    rw [a] at x ⊢
    calc (1 / 2 ^ 28 : ℝ) ≤ 1 * 1 * 1.1757 * (1 / 1.1757 * 4e-9 + 0) := by norm_num
      _ ≤ _ := by gcongr; positivity

theorem live : Live := by
  intro ι _ _ V hV
  refine ⟨fun ν ν0 => ?_, fun d0 M v d => ⟨fun y => min 1 (exp (theta V M v y)), fun y =>
    ⟨le_min zero_le_one (exp_pos _).le, sub_le_self _ d, le_rfl⟩⟩⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨Pi.single j (ν * √(V j)), ?_⟩
  rw [len, sum_eq_single j (fun i _ h => by simp [h]) (by simp), Pi.single_eq_same, mul_pow, sq_sqrt (hV j).le,
    mul_div_cancel_right₀ _ (hV j).ne', sqrt_sq ν0]
end EarnedNearer.Witness
