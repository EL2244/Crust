import RimeCapped.Witness.Small
import RimeCapped.Witness.Quadratic
import RimeCapped.Witness.ZeroPath
/-! # A small row on stock pieces -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset MeasureTheory ProbabilityTheory Real Common Row

/-- The small row on stock pieces. The whole shift is tested, so there is no ledger, and the key check has nothing to test. -/
def stock (m : ℕ) : Row :=
  { small m with
    stock := true, σ1 := √(20 / 3), σ2 := √(20 / 3), υ1 := 0, υ2 := 0, η := 0, pool1 := 0, pool2 := 0, M := 81, χ := 1000, ϑ1 := 0, ϑ2 := 0
    B := 0, Ω0 := 600, level := fun _ => 1, check := fun _ _ => True }
/-- **A small row on stock pieces meets the premises.** Each challenge of weight 49 is admitted on each set, the rate above the top level is under
2^-400, and with samplers that meet the premise on draws the honest run signs with positive chance, on a path with the matrix 0. -/
def StockFits : Prop := ∀ m, 1 ≤ m → m ≤ 256 → Fit (stock m) smallChoice ∧ topRate (stock m) ≤ 1 / 2 ^ 400 ∧
  ∃ D : Draws (stock m), D.Near smallChoice ∧ ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid msg) (Signed D 55 msg)

set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {m : ℕ}
theorem lintegral_energy (n : ℕ) {a t u : ℝ} (e : t * a ^ 2 ≤ u) (t0 : 0 ≤ t) (hu : 2 * u < 1) :
    ∫⁻ x, .ofReal (exp (t * energy x)) ∂normal n a ≤ .ofReal (exp ((n * 256 : ℕ) * (u + u ^ 2 / (1 - 2 * u)))) := by
  have u0 : 0 ≤ t * a ^ 2 := by positivity
  have one : ∫⁻ y, .ofReal (exp (t * y ^ 2)) ∂gaussianReal 0 (a ^ 2).toNNReal ≤ .ofReal (exp (u + u ^ 2 / (1 - 2 * u))) := by
    have : gaussianReal 0 (a ^ 2).toNNReal = (gaussianReal 0 1).map (a * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg a))
    rw [this, lintegral_map (by fun_prop) (by fun_prop)]
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ u * y ^ 2 from ?_))) ?_
    · rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right e (sq_nonneg y)
    · rw [lintegral_square hu]; exact ENNReal.ofReal_le_ofReal (inv_sqrt_le le_rfl (u0.trans e) hu)
  simp only [energy, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [normal, Check.lintegral_pi_prod _ (f := fun _ y => .ofReal (exp (t * y ^ 2))) fun _ => by fun_prop, exp_nat_mul,
    ENNReal.ofReal_pow (exp_pos _).le, prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left' one _
theorem stock_nu {c : Challenge} (hc : Peak 2401 c) (I : Places m) (x : Centre) :
    1000 * nu (ρ := stock m) I c x ^ 2 ≤ 0.0042 * energy x.1 + 0.036 * energy x.2 := by
  have v (p : Place) : (8184 : ℝ) ^ 2 ≤ var (ρ := stock m) I p := by
    unfold var; split_ifs
    exacts [le_rfl, show (8184 : ℝ) ^ 2 ≤ 16368 ^ 2 by norm_num]
  have h1 : ∑ i, ((stock m).shift c x).1 i * ((stock m).shift c x).1 i / (stock m).V1 = energy (scale c x.1) / 24000 ^ 2 := by
    rw [energy, sum_div]
    exact sum_congr rfl fun i _ => show (1 - 0) * scale c x.1 i * ((1 - 0) * scale c x.1 i) / 24000 ^ 2 = scale c x.1 i ^ 2 / 24000 ^ 2 by ring
  have h2 : ∑ p, ((stock m).shift c x).2 p * ((stock m).shift c x).2 p / var (ρ := stock m) I p ≤ energy (scale c x.2) / 8184 ^ 2 := by
    rw [energy, sum_div]
    refine sum_le_sum fun p _ => (div_le_div_of_nonneg_left (mul_self_nonneg _) (by norm_num) (v p)).trans_eq ?_
    exact show (1 - 0) * scale c x.2 p * ((1 - 0) * scale c x.2 p) / 8184 ^ 2 = scale c x.2 p ^ 2 / 8184 ^ 2 by ring
  have p1 := hc.lift x.1; have p2 := hc.lift x.2
  have := energy_nonneg x.1; have := energy_nonneg x.2
  unfold nu Row.inner
  rw [sq_sqrt (add_nonneg (h1.symm ▸ div_nonneg (energy_nonneg _) (by norm_num))
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (le_trans (by norm_num) (v p)))), h1]
  linarith
theorem stock_admissible {c : Challenge} (hc : Peak 2401 c) (I : Places m) : Admissible (ρ := stock m) I c := by
  have (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  have s : √(20 / 3 : ℝ) ^ 2 = 20 / 3 := sq_sqrt (by norm_num)
  have meas (n : ℕ) (t : ℝ) : Measurable fun x : Fin n → ℝ => ENNReal.ofReal (exp (t * energy x)) := by unfold energy; fun_prop
  refine (lintegral_mono (g := fun x : Centre => .ofReal (exp (0.0042 * energy x.1)) * .ofReal (exp (0.036 * energy x.2))) fun x => ?_).trans ?_
  · dsimp only
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have := stock_nu hc I x
    change 1000 * _ - (0 * energy x.1 + 0 * energy x.2 - 0) ≤ _
    linarith
  rw [lintegral_prod_mul (f := fun x => .ofReal (exp (0.0042 * energy x))) (g := fun x => .ofReal (exp (0.036 * energy x)))
    (meas _ _).aemeasurable (meas _ _).aemeasurable]
  refine (mul_le_mul' (lintegral_energy 5 (u := 0.028) (show _ * √(20 / 3 : ℝ) ^ 2 ≤ _ by rw [s]; norm_num) (by norm_num) (by norm_num))
    (lintegral_energy 6 (u := 0.24) (show _ * √(20 / 3 : ℝ) ^ 2 ≤ _ by rw [s]; norm_num) (by norm_num) (by norm_num))).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ (600 : ℝ) by norm_num))
theorem stock_clip : smallChoice.clip 81 1 ≤ 1 / 2 := by
  have wide (z : ℝ) : max (smallChoice.wide 81 1 z) 0 ≤ z ^ 2 / 10 := by
    refine max_le ?_ (by positivity)
    have l : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).2 exp_one_lt_three.le
    have l' : log 81 = 4 * log 3 := by rw [show (81 : ℝ) = 3 ^ 4 by norm_num, log_pow]; norm_num
    have w : (z / √(1 - 1 / 4)) ^ 2 = z ^ 2 * 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; ring
    change 1 * z / √(1 - 1 / 4) + 1 ^ 2 / 2 - log 81 ≤ _
    rw [one_mul]
    nlinarith [sq_nonneg (z / √(1 - 1 / 4) - 20 / 3)]
  have two : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at this
    exact this.symm
  have int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have h : ∫ z, max (smallChoice.wide 81 1 z) 0 ∂gaussianReal 0 1 ≤ 1 / 10 := by
    refine (integral_mono_of_nonneg (.of_forall fun z => le_max_right _ _) (int.div_const 10) (.of_forall wide)).trans_eq ?_
    rw [integral_div, two]
  have h0 : 0 ≤ ∫ z, max (smallChoice.wide 81 1 z) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  refine (mul_le_mul small_en (add_le_add h (show _ ≤ (81 : ℝ) * (1 / 2 ^ 57) from le_rfl))
    (add_nonneg h0 (show (0 : ℝ) ≤ 81 * (1 / 2 ^ 57) by positivity)) (by norm_num)).trans (by norm_num)
theorem stock_fit (h1 : 1 ≤ m) (h2 : m ≤ 256) : Fit (stock m) smallChoice := by
  have F := smallFits m h1 h2
  have s : √(20 / 3 : ℝ) ^ 2 = 20 / 3 := sq_sqrt (by norm_num)
  refine ⟨F.sizes, F.variances, ?_, ⟨F.fine.1, ?_⟩, ?_, ?_, ⟨?_, F.smoothing.2⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, stock_clip⟩,
    ⟨zero_le_one, fun z hz => absurd hz (Nat.not_lt_zero z)⟩, F.passes, fun I c hc => ⟨hc, stock_admissible (peak_ball hc) I⟩,
    fun x s _ => ⟨by simp [Row.excess, stock], fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨F.coarse (0, _) List.mem_cons_self, F.coarse (0, _) List.mem_cons_self⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨F.fine.2 0 (by simp), F.fine.2 0 (by simp)⟩
  · norm_num [stock, small]
  · exact ⟨sqrt_pos.2 (by norm_num), sqrt_pos.2 (by norm_num), by norm_num [stock], le_rfl, le_rfl, (if_pos rfl).mpr ⟨s, s, rfl, rfl, rfl, rfl⟩⟩
  all_goals norm_num [stock, smallChoice, Choice.a0]
theorem stockFits : StockFits := fun m h1 h2 => by
  obtain ⟨o, ho⟩ := exists_ball
  refine ⟨stock_fit h1 h2, ?_, ?_⟩
  · have : exp (-400) ≤ 1 / 2 ^ 560 := by
      rw [exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc (2 : ℝ) ^ 560 = (2 ^ 7) ^ 80 := by rw [← pow_mul]
        _ ≤ (exp 1 ^ 5) ^ 80 := by gcongr; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5)
        _ = _ := by rw [← pow_mul, ← exp_nat_mul]; norm_num
    change 2 ^ 130 * (2 * exp (600 - 1000 * 1 ^ 2)) ≤ (1 / 2 ^ 400 : ℝ)
    rw [show (600 - 1000 * 1 ^ 2 : ℝ) = -400 by norm_num]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this zero_le_two) (by positivity)).trans (by
      rw [show (2 : ℝ) ^ 560 = 2 ^ 160 * 2 ^ 400 by rw [← pow_add]]; generalize hy : (2 : ℝ) ^ 400 = y
      have : 0 < y := hy ▸ by positivity
      field_simp; norm_num)
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (small_places_zero h2 0 ⟨0, one_pos⟩)
  refine zero_signs (stock_fit h1 h2) le_rfl (by norm_num [smallChoice]) le_rfl (by norm_num [smallChoice]) (by norm_num [smallChoice, stock]) ?_
    (s := Fin.elim0) (fun i => i.elim0) trivial (fun _ _ _ => trivial) (keys := rowKeys m) (I := I) (o := o) one_pos
    (fun e => Subsingleton.elim (α := Fin 1) e ⟨0, one_pos⟩ ▸ hI) ho (fun _ => show size (0 : Vec 5 ℤ) < _ by simp [size])
    ⟨le_of_lt (by decide : 2 < 1024), ⟨fun v => by simp [Books.empty, Books.reserve1, stock], fun v => by simp [Books.empty, Books.reserve2, stock]⟩,
      (by decide : 0 < 1024)⟩
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨0, ?_, smul_zero _⟩
  have b (n) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support := (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, by simp, rfl⟩
  simp only [Stock.key, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, b 5, 0, b 6, rfl⟩
end RimeCapped.Wit
