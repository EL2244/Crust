import AllLive.Witness.SharpTails
import AllLive.Witness.WiderData
/-! # A checked envelope bounds the smoothed deviation -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open MomentMatching.Proof (asm_Rf_mono asm_Rf_nonneg asm_Rf_meas)

theorem gap_smooth_wide {s : ℝ} (hs : 0.44 ≤ s) (x : ℝ) : ∫ ξ, gap stock3of5 plain0.window (x + s * ξ) ∂γ1 ≤ 4 / 10 ^ 10 := by
  have s0 : 0 < s := by linarith
  have p : 0 < stock3of5.p := by linarith [plain0.half]
  set T : Set ℝ := ⋃ j ∈ range 401, Set.Ico ((edge stock3of5 j - εθ + stock3of5.B - x) / s) ((edge stock3of5 j + εθ + stock3of5.B - x) / s)
  have mT : MeasurableSet T := measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have le (ξ : ℝ) : gap stock3of5 plain0.window (x + s * ξ) ≤ T.indicator (fun _ => 8) ξ := by
    refine (gap_le plain0 _).trans (Set.indicator_apply_le' (fun c => ?_) fun _ => Set.indicator_nonneg (fun _ _ => by norm_num) _)
    obtain ⟨j, hj, c⟩ := Set.mem_iUnion₂.1 c
    rw [Set.indicator_of_mem (show ξ ∈ T from Set.mem_iUnion₂.2
      ⟨j, hj, (div_le_iff₀' s0).2 (by linarith [c.1]), (lt_div_iff₀' s0).2 (by linarith [c.2])⟩)]
  have η : εθ ≤ 5.7 / 10 ^ 14 := by unfold εθ; norm_num
  have m : γ1 T ≤ .ofReal (4 / 10 ^ 10 / 8) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ (.ofReal (1.9 * εθ)) fun j _ =>
      (γ1_Ico_le le_rfl fun _ _ => abs_nonneg _).trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_)
    · rw [← sub_div, show edge stock3of5 j + εθ + stock3of5.B - x - (edge stock3of5 j - εθ + stock3of5.B - x) = 2 * εθ by ring]
      have : 2 * εθ / s ≤ 4.6 * εθ := (div_le_iff₀ s0).2 (by nlinarith [εθ_pos])
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith [εθ_pos]
    · rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => gap_nonneg p _) ((integrable_const 8).indicator mT) (ae_of_all _ le)).trans ?_
  rw [integral_indicator_const _ mT, smul_eq_mul]
  have := ENNReal.toReal_le_of_le_ofReal (by norm_num) m
  rw [Measure.real]; linarith
theorem smooth_near_wide (hp : RateNear) {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ θ, env0.ψm θ ≤ f θ) (h2 : ∀ θ, f θ ≤ env0.ψp θ)
    {s : ℝ} (hs : 0.44 ≤ s) (x : ℝ) : |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + s * ξ) - 1) ∂γ1| ≤
      |smoothF stock3of5 s (stock3of5.B ^ 2 * (1 - s ^ 2) / 2) (x - stock3of5.B * (1 - s ^ 2))| + 4 / 10 ^ 10 := by
  have p : 0 < stock3of5.p := by linarith [hp.1]
  have w1 (θ : ℝ) : env0.ψm θ ≤ stock3of5.W θ := (env0.le θ θ (by simp [εθ_pos.le])).1
  have w2 (θ : ℝ) : stock3of5.W θ ≤ env0.ψp θ := (env0.le θ θ (by simp [εθ_pos.le])).2
  have bd {g : ℝ → ℝ} (hg : Measurable g) (a : ∀ θ, env0.ψm θ ≤ g θ) (b : ∀ θ, g θ ≤ env0.ψp θ) :
      Integrable (fun ξ => Rf stock3of5.B stock3of5.p g (x + s * ξ)) γ1 :=
    integrable_bdd (asm_Rf_meas hg) (c := 2) (fun u => by
      have := abs_le.1 (dev_le_one hp (asm_Rf_mono p a u) (asm_Rf_mono p b u)); rw [abs_le]; constructor <;> linarith) x s
  have i1 := bd hf h1 h2
  have i2 := bd measurable_W w1 w2
  have ig : Integrable (fun ξ => gap stock3of5 plain0.window (x + s * ξ)) γ1 :=
    (bd env0.mp env_m_le_p fun _ => le_rfl).sub (bd env0.mm (fun _ => le_rfl) env_m_le_p)
  have d : |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + s * ξ) - Rf stock3of5.B stock3of5.p stock3of5.W (x + s * ξ)) ∂γ1| ≤ 4 / 10 ^ 10 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (i1.sub i2).abs ig fun ξ => ?_).trans (gap_smooth_wide hs x))
    have a1 := asm_Rf_mono (B := stock3of5.B) p h1 (x + s * ξ); have a2 := asm_Rf_mono (B := stock3of5.B) p h2 (x + s * ξ)
    have a3 := asm_Rf_mono (B := stock3of5.B) p w1 (x + s * ξ); have a4 := asm_Rf_mono (B := stock3of5.B) p w2 (x + s * ξ)
    simp only [gap, Pi.sub_apply]; rw [abs_le]; constructor <;> linarith
  rw [integral_sub i1 i2, smooth_closed] at d
  rw [integral_sub i1 (integrable_const 1), integral_const, probReal_univ, one_smul]
  obtain ⟨d1, d2⟩ := abs_le.1 d
  generalize smoothF _ _ _ _ = F at *
  rw [abs_le]; constructor <;> linarith [le_abs_self F, neg_abs_le F]
theorem Rising.le_step {D : List ℕ} (hD : Rising D) {x : ℝ} {k : ℕ} (h : k ≤ ⌈20 * x⌉₊) : (lvl D k : ℝ) / 10 ^ 7 ≤ stepEnv D x :=
  div_le_div_of_nonneg_right (by exact_mod_cast hD.mono h) (by positivity)
theorem Rising.step_top {D : List ℕ} (hD : Rising D) {x : ℝ} (h : 198 ≤ ⌈20 * x⌉₊) : stepEnv D x = 1 := by
  have := hD.top h
  rw [stepEnv, show D.getD _ (10 ^ 7) = 10 ^ 7 from this]; norm_num
/-- From the grid to each point, for shifts up to two cells. -/
theorem env_of_grid_wide (hp : RateNear) {s c sh : ℝ} {M : ℚ} {a : List ℚ} {D : List ℕ} (hD : Rising D) (hs : 0 < s)
    (c1 : c ≤ 0.005) (sh0 : 0 < sh) (sh1 : sh < 0.1)
    (hM : 3.4 * (0.0715 ^ 2 + 2 * 0.0715 * (1.34 * (0.4 / s)) + 1.34 * (0.243 / s ^ 2)) ≤ M)
    (ha : ∀ n : ℕ, n < 401 → |smoothF stock3of5 s c (n / 20 - 10)| ≤ a.getD n 0) (ok : coversOk a D M) {x : ℝ} (hx : ⌈20 * |x|⌉₊ < 198) :
    |smoothF stock3of5 s c (x - sh)| + 4 / 10 ^ 10 ≤ stepEnv D |x| := by
  have k := Nat.le_ceil (20 * |x|)
  have k' : (⌈20 * |x|⌉₊ : ℝ) ≤ 197 := by exact_mod_cast Nat.lt_succ_iff.1 hx
  have x1 := le_abs_self x; have x2 := neg_abs_le x
  obtain ⟨i, i1, i2⟩ : ∃ i : ℕ, (i : ℝ) ≤ 20 * (x - sh + 10) ∧ 20 * (x - sh + 10) < i + 1 :=
    ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have u : i < 200 + ⌈20 * |x|⌉₊ := by
    have : (i : ℝ) < 200 + ⌈20 * |x|⌉₊ := by linarith
    exact_mod_cast this
  have l : 197 < i + ⌈20 * |x|⌉₊ := by
    have : (197 : ℝ) < i + ⌈20 * |x|⌉₊ := by linarith
    exact_mod_cast this
  have t := List.all_eq_true.1 ok (i - 1) (List.mem_range.2 (by omega))
  simp only [show i - 1 + 1 = i by omega, decide_eq_true_eq] at t
  have t' := (Rat.cast_le (K := ℝ)).2 t
  push_cast at t'
  refine le_trans (le_trans ?_ t') (hD.le_step (by unfold needWide; omega))
  have V := variation_le
  have V0 : 0 ≤ variation stock3of5 := sum_nonneg fun _ _ => abs_nonneg _
  have i3 : (i : ℝ) ≤ 396 := by exact_mod_cast (by omega : i ≤ 396)
  have G : Real.exp (stock3of5.B * (((i + 1 : ℕ) : ℝ) / 20 - 10) + c) / stock3of5.p ≤ 3.4 := by
    have := Real.exp_bound' (x := 0.72) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
    rw [div_le_iff₀ (by linarith [hp.1])]
    refine (Real.exp_le_exp.2 (show _ ≤ (0.72 : ℝ) by rw [B_eq]; push_cast; linarith)).trans (this.trans ?_)
    norm_num; linarith [hp.1]
  have b := smoothF_between (a := (i : ℝ) / 20 - 10) (t := x - sh) (M := M) hs (by linarith [hp.1]) G
    (le_trans (by rw [B_eq]; gcongr) hM) ⟨by linarith, by push_cast; linarith⟩
  have e : (((i + 1 : ℕ) : ℝ) / 20 - 10 - ((i : ℝ) / 20 - 10)) ^ 2 = 1 / 400 := by push_cast; ring
  rw [e] at b
  linarith [max_le_max (ha i (by omega)) (ha (i + 1) (by omega))]
/-- A checked envelope bounds the deviation of each rule between the two envelopes, after smoothing. -/
theorem Smooth.bounds {e : Smooth} (ok : e.Ok) (hp : RateNear) {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ θ, env0.ψm θ ≤ f θ)
    (h2 : ∀ θ, f θ ≤ env0.ψp θ) (x : ℝ) : |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + √e.v * ξ) - 1) ∂γ1| ≤ stepEnv e.D |x| := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9⟩ := ok
  have p : 0 < stock3of5.p := by linarith [hp.1]
  rcases le_or_gt 198 ⌈20 * |x|⌉₊ with c | c
  · rw [a8.step_top c]; exact abs_integral_le fun ξ => dev_le_one hp (asm_Rf_mono p h1 _) (asm_Rf_mono p h2 _)
  have b1 : (0.44 : ℝ) ≤ e.slo := by have := (Rat.cast_le (K := ℝ)).2 a1; push_cast at this; linarith
  have b2 : (e.slo : ℝ) ^ 2 ≤ e.v := by exact_mod_cast a2
  have b3 : (e.v : ℝ) < 1 := by exact_mod_cast a3
  have v0 : (0.19 : ℝ) ≤ e.v := by nlinarith
  set s := √(e.v : ℝ)
  have s2 : s ^ 2 = e.v := Real.sq_sqrt (by linarith)
  have s1 : (e.slo : ℝ) ≤ s := Real.le_sqrt_of_sq_le b2
  have s0 : 0 < s := by linarith
  have b6 := (Rat.cast_le (K := ℝ)).2 a6
  have b7 := (Rat.cast_le (K := ℝ)).2 a7
  push_cast at b6 b7
  rw [B0_cast, B_eq] at b7
  refine (smooth_near_wide hp hf h1 h2 (by linarith) x).trans ?_
  rw [show stock3of5.B ^ 2 * (1 - s ^ 2) / 2 = ((B0 ^ 2 * (1 - e.v) / 2 : ℚ) : ℝ) by push_cast; rw [B0_cast, s2]]
  have v1 : (19 / 100 : ℚ) ≤ e.v := by nlinarith
  refine env_of_grid_wide hp a8 s0 (by push_cast; rw [B0_cast, B_eq]; nlinarith) (by rw [B_eq, s2]; nlinarith) (by rw [B_eq, s2]; nlinarith) ?_
    (fun n hn => grid_bound s0 (by rw [div_pow, mul_pow, s2]; push_cast; field_simp; norm_num) a4 a5
      (norm_le s0 a5 (by rw [s2]; linarith)) hp (by rw [abs_le]; unfold B0; constructor <;> nlinarith) hn) a9 c
  have : 0.4 / s ≤ 4 / 10 / (e.slo : ℝ) := div_le_div₀ (by norm_num) (by norm_num) (by linarith) s1
  rw [s2]; linarith
end AllLive.Witness
