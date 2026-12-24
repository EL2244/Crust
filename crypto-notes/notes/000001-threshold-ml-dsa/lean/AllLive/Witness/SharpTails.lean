import AllLive.Witness.SharpTailsRaw
/-! # The step functions bound the smoothed deviations -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open MomentMatching.Proof (asm_Rf_mono asm_Rf_nonneg asm_Rf_meas)

theorem variation_le : variation stock3of5 ≤ 1.34 := by
  have e (j : ℕ) (hj : j ≤ 401) : entry stock3of5 j = entZ (j : ℕ) := by
    rw [← ext_eq, ext, Int.toNat_natCast]; exact congrArg _ (min_eq_left hj).symm
  have := (Rat.cast_le (K := ℝ)).2 variation_ok
  rw [Rat.cast_sum] at this
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (this.trans_eq (by push_cast; norm_num))
  have : j < 401 := mem_range.1 hj
  rw [jump, e j (by omega), e (j + 1) (by omega), Rat.cast_abs, Rat.cast_sub]
theorem integrable_bdd {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (h : ∀ u, |f u| ≤ c) (x s : ℝ) :
    Integrable (fun ξ => f (x + s * ξ)) γ1 :=
  (integrable_const c).mono' (hf.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ => h _)
/-- The mean of the gap between the ratios is small after smoothing. -/
theorem gap_smooth {s : ℝ} (hs : 0.57 ≤ s) (x : ℝ) : ∫ ξ, gap stock3of5 plain0.window (x + s * ξ) ∂γ1 ≤ 3 / 10 ^ 10 := by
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
  have m : γ1 T ≤ .ofReal (3 / 10 ^ 10 / 8) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ (.ofReal (1.5 * εθ)) fun j _ =>
      (γ1_Ico_le le_rfl fun _ _ => abs_nonneg _).trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_)
    · rw [← sub_div, show edge stock3of5 j + εθ + stock3of5.B - x - (edge stock3of5 j - εθ + stock3of5.B - x) = 2 * εθ by ring]
      have : 2 * εθ / s ≤ 3.6 * εθ := (div_le_iff₀ s0).2 (by nlinarith [εθ_pos])
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith [εθ_pos]
    · rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => gap_nonneg p _) ((integrable_const 8).indicator mT) (ae_of_all _ le)).trans ?_
  rw [integral_indicator_const _ mT, smul_eq_mul]
  have := ENNReal.toReal_le_of_le_ofReal (by norm_num) m
  rw [Measure.real]; linarith
/-- A rule between the envelopes, smoothed, lies near the closed form. -/
theorem smooth_near (hp : RateNear) {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ θ, env0.ψm θ ≤ f θ) (h2 : ∀ θ, f θ ≤ env0.ψp θ)
    {s : ℝ} (hs : 0.57 ≤ s) (x : ℝ) : |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + s * ξ) - 1) ∂γ1| ≤
      |smoothF stock3of5 s (stock3of5.B ^ 2 * (1 - s ^ 2) / 2) (x - stock3of5.B * (1 - s ^ 2))| + 3 / 10 ^ 10 := by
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
  have d : |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + s * ξ) - Rf stock3of5.B stock3of5.p stock3of5.W (x + s * ξ)) ∂γ1| ≤ 3 / 10 ^ 10 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (i1.sub i2).abs ig fun ξ => ?_).trans (gap_smooth hs x))
    have a1 := asm_Rf_mono (B := stock3of5.B) p h1 (x + s * ξ); have a2 := asm_Rf_mono (B := stock3of5.B) p h2 (x + s * ξ)
    have a3 := asm_Rf_mono (B := stock3of5.B) p w1 (x + s * ξ); have a4 := asm_Rf_mono (B := stock3of5.B) p w2 (x + s * ξ)
    simp only [gap, Pi.sub_apply]; rw [abs_le]; constructor <;> linarith
  rw [integral_sub i1 i2, smooth_closed] at d
  rw [integral_sub i1 (integrable_const 1), integral_const, probReal_univ, one_smul]
  obtain ⟨d1, d2⟩ := abs_le.1 d
  generalize smoothF _ _ _ _ = F at *
  rw [abs_le]; constructor <;> linarith [le_abs_self F, neg_abs_le F]
/-- From the grid to each point. -/
theorem env_of_grid (hp : RateNear) {s c sh : ℝ} {M : ℚ} {a : List ℚ} {D : List ℕ} (hD : D ∈ [env1, env2, env3]) (hs : 0 < s)
    (c1 : c ≤ 0.005) (sh0 : 0 < sh) (sh1 : sh < 0.05)
    (hM : 3.4 * (0.0715 ^ 2 + 2 * 0.0715 * (1.34 * (0.4 / s)) + 1.34 * (0.243 / s ^ 2)) ≤ M)
    (ha : ∀ n : ℕ, n < 401 → |smoothF stock3of5 s c (n / 20 - 10)| ≤ a.getD n 0) (ok : envOk a D M) {x : ℝ} (hx : ⌈20 * |x|⌉₊ < 198) :
    |smoothF stock3of5 s c (x - sh)| + 3 / 10 ^ 10 ≤ stepEnv D |x| := by
  have k := Nat.le_ceil (20 * |x|)
  have k' : (⌈20 * |x|⌉₊ : ℝ) ≤ 197 := by exact_mod_cast Nat.lt_succ_iff.1 hx
  have x1 := le_abs_self x; have x2 := neg_abs_le x
  obtain ⟨i, i1, i2⟩ : ∃ i : ℕ, (i : ℝ) ≤ 20 * (x - sh + 10) ∧ 20 * (x - sh + 10) < i + 1 :=
    ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have u : i < 200 + ⌈20 * |x|⌉₊ := by
    have : (i : ℝ) < 200 + ⌈20 * |x|⌉₊ := by linarith
    exact_mod_cast this
  have l : 198 < i + ⌈20 * |x|⌉₊ := by
    have : (198 : ℝ) < i + ⌈20 * |x|⌉₊ := by linarith
    exact_mod_cast this
  have t := List.all_eq_true.1 ok (i - 2) (List.mem_range.2 (by omega))
  simp only [show i - 2 + 2 = i by omega, decide_eq_true_eq] at t
  have t' := (Rat.cast_le (K := ℝ)).2 t
  push_cast at t'
  refine le_trans (le_trans ?_ t') (le_stepEnv hD (by unfold need; omega))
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
theorem norm_le {s : ℝ} {t : ℚ} (hs : 0 < s) (t0 : 0 ≤ t) (h : (t : ℝ) ^ 2 * (400 * s ^ 2 * 6.28318531) ≤ 1) :
    (t : ℝ) ≤ 1 / (20 * s) / √(2 * Real.pi) := by
  have t0' : (0 : ℝ) ≤ t := by exact_mod_cast t0
  rw [div_div, le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq₀' (le_trans ?_ (h.trans_eq (one_pow 2).symm))
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  gcongr
  · norm_num
  · linarith [Real.pi_lt_d20]
where le_of_sq_le_sq₀' {x : ℝ} (h : x ^ 2 ≤ 1 ^ 2) : x ≤ 1 := abs_le_of_sq_le_sq' h zero_le_one |>.2
theorem grid1 (hp : RateNear) {s : ℝ} (s0 : 0 < s) (s2 : s ^ 2 = 2 / 3) (n : ℕ) (hn : n < 401) :
    |smoothF stock3of5 s ((B0 ^ 2 / 6 : ℚ) : ℝ) (n / 20 - 10)| ≤ a1.getD n 0 := by
  unfold a1 m1 gs1
  exact grid_bound (lam := 3 / 1600) (K := 120) (clo := c1) s0 (by rw [div_pow, mul_pow, s2]; norm_num) (by norm_num) (by norm_num [c1])
    (norm_le s0 (by norm_num [c1]) (by rw [s2]; norm_num [c1])) hp (by norm_num [B0, abs_le]) hn
theorem grid2 (hp : RateNear) {s : ℝ} (s0 : 0 < s) (s2 : s ^ 2 = 1 / 3) (n : ℕ) (hn : n < 401) :
    |smoothF stock3of5 s ((B0 ^ 2 / 3 : ℚ) : ℝ) (n / 20 - 10)| ≤ a2.getD n 0 := by
  unfold a2 m2 gs2
  exact grid_bound (lam := 3 / 800) (K := 80) (clo := c2) s0 (by rw [div_pow, mul_pow, s2]; norm_num) (by norm_num) (by norm_num [c2])
    (norm_le s0 (by norm_num [c2]) (by rw [s2]; norm_num [c2])) hp (by norm_num [B0, abs_le]) hn
/-- The smoothed deviation of a rule between the envelopes, when `k` of three summands carry it. -/
theorem smooth_env (hp : RateNear) {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ θ, env0.ψm θ ≤ f θ) (h2 : ∀ θ, f θ ≤ env0.ψp θ)
    {k : ℕ} (hk : k ∈ Icc 1 3) (x : ℝ) :
    |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + √(1 - (k : ℝ) / (3 : ℕ)) * ξ) - 1) ∂γ1| ≤ stepEnv (envOf k) |x| := by
  have p : 0 < stock3of5.p := by linarith [hp.1]
  have mem : envOf k ∈ [env1, env2, env3] := by unfold envOf; split_ifs <;> simp
  rcases le_or_gt 198 ⌈20 * |x|⌉₊ with c | c
  · rw [stepEnv_top mem c]; exact abs_integral_le fun ξ => dev_le_one hp (asm_Rf_mono p h1 _) (asm_Rf_mono p h2 _)
  obtain ⟨k1, k3⟩ := mem_Icc.1 hk
  interval_cases k
  · set s := √(1 - ((1 : ℕ) : ℝ) / (3 : ℕ))
    have s2 : s ^ 2 = 2 / 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have s1 : 0.816 ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    have s0 : 0 < s := by linarith
    refine (smooth_near hp hf h1 h2 (by linarith) x).trans ?_
    rw [show stock3of5.B ^ 2 * (1 - s ^ 2) / 2 = ((B0 ^ 2 / 6 : ℚ) : ℝ) by push_cast; rw [B0_cast, s2]; ring]
    refine env_of_grid (D := env1) hp (by simp) s0 (by norm_num [B0]) (by rw [B_eq, s2]; norm_num) (by rw [B_eq, s2]; norm_num) ?_
      (grid1 hp s0 s2) env1_ok c
    have : 0.4 / s ≤ 0.4 / 0.816 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s1
    rw [s2]; push_cast; linarith
  · set s := √(1 - ((2 : ℕ) : ℝ) / (3 : ℕ))
    have s2 : s ^ 2 = 1 / 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have s1 : 0.577 ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    have s0 : 0 < s := by linarith
    refine (smooth_near hp hf h1 h2 (by linarith) x).trans ?_
    rw [show stock3of5.B ^ 2 * (1 - s ^ 2) / 2 = ((B0 ^ 2 / 3 : ℚ) : ℝ) by push_cast; rw [B0_cast, s2]; ring]
    refine env_of_grid (D := env2) hp (by simp) s0 (by norm_num [B0]) (by rw [B_eq, s2]; norm_num) (by rw [B_eq, s2]; norm_num) ?_
      (grid2 hp s0 s2) env2_ok c
    have : 0.4 / s ≤ 0.4 / 0.577 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s1
    rw [s2]; push_cast; linarith
  · rw [show √(1 - ((3 : ℕ) : ℝ) / (3 : ℕ)) = 0 by norm_num]
    simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]
    exact raw_env hp (asm_Rf_mono p h1 _) (asm_Rf_mono p h2 _)
theorem cut_lt (i : ℕ) : cut i < cut (i + 1) := by unfold cut; split_ifs <;> omega
theorem tailsOk : TailsOk := by
  intro hp
  have r3 : (0 : ℝ) < √3 := by positivity
  have mono : StrictMono cut := strictMono_nat_of_lt_succ cut_lt
  refine ⟨fun k a _ b _ h => ENNReal.ofReal_le_ofReal (le_stepEnv ?_ (Nat.ceil_mono (by linarith))), monotoneOn_const,
    fun k hk x => ⟨ENNReal.ofReal_le_ofReal (smooth_env hp env0.mp env_m_le_p (fun _ => le_rfl) hk x),
      ENNReal.ofReal_le_ofReal (smooth_env hp env0.mm (fun _ => le_rfl) env_m_le_p hk x)⟩,
    fun x => ENNReal.ofReal_le_ofReal (Rp_top hp x), ?_, fun i j l => ?_, ?_⟩
  · unfold envOf; split_ifs <;> simp
  · show 0 < √3 * ((cut 0 : ℝ) / 20)
    have : cut 0 = 111 := rfl
    rw [this]; positivity
  · have : (cut i : ℝ) < cut j := by exact_mod_cast mono l
    show √3 * ((cut i : ℝ) / 20) < √3 * ((cut j : ℝ) / 20)
    gcongr
  · exact ((tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop).atTop_div_const (by norm_num)).const_mul_atTop r3
end AllLive.Witness
