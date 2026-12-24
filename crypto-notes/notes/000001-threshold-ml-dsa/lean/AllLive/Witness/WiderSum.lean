import AllLive.Witness.SharpMain
import AllLive.Witness.SharpSum
import AllLive.Witness.WiderEnv
/-! # The cost of a release for more honest parties, from checked data -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open MomentMatching.Proof (asm_Rf_mono)
open scoped ENNReal
variable {g k : ℕ} {l : List Smooth}

/-- The choices: the step functions, a constant bound on the ratio, and cuts from `k` on in steps of `√g / 20`. -/
def wideX (g : ℕ) (l : List Smooth) (k : ℕ) : XiData :=
  ⟨fun r x => .ofReal (stepEnv (stepsOf l r) x), fun _ => .ofReal 1.027, fun i => √g * ((k + i : ℕ) / 20)⟩
/-- The list holds a checked envelope for each number of summands below `g`. -/
def Fits (g : ℕ) (l : List Smooth) : Prop := l.length + 1 = g ∧ ∀ i (h : i < l.length), l[i].Ok ∧ l[i].v = 1 - (i + 1) / g
theorem Fits.rising (h : Fits g l) (r : ℕ) : Rising (stepsOf l r) := by
  unfold stepsOf
  rcases lt_or_ge (r - 1) l.length with c | c
  · rw [List.getElem?_eq_getElem c]; exact (h.2 _ c).1.1.2.2.2.2.2.2.2
  · rw [List.getElem?_eq_none c]; exact Witness.rising.2.2
theorem Fits.bounds (h : Fits g l) {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ θ, env0.ψm θ ≤ f θ) (h2 : ∀ θ, f θ ≤ env0.ψp θ)
    {r : ℕ} (hr : r ∈ Icc 1 g) (x : ℝ) :
    |∫ ξ, (Rf stock3of5.B stock3of5.p f (x + √(1 - (r : ℝ) / g) * ξ) - 1) ∂γ1| ≤ stepEnv (stepsOf l r) |x| := by
  have p : 0 < stock3of5.p := by linarith [rateNear.1]
  obtain ⟨r1, rg⟩ := mem_Icc.1 hr
  unfold stepsOf
  rcases lt_or_ge (r - 1) l.length with c | c
  · have e : (1 - (r : ℝ) / g) = l[r - 1].v := by rw [(h.2 _ c).2]; push_cast [Nat.cast_sub r1]; ring
    rw [List.getElem?_eq_getElem c, e]; exact Smooth.bounds (h.2 _ c).1 rateNear hf h1 h2 x
  · obtain rfl : r = g := by have := h.1; omega
    have : (r : ℝ) ≠ 0 := by positivity
    rw [List.getElem?_eq_none c, div_self this, sub_self, Real.sqrt_zero]
    simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]
    exact raw_env rateNear (asm_Rf_mono p h1 _) (asm_Rf_mono p h2 _)
theorem Fits.ok (h : Fits g l) (k0 : 0 < k) : XiOK g stock3of5.B rule0 env0 (wideX g l k) := by
  have g0 : (0 : ℝ) < √g := Real.sqrt_pos.2 (by have := h.1; exact_mod_cast (by omega : 0 < g))
  refine ⟨fun r a _ b _ c => ENNReal.ofReal_le_ofReal ((h.rising r).le_step (Nat.ceil_mono (by linarith))), monotoneOn_const,
    fun r hr x => ⟨ENNReal.ofReal_le_ofReal (h.bounds env0.mp env_m_le_p (fun _ => le_rfl) hr x),
      ENNReal.ofReal_le_ofReal (h.bounds env0.mm (fun _ => le_rfl) env_m_le_p hr x)⟩,
    fun x => ENNReal.ofReal_le_ofReal (Rp_top rateNear x), ?_, fun i j c => ?_, ?_⟩
  · show 0 < √g * (((k + 0 : ℕ) : ℝ) / 20); positivity
  · show √g * (((k + i : ℕ) : ℝ) / 20) < √g * (((k + j : ℕ) : ℝ) / 20); gcongr
  · exact ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun i => Nat.le_add_left i k)
      Filter.tendsto_id)).atTop_div_const (by norm_num)).const_mul_atTop g0
theorem Fits.level (h : Fits g l) {cn : List ℕ} {t : ℚ} (ok : LevelOk g l cn k t) (hk : k ≤ 198) :
    T1 g (wideX g l k) ((wideX g l k).y 0) ≤ .ofReal t := by
  have g0 : (0 : ℝ) < g := by have := h.1; exact_mod_cast (by omega : 0 < g)
  have y : (wideX g l k).y 0 / √g = k / 20 := mul_div_cancel_left₀ _ (Real.sqrt_pos.2 g0).ne'
  have s := (Rat.cast_le (K := ℝ)).2 ok.2
  unfold T1
  rw [y]
  refine (sum_le_sum fun r hr => mul_le_mul_right (abel_le (h.rising r) (ρ := √((r : ℝ) / g)) (tl := tailOf g cn r) ?_ ?_ r hk) _).trans ?_
  · have : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.1 hr).1
    positivity
  · have r0 : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.1 hr).1
    have r0' : (0 : ℚ) < r := by exact_mod_cast r0
    have g0' : (0 : ℚ) < g := by exact_mod_cast g0
    refine step_tail (by positivity) (by push_cast; field_simp) ?_ ?_
    · have : ((min (240 * r / g) 100 : ℕ) : ℚ) ≤ 240 * r / g :=
        (Nat.cast_le.2 (min_le_left ..)).trans (Nat.cast_div_le.trans_eq (by push_cast; rfl))
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
      field_simp; norm_num
    · have := (Rat.cast_le (K := ℝ)).2 (ok.1 r hr)
      push_cast at this ⊢
      exact le_trans (le_of_eq (by norm_num)) this
  · simp only [← ENNReal.ofReal_natCast]
    simp (disch := positivity) only [← ENNReal.ofReal_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) s)
    push_cast; rfl
/-- The normal tails at the cuts halve from one cut to the next. -/
theorem tails_wide (k0 : 0 < k) (hg : 400 ≤ g * k) {a w : ℝ} (a0 : 0 < a) (ha : a ^ 2 ≤ g) (hw : Real.exp (-(g * k ^ 2 / 800)) ≤ w) :
    ∑' i, γ1 (Set.Ioi ((wideX g l k).y i)) ≤ .ofReal (0.4 * w / (a * (k / 20)) * 2) := by
  have k' : (0 : ℝ) < k := by exact_mod_cast k0
  have hg' : (400 : ℝ) ≤ g * k := by exact_mod_cast hg
  have w0 := (Real.exp_pos _).le.trans hw
  have s : a ≤ √g := Real.le_sqrt_of_sq_le ha
  have half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  rw [← tsum_geometric_two, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left _)]
  refine ENNReal.tsum_le_tsum fun j => (mills (mul_pos (by linarith) (by positivity))).trans (ENNReal.ofReal_le_ofReal ?_)
  have j0 : (0 : ℝ) ≤ j := by positivity
  have g0 : (0 : ℝ) ≤ g := by positivity
  have e : Real.exp (-(√g * (((k + j : ℕ) : ℝ) / 20)) ^ 2 / 2) ≤ w * (1 / 2) ^ j := by
    calc _ ≤ Real.exp (-(g * k ^ 2 / 800)) * Real.exp (-1) ^ j := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, mul_pow, Real.sq_sqrt g0]; refine Real.exp_le_exp.2 ?_; push_cast
          nlinarith [mul_nonneg g0 (sq_nonneg (j : ℝ)), mul_le_mul_of_nonneg_right hg' j0]
      _ ≤ _ := mul_le_mul hw (pow_le_pow_left₀ (Real.exp_pos _).le half j) (by positivity) w0
  rw [div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) (mul_le_mul s (by push_cast; linarith) (by positivity) (by positivity))
/-- The bound from bounds on its parts. -/
theorem xi_le {X : XiData} {L D e t E G τ : ℝ} (L0 : 1e-13 ≤ L) (D0' : 0 ≤ D) (e0 : 0 ≤ e) (t0 : 0 ≤ t) (τ0 : 0 ≤ τ) (G0 : 0 ≤ G)
    (hL : sharpL stock3of5.γ g stock3of5.B rule0 ≤ .ofReal L) (hD : sharpLD stock3of5.γ g stock3of5.B rule0 env0 ≤ .ofReal D)
    (he : l1 g εs stock3of5.B rule0 env0 ≤ .ofReal (1 + e)) (ht : T1 g X (X.y 0) ≤ .ofReal t) (hE : Real.exp (128 * (e + t + e * t)) ≤ E)
    (hG : ∀ y, gg g εs 128 stock3of5.B rule0 env0 X y ≤ .ofReal G) (hτ : ∑' i, γ1 (Set.Ioi (X.y i)) ≤ .ofReal τ) :
    Xi stock3of5.γ g εs 128 stock3of5.B rule0 env0 X ≤
      .ofReal (128 ^ 2 / 2 * E * (1.0001 * L + 1.0001 * (D + 2 * e)) ^ 2 + 4 * g * (1 + 1e-30) * (τ * G)) := by
  have b := e1_bounds
  have E0 := (Real.exp_pos _).le.trans hE
  have s : √(e1r εs) ≤ 1.0001 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [b.2]⟩
  have a : (ENNReal.ofReal (e1r εs) * sharpL stock3of5.γ g stock3of5.B rule0 ^ 2 + ENNReal.ofReal (6.1 * εs)) ^ (1 / 2 : ℝ) ≤
      .ofReal (1.0001 * L) := by
    have : ENNReal.ofReal (e1r εs) * sharpL stock3of5.γ g stock3of5.B rule0 ^ 2 + ENNReal.ofReal (6.1 * εs) ≤ .ofReal ((1.0001 * L) ^ 2) := by
      refine (add_le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal b.2) (pow_le_pow_left' hL 2)) _).trans ?_
      rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by unfold εs; positivity)]
      have : εs ≤ 1e-33 := by unfold εs; norm_num
      exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_le_pow_left₀ (by norm_num) L0 2])
    refine (ENNReal.rpow_le_rpow this (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by linarith), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have c : l1 g εs stock3of5.B rule0 env0 - 1 ≤ .ofReal e := tsub_le_iff_left.2 (he.trans_eq (by
    rw [ENNReal.ofReal_add zero_le_one e0, ENNReal.ofReal_one]))
  have m : ENNReal.ofReal 128 * Dp g εs stock3of5.B rule0 env0 X (X.y 0) ≤ .ofReal (128 * (e + t + e * t)) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; exact mul_le_mul_right (Dp_le e0 t0 he ((min_le_left ..).trans ht)) _
  have x : expE (ENNReal.ofReal 128 * Dp g εs stock3of5.B rule0 env0 X (X.y 0)) ≤ .ofReal E := by
    rw [expE, if_neg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top m)]
    exact ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (ENNReal.toReal_le_of_le_ofReal (by positivity) m)).trans hE)
  have z : ∑' i, γ1 (Set.Ioi (X.y i)) * gg g εs 128 stock3of5.B rule0 env0 X (X.y (i + 1)) ≤ .ofReal τ * .ofReal G :=
    (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (hG _) _).trans (by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left hτ _)
  have L1 : 0 ≤ L := by linarith
  unfold Xi
  calc _ ≤ ENNReal.ofReal (128 ^ 2 / 2) * .ofReal E * (.ofReal (1.0001 * L) + .ofReal 1.0001 * (.ofReal D + .ofReal 2 * .ofReal e)) ^ 2 +
        .ofReal 4 * .ofReal g * .ofReal (1 + 1e-30) * (.ofReal τ * .ofReal G) := by
        rw [ENNReal.ofReal_ofNat 2, ENNReal.ofReal_ofNat 4, ENNReal.ofReal_natCast]
        exact add_le_add (mul_le_mul' (mul_le_mul_right x _) (pow_le_pow_left' (add_le_add a (mul_le_mul'
          (ENNReal.ofReal_le_ofReal s) (add_le_add hD (mul_le_mul_right c _)))) 2))
          (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal b.2)) z)
    _ = _ := by simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_pow]
theorem gg_wide {e T d : ℝ} (e0 : 0 ≤ e) (T0 : 0 ≤ T) (he : l1 g εs stock3of5.B rule0 env0 ≤ .ofReal (1 + e)) (hT : 1.027 ^ g ≤ T + 1)
    (hd : e + T + e * T ≤ d) (big : 128 ≤ (1 + d) ^ 128) (y : ℝ) :
    gg g εs 128 stock3of5.B rule0 env0 (wideX g l k) y ≤ .ofReal ((1 + d) ^ 128) := by
  have t : T2 g (wideX g l k) y ≤ .ofReal T := by
    refine tsub_le_iff_right.2 ?_
    simp only [wideX, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add T0 zero_le_one]
    exact ENNReal.ofReal_le_ofReal hT
  exact gg_le (e := 1) (le_trans (by positivity) hd) zero_le_one ((Dp_le e0 T0 he ((min_le_right ..).trans t)).trans
    (ENNReal.ofReal_le_ofReal hd)) ((min_le_left ..).trans_eq ENNReal.ofReal_one.symm) (by linarith)
theorem l1_wide {e : ℝ} (h : (1 + 1e-30 : ℝ) ^ g ≤ (1 + e) * (1 - 1.4e-14) ^ g) (e0 : 0 ≤ e) :
    l1 g εs stock3of5.B rule0 env0 ≤ .ofReal (1 + e) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have b := e1_bounds
  have a : (1 - 1.4e-14 : ℝ) ^ g ≤ (1 - D0 stock3of5.B rule0 env0) ^ g := pow_le_pow_left₀ (by norm_num) (by linarith [D0_sharp.2]) g
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) a)]
  exact (pow_le_pow_left₀ (by linarith) b.2 g).trans (h.trans (mul_le_mul_of_nonneg_left a (by linarith)))
end AllLive.Witness
