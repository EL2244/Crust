import RoomLocal.Tables.Proof.Basics
/-! # The envelopes of a table for scores known within `2⁻⁵⁷`, and the terms that read their gap -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open ProbabilityTheory
open MomentMatching.Proof (asm_Rf_mono asm_Rf_nonneg asm_Rf_meas)
open AllLive.Witness (W_idx W_mem measurable_W idx_mono idx_window idx_le le_iff_lt_idx entry_mem pdf0 pdf_le γ1_Ico_le smooth_closed
  n2_Tr_le_weight measurable_δf)
variable {b : Base} {R : ℕ}

theorem Shape.m_mem (h : Shape b) : (10 : ℝ) ≤ b.row.m ∧ (b.row.m : ℝ) ≤ 20 := by
  show (10 : ℝ) ≤ b.m ∧ (b.m : ℝ) ≤ 20
  rcases h.m with e | e <;> rw [e] <;> norm_num
theorem Shape.idx_near (h : Shape b) (x : ℝ) : idx b.row (x + 1 / 2 ^ 57) ≤ idx b.row (x - 1 / 2 ^ 57) + 1 := by
  refine idx_window ?_
  obtain ⟨m1, m2⟩ := h.m_mem
  rw [lt_div_iff₀ (by linarith)]; nlinarith
/-- The larger and the smaller of the values at the two ends of the window. -/
def env (h : Shape b) : Env (rule b.row).ψ (1 / 2 ^ 57) where
  ψp x := max (b.row.W (x - 1 / 2 ^ 57)) (b.row.W (x + 1 / 2 ^ 57))
  ψm x := min (b.row.W (x - 1 / 2 ^ 57)) (b.row.W (x + 1 / 2 ^ 57))
  mp := (measurable_W.comp (by fun_prop)).max (measurable_W.comp (by fun_prop))
  mm := (measurable_W.comp (by fun_prop)).min (measurable_W.comp (by fun_prop))
  le x y hxy := by
    obtain ⟨h1, h2⟩ := abs_le.1 hxy
    have a : idx b.row (x - 1 / 2 ^ 57) ≤ idx b.row y := idx_mono (by linarith)
    have c : idx b.row y ≤ idx b.row (x + 1 / 2 ^ 57) := idx_mono (by linarith)
    have d := h.idx_near x
    show min _ _ ≤ b.row.W y ∧ b.row.W y ≤ max _ _
    simp only [W_idx]
    rcases (by omega : idx b.row y = idx b.row (x - 1 / 2 ^ 57) ∨ idx b.row y = idx b.row (x + 1 / 2 ^ 57)) with e | e <;> rw [e]
    exacts [⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩]
  bd x := ⟨le_min (W_mem _).1 (W_mem _).1, max_le (W_mem _).2 (W_mem _).2⟩
theorem env_m_le_p (h : Shape b) (x : ℝ) : (env h).ψm x ≤ (env h).ψp x := min_le_max
theorem env_m_nonneg (h : Shape b) (x : ℝ) : 0 ≤ (env h).ψm x := ((env h).bd x).1
theorem env_W (h : Shape b) (θ : ℝ) : (env h).ψm θ ≤ b.row.W θ ∧ b.row.W θ ≤ (env h).ψp θ := (env h).le θ θ (by simp)
/-- Each envelope takes a value of the rule inside the window. -/
theorem env_at (h : Shape b) (x : ℝ) : (∃ θ, |θ - x| ≤ 1 / 2 ^ 57 ∧ (env h).ψp x = b.row.W θ) ∧ ∃ θ, |θ - x| ≤ 1 / 2 ^ 57 ∧ (env h).ψm x = b.row.W θ := by
  have a : |x - 1 / 2 ^ 57 - x| ≤ 1 / 2 ^ 57 := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
  have c : |x + 1 / 2 ^ 57 - x| ≤ 1 / 2 ^ 57 := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  constructor
  · rcases max_choice (b.row.W (x - 1 / 2 ^ 57)) (b.row.W (x + 1 / 2 ^ 57)) with e | e
    exacts [⟨_, a, e⟩, ⟨_, c, e⟩]
  · rcases min_choice (b.row.W (x - 1 / 2 ^ 57)) (b.row.W (x + 1 / 2 ^ 57)) with e | e
    exacts [⟨_, a, e⟩, ⟨_, c, e⟩]
/-- The window around edge `j`. -/
def window (b : Base) (j : ℕ) : Set ℝ := Set.Ico (edge b.row j - 1 / 2 ^ 57) (edge b.row j + 1 / 2 ^ 57)
theorem env_gap (h : Shape b) (x : ℝ) : (env h).ψp x - (env h).ψm x ≤
    ∑ j ∈ range (20 * b.row.m + 1), (window b j).indicator (fun _ => |jump b.row j|) x := by
  have nn : ∀ j ∈ range (20 * b.row.m + 1), 0 ≤ (window b j).indicator (fun _ => |jump b.row j|) x :=
    fun _ _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  show max _ _ - min _ _ ≤ _
  rw [max_sub_min_eq_abs', W_idx, W_idx]
  have a : idx b.row (x - 1 / 2 ^ 57) ≤ idx b.row (x + 1 / 2 ^ 57) := idx_mono (by linarith [show (0 : ℝ) < 1 / 2 ^ 57 by positivity])
  have c := h.idx_near x
  have l := idx_le b.row (x + 1 / 2 ^ 57)
  rcases (by omega : idx b.row (x + 1 / 2 ^ 57) = idx b.row (x - 1 / 2 ^ 57) ∨
    idx b.row (x + 1 / 2 ^ 57) = idx b.row (x - 1 / 2 ^ 57) + 1) with e | e
  · rw [e, sub_self, abs_zero]; exact sum_nonneg nn
  · refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_range.2 (show idx b.row (x - 1 / 2 ^ 57) < _ by omega)))
    have h1 : edge b.row (idx b.row (x - 1 / 2 ^ 57)) ≤ x + 1 / 2 ^ 57 := (le_iff_lt_idx (by omega)).2 (by omega)
    have h2 : ¬ edge b.row (idx b.row (x - 1 / 2 ^ 57)) ≤ x - 1 / 2 ^ 57 := fun c => lt_irrefl _ ((le_iff_lt_idx (by omega)).1 c)
    rw [Set.indicator_of_mem (show x ∈ window b _ from ⟨by linarith, by linarith [not_le.1 h2]⟩), e, jump, abs_sub_comm]
theorem topL_le (dhi : ℕ) (l hs : List ℕ) (s : ℕ) : s ≤ topL dhi l hs s ∧
    ∀ i < l.length, i < hs.length → l.getD i 0 * hs.getD i 0 * S1 / dhi + 1 ≤ topL dhi l hs s := by
  induction l generalizing hs s with
  | nil => exact ⟨le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons a l ih =>
    cases hs with
    | nil => exact ⟨le_rfl, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons c hs =>
      have e : topL dhi (a :: l) (c :: hs) s = topL dhi l hs (max s (a * c * S1 / dhi + 1)) := by
        show force (maxN s (a * c * S1 / dhi + 1)) (topL dhi l hs) = _
        rw [force_eq, maxN_eq]
      rw [e]
      obtain ⟨h1, h2⟩ := ih hs (max s (a * c * S1 / dhi + 1))
      refine ⟨(le_max_left ..).trans h1, fun i hi hi' => ?_⟩
      cases i with
      | zero => exact (le_max_right ..).trans h1
      | succ i => exact h2 i (by simpa using hi) (by simpa using hi')
/-- The ratio of the rule at the score `θ`. -/
def ratioAt (b : Base) (θ : ℝ) : ℝ := b.row.W θ * exp (b.row.B * θ + b.row.B ^ 2 / 2) / b.row.p
/-- The gap between the two ratios. -/
def gap (h : Shape b) (u : ℝ) : ℝ := Rf b.row.B b.row.p (env h).ψp u - Rf b.row.B b.row.p (env h).ψm u
theorem measurable_gap (h : Shape b) : Measurable (gap h) := (asm_Rf_meas (env h).mp).sub (asm_Rf_meas (env h).mm)
variable (h : Fit b R)
include h
theorem Fit.p_pos : 0 < b.row.p := by linarith [h.p_mem.1]
theorem Fit.plo_pos : (0 : ℝ) < b.plo := by
  have := (Nat.cast_le (α := ℝ)).2 h.lo
  push_cast at this; rw [S1_cast] at this; linarith [show (0 : ℝ) < 2 ^ 96 by positivity]
theorem Fit.variation_le : variation b.row ≤ 2.5 := by
  have := (Nat.cast_le (α := ℝ)).2 h.var'
  push_cast at this; linarith [h.var]
theorem Fit.R_mem : (1 : ℝ) ≤ R / S ∧ (R : ℝ) / S ≤ 2 := by
  have a := (Nat.cast_le (α := ℝ)).2 h.top.2.1
  have c := (Nat.cast_le (α := ℝ)).2 h.top.2.2
  have s : (0 : ℝ) < S := by rw [S_cast]; positivity
  push_cast at c
  exact ⟨(le_div_iff₀ s).2 (by linarith), (div_le_iff₀ s).2 c⟩
theorem ratioAt_mem (θ : ℝ) : 0 ≤ ratioAt b θ ∧ ratioAt b θ + 1 / 2 ^ 40 ≤ R / S := by
  have p := h.p_pos
  have pl := h.plo_pos
  have s : (0 : ℝ) < S := by rw [S_cast]; positivity
  refine ⟨div_nonneg (mul_nonneg (W_mem _).1 (exp_pos _).le) p.le, ?_⟩
  have l : idx b.row θ ≤ 20 * b.m + 1 := idx_le b.row θ
  have m0 : 0 < b.m := by rcases h.m with e | e <;> omega
  rw [ratioAt, W_idx, h.toShape.entry_eq]
  set n := idx b.row θ
  rcases (by omega : n = 20 * b.m + 1 ∨ n ≤ 20 * b.m) with e | e
  · rw [e, h.last]; have := h.R_mem.1; norm_num; linarith [show (1 : ℝ) / 1099511627776 ≤ 1 by norm_num]
  have lt : θ < edge b.row n := lt_of_not_ge fun c => lt_irrefl _ ((le_iff_lt_idx (r := b.row) e).1 c)
  have g := (grow_mem (b := b) (g := 1) (r := 1) h.bnd.2 le_rfl one_pos m0 e).2
  have t := (topL_le (2 ^ 63 * b.plo) b.tab (growHi b 1 1 b.m) 0).2 n (by rw [h.len]; omega) (by rw [(grow_length b 1 1 b.m).2]; omega)
  have t' : topL (2 ^ 63 * b.plo) b.tab (growHi b 1 1 b.m) 0 + 2 ^ 24 ≤ R := by
    have := h.top.1; rwa [top, force_eq] at this
  generalize (growHi b 1 1 b.m).getD n 0 = c at g t
  generalize b.tab.getD n 0 = a at t
  have d0 : 0 < 2 ^ 63 * b.plo := Nat.mul_pos (by positivity) (by exact_mod_cast pl)
  have u := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_div_mul_add (a := a * c * S1) d0)
  have v := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add_right t _).trans t')
  generalize a * c * S1 / (2 ^ 63 * b.plo) = k at u v
  push_cast at u v g
  have x : exp (b.row.B * θ + b.row.B ^ 2 / 2) ≤ c / S := by
    rw [le_div_iff₀' s]
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) s.le) g
    have := mul_le_mul_of_nonneg_left lt.le h.B_mem.1.le
    have e : edge b.row n = n / b.m - 10 := rfl
    rw [e] at this; linarith
  have y : (a : ℝ) / 2 ^ 63 * exp (b.row.B * θ + b.row.B ^ 2 / 2) / b.row.p ≤ (k + 1) / S := by
    calc _ ≤ (a : ℝ) / 2 ^ 63 * (c / S) / (b.plo / S1) := by
          gcongr
          · rw [S1_cast]; positivity
          · rw [div_le_iff₀' (by rw [S1_cast]; positivity)]; exact h.plo
      _ = a * c * S1 / (2 ^ 63 * b.plo) / S := by rw [S1_cast]; field_simp
      _ ≤ _ := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; nlinarith
  refine (add_le_add_left y _).trans ?_
  rw [S_cast, div_add' _ _ _ (by positivity)]
  gcongr; linarith
/-- Moving the score inside the window moves the ratio very little. -/
theorem ratio_near {x θ : ℝ} (hθ : |θ - (x - b.row.B)| ≤ 1 / 2 ^ 57) :
    |b.row.W θ * exp (b.row.B * x - b.row.B ^ 2 / 2) / b.row.p - ratioAt b θ| ≤ 1 / 2 ^ 40 := by
  obtain ⟨B0, B1⟩ := h.B_mem
  obtain ⟨r0, r1⟩ := ratioAt_mem h θ
  have r2 := h.R_mem.2
  have t : |b.row.B * (x - b.row.B - θ)| ≤ 1 / 2 ^ 57 := by
    rw [abs_mul, abs_of_pos B0, abs_sub_comm]; nlinarith [abs_nonneg (θ - (x - b.row.B))]
  have e : b.row.W θ * exp (b.row.B * x - b.row.B ^ 2 / 2) / b.row.p - ratioAt b θ =
      ratioAt b θ * (exp (b.row.B * (x - b.row.B - θ)) - 1) := by
    rw [ratioAt, show b.row.B * x - b.row.B ^ 2 / 2 = b.row.B * θ + b.row.B ^ 2 / 2 + b.row.B * (x - b.row.B - θ) by ring, exp_add]; ring
  have a := abs_exp_sub_one_le (t.trans (by norm_num))
  rw [e, abs_mul, abs_of_nonneg r0]
  nlinarith [abs_nonneg (exp (b.row.B * (x - b.row.B - θ)) - 1)]
theorem ratio_le (x : ℝ) : Rf b.row.B b.row.p (env h.toShape).ψp x ≤ R / S := by
  obtain ⟨θ, a, e⟩ := (env_at h.toShape (x - b.row.B)).1
  rw [Rf, e]; linarith [(abs_le.1 (ratio_near h a)).2, (ratioAt_mem h θ).2]
theorem gap_nonneg (u : ℝ) : 0 ≤ gap h.toShape u := sub_nonneg.2 (asm_Rf_mono h.p_pos (env_m_le_p _) u)
theorem gap_le_two (u : ℝ) : gap h.toShape u ≤ 2 := by
  have := asm_Rf_nonneg (B := b.row.B) h.p_pos (env_m_nonneg h.toShape) u
  rw [gap]; linarith [ratio_le h u, h.R_mem.2]
theorem gap_weighted : Integrable (fun u => gap h.toShape u * exp (u ^ 2 / 4)) γ1 ∧ ∫ u, gap h.toShape u * exp (u ^ 2 / 4) ∂γ1 ≤ 1.74e-17 := by
  have p := h.p_mem.1
  have p0 := h.p_pos
  obtain ⟨B0, B1⟩ := h.B_mem
  set c : ℕ → ℝ := fun j => 0.50065 * |jump b.row j|
  set I : ℕ → Set ℝ := fun j => Set.Ico (edge b.row j - 1 / 2 ^ 57 + b.row.B) (edge b.row j + 1 / 2 ^ 57 + b.row.B)
  have pt (u : ℝ) : pdf0 u • (gap h.toShape u * exp (u ^ 2 / 4)) ≤ ∑ j ∈ range (20 * b.row.m + 1), (I j).indicator (fun _ => c j) u := by
    have g : gap h.toShape u = ((env h.toShape).ψp (u - b.row.B) - (env h.toShape).ψm (u - b.row.B)) *
        (exp (b.row.B * u - b.row.B ^ 2 / 2) / b.row.p) := by simp only [gap, Rf]; ring
    have w : pdf0 u * (exp (b.row.B * u - b.row.B ^ 2 / 2) / b.row.p * exp (u ^ 2 / 4)) ≤ 0.50065 := by
      have e : exp (-u ^ 2 / 2) * (exp (b.row.B * u - b.row.B ^ 2 / 2) * exp (u ^ 2 / 4)) ≤ 1.0013 := by
        rw [← exp_add, ← exp_add]
        refine (exp_le_exp.2 (show _ ≤ (0.00125 : ℝ) by nlinarith [sq_nonneg (u - 2 * b.row.B)])).trans ?_
        have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.00125) (by norm_num [abs_of_pos]))).2
        norm_num at this ⊢; linarith
      calc _ ≤ 0.4 * exp (-u ^ 2 / 2) * (exp (b.row.B * u - b.row.B ^ 2 / 2) / 0.8 * exp (u ^ 2 / 4)) := by
            gcongr; exact pdf_le u
        _ = 0.5 * (exp (-u ^ 2 / 2) * (exp (b.row.B * u - b.row.B ^ 2 / 2) * exp (u ^ 2 / 4))) := by ring
        _ ≤ _ := by linarith
    rw [smul_eq_mul, g, mul_assoc, mul_left_comm]
    refine (mul_le_mul (env_gap _ _) w (by have := gaussianPDFReal_nonneg 0 1 u; positivity)
      (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    by_cases k : u - b.row.B ∈ window b j
    · rw [Set.indicator_of_mem k, Set.indicator_of_mem (show u ∈ I j from ⟨by linarith [k.1], by linarith [k.2]⟩), mul_comm]
    · rw [Set.indicator_of_notMem k, zero_mul]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have nn (u : ℝ) : 0 ≤ pdf0 u • (gap h.toShape u * exp (u ^ 2 / 4)) :=
    mul_nonneg (gaussianPDFReal_nonneg ..) (mul_nonneg (gap_nonneg h u) (exp_pos _).le)
  have iI (j : ℕ) : Integrable ((I j).indicator fun _ => c j) := (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have iS := integrable_finsetSum (range (20 * b.row.m + 1)) fun j _ => iI j
  have mg := measurable_gap h.toShape
  constructor
  · rw [γ1, gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF]
    exact iS.mono' (Measurable.aestronglyMeasurable ((measurable_gaussianPDFReal 0 1).smul (by fun_prop)))
      (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (nn u)]; exact pt u)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ nn) iS (ae_of_all _ pt)).trans ?_
  rw [integral_finsetSum _ fun j _ => iI j]
  have e (j : ℕ) : ∫ u, (I j).indicator (fun _ => c j) u = 2 / 2 ^ 57 * 0.50065 * |jump b.row j| := by
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith [show (0 : ℝ) < 1 / 2 ^ 57 by positivity]),
      smul_eq_mul]
    simp only [c]; ring
  simp only [e]
  rw [← mul_sum]
  have := h.variation_le
  rw [variation] at this
  linarith
theorem D0_mem : 0 ≤ D0 b.row.B (rule b.row) (env h.toShape) ∧ D0 b.row.B (rule b.row) (env h.toShape) ≤ 1.74e-17 :=
  ⟨integral_nonneg (gap_nonneg h), (integral_mono_of_nonneg (ae_of_all _ (gap_nonneg h)) (gap_weighted h).1 (ae_of_all _ fun u =>
    le_mul_of_one_le_right (gap_nonneg h u) (one_le_exp (by positivity)))).trans (gap_weighted h).2⟩
theorem damp_mem {g r : ℕ} (hr : r ≤ g) : 0 ≤ b.γ * r / g ∧ b.γ * r / g ≤ 0.995 := by
  obtain ⟨a, c⟩ := h.γ_mem
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc]
  exact (mul_le_of_le_one_right a.le (div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity))).trans c
theorem sharpD_le {g r : ℕ} (hr : r ≤ g) : sharpD b.γ g b.row.B (rule b.row) (env h.toShape) r ≤ .ofReal (1 / 2 ^ 53) := by
  obtain ⟨d0, d1⟩ := damp_mem h hr
  have k (u : ℝ) : ‖gap h.toShape u‖ ≤ 2 := by rw [Real.norm_of_nonneg (gap_nonneg h u)]; exact gap_le_two h u
  refine (n2_Tr_le_weight (κ := 3.17) (sqrt_nonneg _) ((sqrt_lt' one_pos).2 (by linarith)) (measurable_gap _)
    (MemLp.of_bound (measurable_gap _).aestronglyMeasurable 2 (ae_of_all _ k)) (gap_nonneg h) (by norm_num) ?_
    (gap_weighted h).1 (gap_weighted h).2).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  rw [sq_sqrt d0]
  have l := pow_le_pow_left₀ d0 d1 2
  rw [inv_le_comm₀ (sqrt_pos.2 (by linarith)) (by positivity)]
  exact le_sqrt_of_sq_le (le_trans (by norm_num) (sub_le_sub_left l 1))
theorem l1_le {g : ℕ} (hg : g ≤ 32) : l1 g εs b.row.B (rule b.row) (env h.toShape) ≤ .ofReal (1 + g / 2 ^ 55) := by
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨d0, d1⟩ := D0_mem h
  have e : 1 ≤ e1r εs ∧ e1r εs ≤ 1 + 1e-30 := by
    unfold e1r εs; constructor
    · rw [le_div_iff₀ (by norm_num)]; norm_num
    · rw [div_le_iff₀ (by norm_num)]; norm_num
  have a : e1r εs / (1 - D0 b.row.B (rule b.row) (env h.toShape)) ≤ exp 1.75e-17 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [add_one_le_exp (1.75e-17 : ℝ)]
  have g0 : (0 : ℝ) ≤ g := by positivity
  have g1 : (g : ℝ) ≤ 32 := by exact_mod_cast hg
  rw [← div_pow]
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) a g).trans ?_
  rw [← exp_nat_mul]
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := g * 1.75e-17) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  nlinarith
theorem bit_le {α : ℝ} (h1 : 2 ≤ α) (h2 : α ≤ 256) : fF α (1 / b.row.p) (D0 b.row.B (rule b.row) (env h.toShape)) εs ≤ 1 / 2 ^ 90 := by
  obtain ⟨d0, d1⟩ := D0_mem h; obtain ⟨p0, p1⟩ := h.p_mem
  have e : 0 ≤ εs ∧ εs ≤ 1e-30 := by unfold εs; norm_num
  have M : 0.0526 ≤ 1 / b.row.p - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
  have m : max 1 (1 / (1 / b.row.p - 1)) ≤ 20 := max_le (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
  unfold fF
  set y := D0 b.row.B (rule b.row) (env h.toShape) + 3 * εs
  have ⟨y0, y1⟩ : 0 ≤ y ∧ y ≤ 1.75e-17 := ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
  have x0 : y * max 1 (1 / (1 / b.row.p - 1)) ≤ 1.75e-17 * 20 := mul_le_mul y1 m (zero_le_one.trans (le_max_left ..)) (by norm_num)
  have x1 : α * (y * max 1 (1 / (1 / b.row.p - 1))) ≤ 0.001 :=
    (mul_le_mul h2 x0 (mul_nonneg y0 (zero_le_one.trans (le_max_left ..))) (by norm_num)).trans (by norm_num)
  have x2 : exp (α * (y * max 1 (1 / (1 / b.row.p - 1)))) ≤ 1.002 := (exp_le_exp.2 x1).trans (by
    have := (abs_le.1 (abs_exp_sub_one_le (x := 0.001) (by norm_num [abs_of_pos]))).2
    norm_num [abs_of_pos] at this ⊢; linarith)
  calc _ ≤ (256 : ℝ) ^ 2 * 1.002 * 1.75e-17 ^ 2 / (2 * 0.0526) := by gcongr
    _ ≤ _ := by norm_num
theorem dev_le_one {x y : ℝ} (h1 : Rf b.row.B b.row.p (env h.toShape).ψm x ≤ y) (h2 : y ≤ Rf b.row.B b.row.p (env h.toShape).ψp x) : |y - 1| ≤ 1 := by
  have a := ratio_le h x
  have c := asm_Rf_nonneg (B := b.row.B) h.p_pos (env_m_nonneg h.toShape) x
  rw [abs_le]; constructor <;> linarith [h.R_mem.2]
/-- The mean of the gap between the ratios is small after smoothing. -/
theorem gap_smooth {s : ℝ} (s0 : 0 < s) (hs : 1 / 32 ≤ s ^ 2) (x : ℝ) : ∫ ξ, gap h.toShape (x + s * ξ) ∂γ1 ≤ 1 / 2 ^ 40 := by
  have s1 : 0.176 ≤ s := by nlinarith
  have p := h.p_pos
  set T : Set ℝ := ⋃ j ∈ range (20 * b.row.m + 1),
    Set.Ico ((edge b.row j - 1 / 2 ^ 57 + b.row.B - x) / s) ((edge b.row j + 1 / 2 ^ 57 + b.row.B - x) / s)
  have mT : MeasurableSet T := measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have le (ξ : ℝ) : gap h.toShape (x + s * ξ) ≤ T.indicator (fun _ => 2) ξ := by
    by_cases c : ξ ∈ T
    · rw [Set.indicator_of_mem c]; exact gap_le_two h _
    · rw [Set.indicator_of_notMem c]
      have := env_gap h.toShape (x + s * ξ - b.row.B)
      rw [sum_eq_zero fun j hj => Set.indicator_of_notMem (fun w => c (Set.mem_iUnion₂.2
        ⟨j, hj, (div_le_iff₀' s0).2 (by linarith [w.1]), (lt_div_iff₀' s0).2 (by linarith [w.2])⟩)) _] at this
      refine sub_nonpos.2 ?_
      have := sub_nonpos.1 this
      unfold Rf; gcongr
  have m : γ1 T ≤ .ofReal (1 / 2 ^ 41) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ (.ofReal (5 / 2 ^ 57)) fun j _ =>
      (γ1_Ico_le le_rfl fun _ _ => abs_nonneg _).trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_)
    · rw [← sub_div, show edge b.row j + 1 / 2 ^ 57 + b.row.B - x - (edge b.row j - 1 / 2 ^ 57 + b.row.B - x) = 2 / 2 ^ 57 by ring]
      have : 2 / 2 ^ 57 / s ≤ 12 / 2 ^ 57 := (div_le_iff₀ s0).2 (by linarith)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero, mul_one]
      linarith
    · rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith [h.toShape.m_mem.2])
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => gap_nonneg h _) ((integrable_const 2).indicator mT) (ae_of_all _ le)).trans ?_
  rw [integral_indicator_const _ mT, smul_eq_mul]
  have := ENNReal.toReal_le_of_le_ofReal (by norm_num) m
  rw [Measure.real]; linarith
/-- A rule between the envelopes, smoothed, lies near the closed form. -/
theorem smooth_near {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ θ, (env h.toShape).ψm θ ≤ f θ) (h2 : ∀ θ, f θ ≤ (env h.toShape).ψp θ) {s : ℝ}
    (s0 : 0 < s) (hs : 1 / 32 ≤ s ^ 2) (x : ℝ) : |∫ ξ, (Rf b.row.B b.row.p f (x + s * ξ) - 1) ∂γ1| ≤
      |smoothF b.row s (b.row.B ^ 2 * (1 - s ^ 2) / 2) (x - b.row.B * (1 - s ^ 2))| + 1 / 2 ^ 40 := by
  have p := h.p_pos
  have w1 (θ : ℝ) := (env_W h.toShape θ).1
  have w2 (θ : ℝ) := (env_W h.toShape θ).2
  have bd {g : ℝ → ℝ} (hg : Measurable g) (a : ∀ θ, (env h.toShape).ψm θ ≤ g θ) (c : ∀ θ, g θ ≤ (env h.toShape).ψp θ) :
      Integrable (fun ξ => Rf b.row.B b.row.p g (x + s * ξ)) γ1 :=
    (integrable_const 2).mono' ((asm_Rf_meas hg).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ξ => by
      have := abs_le.1 (dev_le_one h (asm_Rf_mono p a (x + s * ξ)) (asm_Rf_mono p c (x + s * ξ)))
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have i1 := bd hf h1 h2
  have i2 := bd measurable_W w1 w2
  have ig : Integrable (fun ξ => gap h.toShape (x + s * ξ)) γ1 :=
    (bd (env h.toShape).mp (env_m_le_p _) fun _ => le_rfl).sub (bd (env h.toShape).mm (fun _ => le_rfl) (env_m_le_p _))
  have d : |∫ ξ, (Rf b.row.B b.row.p f (x + s * ξ) - Rf b.row.B b.row.p b.row.W (x + s * ξ)) ∂γ1| ≤ 1 / 2 ^ 40 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (i1.sub i2).abs ig fun ξ => ?_).trans (gap_smooth h s0 hs x))
    have a1 := asm_Rf_mono (B := b.row.B) p h1 (x + s * ξ); have a2 := asm_Rf_mono (B := b.row.B) p h2 (x + s * ξ)
    have a3 := asm_Rf_mono (B := b.row.B) p w1 (x + s * ξ); have a4 := asm_Rf_mono (B := b.row.B) p w2 (x + s * ξ)
    simp only [gap, Pi.sub_apply]; rw [abs_le]; constructor <;> linarith
  rw [integral_sub i1 i2, smooth_closed] at d
  rw [integral_sub i1 (integrable_const 1), integral_const, probReal_univ, one_smul]
  obtain ⟨d1, d2⟩ := abs_le.1 d
  generalize smoothF _ _ _ _ = F at *
  rw [abs_le]; constructor <;> linarith [le_abs_self F, neg_abs_le F]
/-- A value between the two ratios lies near the ratio of the rule at a point of the window. -/
theorem raw_near {x y : ℝ} (h1 : Rf b.row.B b.row.p (env h.toShape).ψm x ≤ y) (h2 : y ≤ Rf b.row.B b.row.p (env h.toShape).ψp x) :
    ∃ θ, |θ - (x - b.row.B)| ≤ 1 / 2 ^ 57 ∧ |y - 1| ≤ |b.row.W θ * exp (b.row.B * θ + b.row.B ^ 2 / 2) / b.row.p - 1| + 1 / 2 ^ 40 := by
  obtain ⟨⟨θ, a, e⟩, θ', a', e'⟩ := env_at h.toShape (x - b.row.B)
  rw [Rf, e] at h2; rw [Rf, e'] at h1
  rcases le_total 1 y with c | c
  · refine ⟨θ, a, ?_⟩
    change _ ≤ |ratioAt b θ - 1| + _
    rw [abs_of_nonneg (sub_nonneg.2 c)]; linarith [(abs_le.1 (ratio_near h a)).2, le_abs_self (ratioAt b θ - 1)]
  · refine ⟨θ', a', ?_⟩
    change _ ≤ |ratioAt b θ' - 1| + _
    rw [abs_of_nonpos (sub_nonpos.2 c)]; linarith [(abs_le.1 (ratio_near h a')).1, neg_abs_le (ratioAt b θ' - 1)]
theorem memLp_dev : MemLp (δf b.row.B (rule b.row)) 2 γ1 :=
  MemLp.of_bound measurable_δf.aestronglyMeasurable 1 (ae_of_all _ fun u => dev_le_one h
    (asm_Rf_mono h.p_pos (fun θ => (env_W h.toShape θ).1) u) (asm_Rf_mono h.p_pos (fun θ => (env_W h.toShape θ).2) u))
end RoomLocal.Tables.Proof
