import AllLive.Witness.FiguresNorm
/-! # A table that passes the check meets the conditions of the masked sum, with coarse tails -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open MomentMatching.Proof (asm_Rf_mono asm_Rf_nonneg asm_Rf_meas)
open scoped ENNReal
variable {r : Row} {hm : 2 * εθ < 1 / r.m}

/-- What the coarse bounds read of a row. -/
structure Plain (r : Row) : Prop where
  (m0 : 0 < r.m) (m1 : r.m ≤ 100) (B1 : r.B ≤ 0.1) (top : r.tab.getD (20 * r.m + 1) 0 = 0) (half : 1 / 2 ≤ r.p)
theorem B_nonneg (r : Row) : 0 ≤ r.B := by unfold Row.B; positivity
theorem Plain.window (h : Plain r) : 2 * εθ < 1 / r.m := by
  have : (r.m : ℝ) ≤ 100 := by exact_mod_cast h.m1
  have : (0 : ℝ) < r.m := by exact_mod_cast h.m0
  rw [lt_div_iff₀ this]; unfold εθ; nlinarith
theorem εθ_le : εθ ≤ 1 / 10 ^ 13 := by unfold εθ; norm_num
/-- The upper ratio is bounded, since the table refuses at the top. -/
theorem Rp_le (h : Plain r) (u : ℝ) : Rf r.B r.p (env r hm).ψp u ≤ 8 := by
  have B0 := B_nonneg r; have B1 := h.B1; have p := h.half; have η := εθ_le; have η0 := εθ_pos
  unfold Rf; rw [div_le_iff₀ (by linarith)]
  rcases le_total (11 : ℝ) u with c | c
  · have : (env r hm).ψp (u - r.B) = 0 := by
      show max _ _ = _; rw [W_top h.top h.m0 (by linarith), W_top h.top h.m0 (by linarith), max_self]
    rw [this, zero_mul]; linarith
  · have e : Real.exp (r.B * u - r.B ^ 2 / 2) ≤ 4 := (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) + 0.1 by nlinarith)).trans (by
      rw [Real.exp_add]
      have := Real.exp_bound' (x := 0.1) (by norm_num) (by norm_num) (n := 1) one_pos
      have a := Real.exp_one_lt_d9
      simp at this; nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.1 : ℝ)])
    have := mul_le_mul (env_p_mem (hm := hm) (u - r.B)).2 e (Real.exp_pos _).le zero_le_one
    linarith
/-- The set of scores near an edge, moved by `B`. -/
def nearEdges (r : Row) : Set ℝ := ⋃ j ∈ range (20 * r.m + 1), Set.Ico (edge r j - εθ + r.B) (edge r j + εθ + r.B)
theorem nearEdges_meas : MeasurableSet (nearEdges r) := measurableSet_biUnion _ fun _ _ => measurableSet_Ico
theorem nearEdges_le (h : Plain r) : γ1 (nearEdges r) ≤ .ofReal (1 / 10 ^ 9) := by
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ (.ofReal (εθ)) fun j _ =>
    (γ1_Ico_le le_rfl fun _ _ => abs_nonneg _).trans (ENNReal.ofReal_le_ofReal (by simp; linarith [εθ_pos]))).trans ?_)
  rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have : (r.m : ℝ) ≤ 100 := by exact_mod_cast h.m1
  exact ENNReal.ofReal_le_ofReal (by push_cast; nlinarith [εθ_le, εθ_pos])
/-- The gap between the two ratios. -/
def gap (r : Row) (hm : 2 * εθ < 1 / r.m) (u : ℝ) : ℝ := Rf r.B r.p (env r hm).ψp u - Rf r.B r.p (env r hm).ψm u
theorem gap_nonneg (p : 0 < r.p) (u : ℝ) : 0 ≤ gap r hm u := sub_nonneg.2 (asm_Rf_mono p env_m_le_p u)
theorem gap_le (h : Plain r) (u : ℝ) : gap r hm u ≤ (nearEdges r).indicator (fun _ => 8) u := by
  have p : 0 < r.p := by linarith [h.half]
  by_cases c : u ∈ nearEdges r
  · rw [Set.indicator_of_mem c, gap]; linarith [Rp_le (hm := hm) h u, asm_Rf_nonneg (B := r.B) p (fun x => (env_m_mem (hm := hm) x).1) u]
  · rw [Set.indicator_of_notMem c]
    have := env_gap (hm := hm) (u - r.B)
    rw [sum_eq_zero fun j hj => Set.indicator_of_notMem (fun w => c (Set.mem_biUnion hj ⟨by linarith [w.1], by linarith [w.2]⟩)) _] at this
    exact sub_nonpos.2 (asm_Rf_mono' p (sub_nonpos.1 this))
where asm_Rf_mono' {B p : ℝ} (hp : 0 < p) {f g : ℝ → ℝ} {u : ℝ} (h : f (u - B) ≤ g (u - B)) : Rf B p f u ≤ Rf B p g u := by
        unfold Rf; gcongr
theorem D0_le (h : Plain r) : D0 r.B (rule r) (env r hm) ≤ 1 / 10 ^ 8 := by
  have p : 0 < r.p := by linarith [h.half]
  refine (integral_mono_of_nonneg (ae_of_all _ (gap_nonneg (hm := hm) p)) ((integrable_const 8).indicator nearEdges_meas)
    (ae_of_all _ (gap_le h))).trans ?_
  rw [integral_indicator_const _ nearEdges_meas, smul_eq_mul]
  have := ENNReal.toReal_le_of_le_ofReal (by norm_num) (nearEdges_le h)
  rw [Measure.real]; linarith
theorem n2_gap_le (h : Plain r) : n2 (gap r hm) ≤ .ofReal (1 / 1000) := by
  have p : 0 < r.p := by linarith [h.half]
  refine n2_le (by norm_num) ((lintegral_mono (g := (nearEdges r).indicator fun _ => .ofReal 64) fun u => ?_).trans ?_)
  · have a := gap_le (hm := hm) h u; have b := gap_nonneg (hm := hm) p u
    by_cases c : u ∈ nearEdges r
    · rw [Set.indicator_of_mem c] at a ⊢; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · rw [Set.indicator_of_notMem c] at a ⊢; simp [le_antisymm a b]
  · rw [lintegral_indicator_const nearEdges_meas]
    refine (mul_le_mul_right (nearEdges_le h) _).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem measurable_gap : Measurable (gap r hm) := (asm_Rf_meas (env r hm).mp).sub (asm_Rf_meas (env r hm).mm)

/-! ## The main term -/
/-- The main term and half the term for the envelopes add up to one sum. -/
theorem main_eq {γ B η : ℝ} {g : ℕ} {ψ : Rule} {E : Env ψ.ψ η} (fin : ∀ k ∈ Icc 1 g, sharpN γ g B ψ k ≠ ⊤) :
    sharpL γ g B ψ + sharpLD γ g B ψ E / 2 = ∑ k ∈ Icc 1 g, (g.choose k : ℝ≥0∞) * (sharpN γ g B ψ k + sharpD γ g B ψ E k) ^ k := by
  unfold sharpL sharpLD
  rw [mul_comm 2, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num), ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_add, add_tsub_cancel_of_le (pow_le_pow_left' le_self_add k)]
theorem damp_le_one {γ : ℝ} (h : γ ≤ 1) {g k : ℕ} (hk : k ∈ Icc 1 g) : √(γ * k / g) ^ 2 ≤ 1 := by
  have ⟨a, b⟩ := mem_Icc.1 hk
  have g0 : (0 : ℝ) < g := by exact_mod_cast a.trans b
  have : (k : ℝ) ≤ g := by exact_mod_cast b
  rw [sq_le_one_iff₀ (Real.sqrt_nonneg _), Real.sqrt_le_one, div_le_one g0]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
theorem γ_le_one (r : Row) : r.γ ≤ 1 := by unfold Row.γ; linarith [show (0 : ℝ) ≤ V₀ / r.V by positivity]
theorem measurable_δf : Measurable (δf r.B (rule r)) := (asm_Rf_meas measurable_W).sub_const 1
theorem main_le (h : Plain r) {n : ℝ} (n0 : 0 ≤ n) (hn : n2 (δf r.B (rule r)) ≤ .ofReal n) {g : ℕ} (hg : (1 + (n + 1 / 1000)) ^ g ≤ 2) :
    sharpL r.γ g r.B (rule r) + sharpLD r.γ g r.B (rule r) (env r hm) / 2 ≤ 1 := by
  have N k (hk : k ∈ Icc 1 g) : sharpN r.γ g r.B (rule r) k ≤ .ofReal n := (n2_Tr_le (damp_le_one (γ_le_one r) hk) measurable_δf).trans hn
  have D k (hk : k ∈ Icc 1 g) : sharpD r.γ g r.B (rule r) (env r hm) k ≤ .ofReal (1 / 1000) :=
    (n2_Tr_le (damp_le_one (γ_le_one r) hk) measurable_gap).trans (n2_gap_le h)
  rw [main_eq fun k hk => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (N k hk)]
  refine (sum_le_sum (g := fun k => .ofReal (g.choose k * (n + 1 / 1000) ^ k)) fun k hk => ?_).trans ?_
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add n0 (by norm_num)]
    gcongr <;> [exact N k hk; exact D k hk]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_le_one]
    rw [add_comm, add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos g)] at hg
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, zero_add] at hg
    rw [← Ico_add_one_right_eq_Icc]; simp only [mul_comm (g.choose _ : ℝ)]; exact le_of_add_le_add_left (hg.trans_eq one_add_one_eq_two.symm)

/-! ## Constant tails -/
def flatX : XiData := ⟨fun _ _ => 9, fun _ => 8, fun n => n + 1⟩
theorem abs_integral_le {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |∫ ξ, f ξ ∂γ1| ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := γ1) (f := f) (C := c) (ae_of_all _ h)
theorem flat_ok (h : Plain r) (g : ℕ) : XiOK g r.B (rule r) (env r hm) flatX := by
  have p : 0 < r.p := by linarith [h.half]
  have a u := Rp_le (hm := hm) h u
  have b u : 0 ≤ Rf r.B r.p (env r hm).ψm u := asm_Rf_nonneg p (fun x => (env_m_mem x).1) u
  have c u := gap_nonneg (hm := hm) p u
  have n (x : ℝ) (hx : x ≤ 9) : ENNReal.ofReal x ≤ 9 := (ENNReal.ofReal_le_ofReal hx).trans_eq (by norm_num)
  refine ⟨fun _ => monotoneOn_const, monotoneOn_const, fun k _ x => ⟨n _ (abs_integral_le fun ξ => ?_), n _ (abs_integral_le fun ξ => ?_)⟩,
    fun x => (ENNReal.ofReal_le_ofReal (a x)).trans_eq (by norm_num [flatX]), by norm_num [flatX],
    fun i j l => by simpa [flatX] using l, Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop⟩ <;>
  · set u := x + √(1 - (k : ℝ) / g) * ξ
    have := a u; have := b u; have := c u
    simp only [gap] at *; rw [abs_le]; constructor <;> simp only [δp, δm, rule] <;> change _ ≤ _ <;> unfold Row.p at * <;> linarith
theorem tail_le (y : ℝ) : γ1 (Set.Ioi y) ≤ .ofReal (2 * Real.exp (-y)) := by
  have i : Integrable (fun x => Real.exp (1 * x)) γ1 := integrable_exp_mul_gaussianReal 1
  have := measure_ge_le_exp_mul_mgf (μ := γ1) (X := id) y zero_le_one i
  rw [mgf_id_gaussianReal] at this
  have e : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    simp [sum_range_succ] at this; linarith
  refine (measure_mono (t := {ω | y ≤ id ω}) fun x (hx : y < x) => hx.le).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (this.trans ?_)
  simp only [zero_mul, NNReal.coe_one, one_pow, mul_one, zero_add, neg_mul, one_mul]
  nlinarith [Real.exp_pos (-y)]
theorem tails_ne_top : ∑' i : ℕ, γ1 (Set.Ioi ((i : ℝ) + 1)) ≠ ⊤ := by
  have s : Summable fun i : ℕ => 2 * Real.exp (-((i : ℝ) + 1)) := by
    simpa only [neg_add, Real.exp_add, mul_comm, mul_assoc] using (Real.summable_exp_neg_nat.mul_right (Real.exp (-1))).mul_left 2
  exact ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s ▸ ENNReal.ofReal_ne_top)
    (ENNReal.tsum_le_tsum fun i => tail_le _)
theorem PsiE_ne_top {α : ℝ} {x : ℝ≥0∞} (h : x ≠ ⊤) : PsiE α x ≠ ⊤ := by rw [PsiE, if_neg h]; exact ENNReal.ofReal_ne_top
theorem flat_finite {γ ε α B η : ℝ} {g : ℕ} {ψ : Rule} {E : Env ψ.ψ η} (main : sharpL γ g B ψ + sharpLD γ g B ψ E / 2 ≤ 1) :
    Xi γ g ε α B ψ E flatX ≠ ⊤ := by
  have L : sharpL γ g B ψ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans main)
  have LD : sharpLD γ g B ψ E ≠ ⊤ := fun c => by
    rw [c, ENNReal.top_div_of_ne_top (by norm_num), add_top] at main; exact absurd main (by simp)
  have l : l1 g ε B ψ E ≠ ⊤ := ENNReal.ofReal_ne_top
  have d y : Dp g ε B ψ E flatX y = Dp g ε B ψ E flatX 0 := rfl
  have d' y : Dm g ε B ψ E flatX y = Dm g ε B ψ E flatX 0 := rfl
  have D : Dp g ε B ψ E flatX 0 ≠ ⊤ := ENNReal.sub_ne_top (ENNReal.mul_ne_top l (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ne_top_of_le_ne_top (ENNReal.sub_ne_top (by simp [flatX])) (min_le_right ..)⟩))
  have G : gg g ε α B ψ E flatX 0 ≠ ⊤ := (max_lt (PsiE_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, D⟩)).lt_top
    (PsiE_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)).lt_top).ne
  have e : expE (ENNReal.ofReal α * Dp g ε B ψ E flatX (flatX.y 0)) ≠ ⊤ := by
    rw [expE, if_neg (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d _ ▸ D))]; exact ENNReal.ofReal_ne_top
  unfold Xi
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top e) (ENNReal.pow_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness), by finiteness⟩)), ENNReal.mul_ne_top (by finiteness) ?_⟩
  show ∑' i : ℕ, γ1 (Set.Ioi ((i : ℝ) + 1)) * gg g ε α B ψ E flatX 0 ≠ ⊤
  rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_ne_top tails_ne_top G
theorem plain_of {κ a b s : ℚ} (h : tableOk r κ a b s) (half : 1 / 2 ≤ κ - s) : Plain r ∧ r.p < 1 ∧ (κ - s : ℝ) ≤ r.p := by
  have near := abs_le.1 (table_bounds h).1
  simp only [tableOk, decide_eq_true_eq] at h
  obtain ⟨m0, m1, hb, top, -, -, -, one, -⟩ := h
  have : (1 / 2 : ℝ) ≤ κ - s := by simpa using (Rat.cast_le (K := ℝ)).2 half
  have : (κ : ℝ) + s < 1 := by exact_mod_cast one
  refine ⟨⟨m0, m1, ?_, top, by linarith⟩, by linarith, by linarith⟩
  unfold Row.B; rw [div_le_iff₀ (by norm_num)]; have : (r.bnd : ℝ) ≤ 1000 := by exact_mod_cast hb
  linarith
/-- A row that passes the check has figures for up to `N` honest parties, at each order. -/
theorem figures_of {κ a b s : ℚ} (h : tableOk r κ a b s) (half : 1 / 2 ≤ κ - s) (two : (1 + (s / (κ - s) + 1 / 1000)) ^ r.N ≤ 2)
    {g : ℕ} (hg : g ≤ r.N) (α : ℝ) : Nonempty (Figures r g α) := by
  obtain ⟨pl, p1, lo⟩ := plain_of h half
  have s0 : (0 : ℝ) ≤ s := (abs_nonneg _).trans (table_bounds h).1
  have k0 : (0 : ℝ) < κ - s := by have : (1 / 2 : ℝ) ≤ κ - s := by simpa using (Rat.cast_le (K := ℝ)).2 half
                                  linarith
  have n0 : (0 : ℝ) ≤ s / (κ - s) := by positivity
  have main := main_le (hm := pl.window) pl n0 ((table_bounds h).2.trans (ENNReal.ofReal_le_ofReal (by gcongr))) (g := g)
    ((pow_le_pow_right₀ (by linarith) hg).trans (by simpa using (Rat.cast_le (K := ℝ)).2 two))
  exact ⟨⟨rule r, env r pl.window, flatX, rfl, ⟨by linarith [pl.half], p1⟩, (D0_le pl).trans (by norm_num), main, flat_ok pl g,
    flat_finite main⟩⟩
end AllLive.Witness
