import LowerBounds.Squares.Proof.Cut

/-!
# Proof of the bound for many attempts
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares.Data

open MeasureTheory ProbabilityTheory InformationTheory Classical
open scoped ENNReal NNReal

variable {J n Run View : Type} [Fintype J] [Fintype n] [Fintype Run] [Fintype View] [MeasurableSpace Run]
  [DiscreteMeasurableSpace Run] [MeasurableSpace View] [DiscreteMeasurableSpace View] {D : Data J n Run View}

/-- The mean pass chance of an attempt if the test were exact at every shift. -/
def pass (D : Data J n Run View) (r : Run) (j : J) : ℝ :=
  D.p * Real.exp (gain (fun _ : Unit => D.a) D.c D.h () (D.x r j))

variable (G : D.Good) {Y : ℝ} (hY : ∀ r j, relSq D.a (D.x r j) ≤ Y ^ 2)
include G

lemma p_le_one (r : Run) (j : J) : D.p ≤ 1 := by
  simpa [logRatio] using G.test r j 0 (by simp [relSq]; positivity)

lemma long_le (Y : ℝ) : normal D.s D.shortᶜ ≤ ENNReal.ofReal (tail (Fintype.card n) D.h D.B Y) := by
  have := tail_bound G.ha G.hb G.hc G.hh G.hs (B := D.B) (Y := Y) 0 (by simp [relSq]; positivity)
    (G := fun _ => 1) measurable_const
  simpa [short] using this

lemma gain_tag (r : Run × (J → Bool)) : Real.exp (gain D.aL D.cL D.h (D.tag r) (D.yL r)) =
    ∏ j, if r.2 j then Real.exp (gain (fun _ : Unit => D.a) D.c D.h () (D.x r.1 j)) else 1 := by
  rw [gain, Fintype.sum_prod_type, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : r.2 j
  · simp [hj, gain, aL, cL, yL, tag, keep, Function.uncurry]
  · have : ∀ i, (D.c i : ℝ) ≠ 0 := fun i => (show (0 : ℝ) < D.c i from c_pos' G i).ne'
    simp [hj, aL, cL, yL, tag, keep, Function.uncurry, this]

lemma score_tag (r : Run × (J → Bool)) : score D.aL D.bL D.cL D.h (D.tag r) (D.yL r) =
    ∑ j, if r.2 j then score (fun _ : Unit => D.a) (fun _ => D.b) D.c D.h () (D.x r.1 j) else 0 := by
  rw [score, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : r.2 j
  · simp [hj, score, aL, bL, cL, yL, tag, keep, Function.uncurry]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (D.c i : ℝ) ≠ 0 := (show (0 : ℝ) < D.c i from c_pos' G i).ne'
    simp [hj, aL, bL, cL, yL, tag, keep, Function.uncurry, this]
    field_simp
    ring

lemma W_gain (r : Run × (J → Bool)) : D.W r * Real.exp (gain D.aL D.cL D.h (D.tag r) (D.yL r)) =
    D.P.real {r.1} * ∏ j, if r.2 j then D.pass r.1 j else D.fail r.1 j := by
  rw [gain_tag G, W, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [pass]

lemma exp_integrable (r j) : Integrable (fun v => Real.exp (logRatio D.a (D.x r j) v)) (normal D.s) := by
  refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => (Real.exp_pos _).le)).mp ?_
  rw [lintegral_exp_logRatio G.ha G.hb G.hc G.hh G.hs]; exact ENNReal.ofReal_ne_top

lemma integral_exp (r j) : ∫ v, Real.exp (logRatio D.a (D.x r j) v) ∂normal D.s =
    Real.exp (gain (fun _ : Unit => D.a) D.c D.h () (D.x r j)) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (exp_integrable G r j) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    lintegral_exp_logRatio G.ha G.hb G.hc G.hh G.hs]

include hY

/-- The weight of long shifts, against a function `F` of the shift. -/
lemma long_weight (r j) {F : (n → ℝ) → ℝ} (hF : Measurable F) (F0 : ∀ v, 0 ≤ F v) {k : ℝ} (k0 : 0 ≤ k)
    (hk : ∫⁻ v, ENNReal.ofReal (F v) ∂normalAt (fun i => -(2 * D.s i * D.x r j i / D.a i)) (fun i => 2 * D.s i) ≤
      ENNReal.ofReal k) :
    Integrable (D.shortᶜ.indicator fun v => Real.exp (logRatio D.a (D.x r j) v) * F v) (normal D.s) ∧
      ∫ v, D.shortᶜ.indicator (fun v => Real.exp (logRatio D.a (D.x r j) v) * F v) v ∂normal D.s ≤
        tail (Fintype.card n) D.h D.B Y * k := by
  have t0 : 0 ≤ tail (Fintype.card n) D.h D.B Y := (Real.exp_pos _).le
  have p0 : ∀ v, 0 ≤ D.shortᶜ.indicator (fun v => Real.exp (logRatio D.a (D.x r j) v) * F v) v :=
    Set.indicator_nonneg fun v _ => mul_nonneg (Real.exp_pos _).le (F0 v)
  have m0 : Measurable (D.shortᶜ.indicator fun v => Real.exp (logRatio D.a (D.x r j) v) * F v) :=
    Measurable.indicator (by fun_prop) D.measurableSet_short.compl
  have key : ∫⁻ v, ENNReal.ofReal (D.shortᶜ.indicator (fun v => Real.exp (logRatio D.a (D.x r j) v) * F v) v)
      ∂normal D.s ≤ ENNReal.ofReal (tail (Fintype.card n) D.h D.B Y * k) := by
    have h1 := tail_bound G.ha G.hb G.hc G.hh G.hs (B := D.B) (D.x r j) (hY r j)
      (G := fun v => ENNReal.ofReal (F v)) (by fun_prop)
    rw [ENNReal.ofReal_mul t0]
    refine le_trans ?_ (h1.trans (mul_le_mul_right hk _))
    erw [← lintegral_indicator D.measurableSet_short.compl]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ D.shortᶜ
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (logRatio_le_linear G.ha _ _))) _
    · simp [Set.indicator_of_notMem hv]
  have i0 := (lintegral_ofReal_ne_top_iff_integrable m0.aestronglyMeasurable (ae_of_all _ p0)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top key)
  refine ⟨i0, ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ p0),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg t0 k0)] at key

lemma pass_add_fail (r j) : 1 - tail (Fintype.card n) D.h D.B Y ≤ D.pass r j + D.fail r j ∧
    D.pass r j + D.fail r j ≤ 1 + tail (Fintype.card n) D.h D.B Y := by
  obtain ⟨i1, b1⟩ := long_weight G hY r j (F := fun _ => 1) measurable_const (fun _ => zero_le_one) zero_le_one (by simp)
  have t0 : 0 ≤ tail (Fintype.card n) D.h D.B Y := (Real.exp_pos _).le
  have p0 : 0 ≤ ∫ v, D.shortᶜ.indicator (fun v => Real.exp (logRatio D.a (D.x r j) v) * 1) v ∂normal D.s :=
    integral_nonneg (Set.indicator_nonneg fun v _ => by positivity)
  have i2 : Integrable (D.shortᶜ.indicator fun _ => (1 : ℝ)) (normal D.s) :=
    (integrable_const _).indicator D.measurableSet_short.compl
  have e : D.pass r j + D.fail r j = 1 - (normal D.s).real D.shortᶜ +
      D.p * ∫ v, D.shortᶜ.indicator (fun v => Real.exp (logRatio D.a (D.x r j) v) * 1) v ∂normal D.s := by
    have i3 : Integrable (fun v => (1 : ℝ) - D.shortᶜ.indicator (fun _ => (1 : ℝ)) v) (normal D.s) :=
      (integrable_const _).sub i2
    have e1 : (1 : ℝ) - (normal D.s).real D.shortᶜ =
        ∫ v, (1 : ℝ) - D.shortᶜ.indicator (fun _ => (1 : ℝ)) v ∂normal D.s := by
      rw [integral_sub (integrable_const _) i2, integral_indicator D.measurableSet_short.compl]; simp
    rw [pass, ← integral_exp G, fail, e1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((exp_integrable G r j).const_mul _) (icoef_integrable G r j false),
      ← integral_add i3 (i1.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ D.short <;> simp [hv, coef]
  have l1 : (normal D.s).real D.shortᶜ ≤ tail (Fintype.card n) D.h D.B Y :=
    ENNReal.toReal_le_of_le_ofReal t0 (long_le G Y)
  have l2 : 0 ≤ (normal D.s).real D.shortᶜ := measureReal_nonneg
  have := p_le_one G r j
  have := G.hp
  rw [e]
  constructor <;> nlinarith

/-- The mean cap on long shifts. -/
lemma lintegral_cap [IsProbabilityMeasure D.P] {g : ℝ} (g0 : 0 ≤ g) (hg : ∀ i, (D.c i : ℝ) ≤ g * D.a i) :
    ∫⁻ q, {q | D.passShort q}ᶜ.indicator (fun q => ENNReal.ofReal (D.capF q)) q ∂D.Q ≤
      ENNReal.ofReal (Fintype.card J * tail (Fintype.card n) D.h D.B Y *
        ((1 + tail (Fintype.card n) D.h D.B Y) ^ Fintype.card J *
          (Fintype.card J * (g * D.B ^ 2 / (2 * D.h) + ∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2) +
            Fintype.card n + 2 * D.h * Y ^ 2 + ∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2))) := by
  set τ := tail (Fintype.card n) D.h D.B Y with hτ
  set ℓ := ∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2 with hℓ
  set k := Fintype.card J * (g * D.B ^ 2 / (2 * D.h) + ℓ) with hk
  have t0 : 0 ≤ τ := (Real.exp_pos _).le
  have l0 : 0 ≤ ℓ := Finset.sum_nonneg fun i _ => capLog_nonneg i
  have c0 : 0 ≤ g * D.B ^ 2 / (2 * D.h) + ℓ := by positivity
  have k0 : 0 ≤ k := by positivity
  set T : (n → ℝ) → ℝ := D.shortᶜ.indicator fun v => k + blockCap D.a D.b D.s D.h v with hT
  have T0 : ∀ v, 0 ≤ T v := Set.indicator_nonneg fun v _ => add_nonneg k0 (blockCap_nonneg v)
  have Tm : Measurable T := Measurable.indicator (by fun_prop) D.measurableSet_short.compl
  set φ : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ) → ℝ≥0∞ :=
    fun q => ∑ i, if q.1.1.2 i then ENNReal.ofReal (T (D.fwd q.2 i)) else 0 with hφ
  have φm : Measurable φ := Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have le1 : ∀ q, {q | D.passShort q}ᶜ.indicator (fun q => ENNReal.ofReal (D.capF q)) q ≤ φ q := by
    intro q
    refine Set.indicator_apply_le' (fun hq => ?_) fun _ => zero_le
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, passShort, not_forall] at hq
    obtain ⟨i, hi, hi'⟩ := hq
    have e : φ q = ENNReal.ofReal (∑ i, if q.1.1.2 i then T (D.fwd q.2 i) else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs; exacts [T0 _, le_rfl]]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    have s1 : D.capF q ≤ ∑ j, ((g * D.B ^ 2 / (2 * D.h) + ℓ) +
        ((if q.1.1.2 j then T (D.fwd q.2 j) else 0) - if j = i then k else 0)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : q.1.1.2 j
      · by_cases hs : D.fwd q.2 j ∈ D.short
        · have := blockCap_short G.ha G.hb G.hc G.hh G.hs g0 hg hs
          have hji : j ≠ i := fun e => hi' (e ▸ hs)
          simp only [hj, if_true, hji, if_false, sub_zero]
          linarith [T0 (D.fwd q.2 j)]
        · simp only [hj, if_true, hT, Set.indicator_of_mem (show _ ∈ D.shortᶜ from hs)]
          split_ifs <;> linarith
      · have hji : j ≠ i := fun e => hj (e ▸ hi)
        simp [hj, hji, c0]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at s1
    linarith
  refine (lintegral_mono le1).trans ?_
  rw [lintegral_Q G φm fun _ _ _ => rfl]
  set tl : Run → J → ℝ := fun r i => ∫ v, D.shortᶜ.indicator
    (fun v => Real.exp (logRatio D.a (D.x r i) v) * (k + blockCap D.a D.b D.s D.h v)) v ∂normal D.s with htl
  have lw := fun r i => long_weight G hY r i (F := fun v => k + blockCap D.a D.b D.s D.h v) (by fun_prop)
    (fun v => add_nonneg k0 (blockCap_nonneg v)) (k := k + Fintype.card n + 2 * D.h * Y ^ 2 + ℓ) (by positivity)
    (lintegral_blockCap G.ha G.hb G.hc G.hh G.hs k0 _ (hY r i))
  have tl0 : ∀ r i, 0 ≤ tl r i := fun r i => integral_nonneg (Set.indicator_nonneg fun v _ =>
    mul_nonneg (Real.exp_pos _).le (add_nonneg k0 (blockCap_nonneg v)))
  set w : Run → J → J → Bool → ℝ := fun r i j t =>
    if t then (if j = i then D.p * tl r i else D.pass r j) else D.fail r j with hw
  have w0 : ∀ r i j t, 0 ≤ w r i j t := fun r i j t => by
    simp only [hw]; split_ifs
    exacts [mul_nonneg G.hp (tl0 r i), mul_nonneg G.hp (Real.exp_pos _).le, fail_nonneg G _ _]
  have e2 : ∀ r : Run × (J → Bool), ∫⁻ ν, ENNReal.ofReal (D.W r * D.tilt r ν) *
      ∫⁻ g, φ ((D.tag r, Function.uncurry (keep r.2 (D.x r.1 + ν + g))), D.backF ν)
        ∂(Measure.pi fun _ => normal D.b) ∂D.prior =
      ENNReal.ofReal (D.P.real {r.1} * ∑ i, (∏ j, w r.1 i j (r.2 j)) * if r.2 i then 1 else 0) := by
    intro r
    have tm : Measurable (D.tilt r) := Finset.measurable_prod _ fun j _ => by split_ifs <;> fun_prop
    simp only [hφ, tag, fwd_backF G, lintegral_const, measure_univ, mul_one, Finset.mul_sum]
    rw [lintegral_finsetSum _ fun i _ => by split_ifs <;> fun_prop, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg measureReal_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => w0 _ _ _ _) (by split_ifs <;> norm_num))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r.2 i
    swap; · simp [hi]
    set E : J → (n → ℝ) → ℝ := fun j => if j = i then D.shortᶜ.indicator
      (fun v => Real.exp (logRatio D.a (D.x r.1 i) v) * (k + blockCap D.a D.b D.s D.h v)) else
        if r.2 j then fun v => Real.exp (logRatio D.a (D.x r.1 j) v) else fun _ => 1 with hE
    have E0 : ∀ j v, 0 ≤ E j v := fun j v => by
      simp only [hE]; split_ifs
      exacts [Set.indicator_nonneg (fun v _ => mul_nonneg (Real.exp_pos _).le (add_nonneg k0 (blockCap_nonneg v))) v,
        (Real.exp_pos _).le, zero_le_one]
    have Ei : ∀ j, Integrable (E j) (normal D.s) := fun j => by
      simp only [hE]; split_ifs
      exacts [(lw r.1 i).1, exp_integrable G _ _, integrable_const _]
    have e3 : ∀ ν : J → n → ℝ, ENNReal.ofReal (D.W r * D.tilt r ν) * ENNReal.ofReal (T (ν i)) =
        ENNReal.ofReal (D.W r) * ENNReal.ofReal (∏ j, E j (ν j)) := fun ν => by
      rw [mul_comm, ← ENNReal.ofReal_mul (T0 _), ← ENNReal.ofReal_mul (W_nonneg G r), mul_left_comm]
      congr 2
      rw [tilt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← mul_assoc]
      congr 1
      · by_cases hv : ν i ∈ D.shortᶜ <;> simp [hE, hT, hi, hv, mul_comm]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [hE, Finset.ne_of_mem_erase hj, if_false]
        split_ifs <;> rfl
    simp only [hi, if_true, e3, mul_one]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, prior, lintegral_pi_prod _ E0 Ei,
      ← ENNReal.ofReal_mul (W_nonneg G r), W, mul_assoc, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hE, hw, hi, htl]
    · by_cases hj' : r.2 j <;> simp [hE, hw, hj, hj', pass, integral_exp G]
  simp only [e2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => w0 _ _ _ _) (by split_ifs <;> norm_num))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  calc _ ≤ ∑ r, D.P.real {r} * (Fintype.card J * τ *
        ((1 + τ) ^ Fintype.card J * (k + Fintype.card n + 2 * D.h * Y ^ 2 + ℓ))) := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul _ _
          (τ * ((1 + τ) ^ Fintype.card J * (k + Fintype.card n + 2 * D.h * Y ^ 2 + ℓ))) fun i _ => ?_).trans
          (by simp [mul_assoc])
        rw [sum_pattern_at (w r i) i 1]
        have b1 : ∏ j ∈ Finset.univ.erase i, (w r i j true + w r i j false) ≤ (1 + τ) ^ Fintype.card J := by
          refine (Finset.prod_le_prod₀ (g := fun _ => 1 + τ) (fun j _ => add_nonneg (w0 _ _ _ _) (w0 _ _ _ _))
            fun j hj => ?_).trans ?_
          · simpa [hw, Finset.ne_of_mem_erase hj] using (pass_add_fail G hY r j).2
          · rw [Finset.prod_const]
            exact pow_le_pow_right₀ (by linarith) (Finset.card_le_univ _)
        have b2 : w r i i true ≤ τ * (k + Fintype.card n + 2 * D.h * Y ^ 2 + ℓ) := by
          simp only [hw, if_true]
          exact (mul_le_of_le_one_left (tl0 r i) (p_le_one G r i)).trans (lw r i).2
        calc _ ≤ τ * (k + Fintype.card n + 2 * D.h * Y ^ 2 + ℓ) * 1 * (1 + τ) ^ Fintype.card J := by
              have := Finset.prod_nonneg (s := Finset.univ.erase i)
                fun j _ => add_nonneg (w0 r i j true) (w0 r i j false)
              gcongr
          _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul]; simp

theorem many [IsProbabilityMeasure D.P] {g : ℝ} (g0 : 0 ≤ g) (hg : ∀ i, (D.c i : ℝ) ≤ g * D.a i) {M : ℕ}
    (hM : FewNonces D.shown D.x M)
    (hm : ∀ j, ∑ i, (D.a i : ℝ) / (D.c i + D.h * D.a i) ≤
      ∑ r, D.P.real {r} * ∑ i, D.x r j i ^ 2 / (D.c i + D.h * D.a i))
    (Ω : Measure (View × (J → Bool × (n → ℝ)))) [IsProbabilityMeasure Ω] {α β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (loss : D.Tested Ω α β γ
      (Fintype.card J * (g * D.B ^ 2 / (2 * D.h) + ∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2)))
    (hτ : tail (Fintype.card n) D.h D.B Y ≤ 1) :
    D.h / (1 + D.h) * ((1 - Fintype.card J * tail (Fintype.card n) D.h D.B Y) *
        Real.exp (-Fintype.card n * D.h ^ 2 / 2) * (Fintype.card J * D.p) * (∑ i, Real.log (D.c i / D.b i) / 2) -
        (1 + tail (Fintype.card n) D.h D.B Y) ^ Fintype.card J * Real.log M) ≤
      β + γ - α + slack (Fintype.card J) (Fintype.card n) (tail (Fintype.card n) D.h D.B Y) D.h g D.B Y
        (∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2) := by
  have cap := lintegral_cap G hY g0 hg
  have paf := pass_add_fail G hY
  have lg := long_le G Y
  set τ := tail (Fintype.card n) D.h D.B Y with hτ'
  have t0 : 0 ≤ τ := (Real.exp_pos _).le
  have l0 : 0 ≤ ∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2 := Finset.sum_nonneg fun i _ => capLog_nonneg i
  have dm := measurable_dens D.W D.tag D.yL D.bL D.cL
  have fin := finite_sumDist_dens (h := D.h) D.tag D.yL (bL_pos G) (aL_add G) (W_nonneg G)
  have fin' := finite_sumDist Measure.count (noise_add D.cL) dm (T := 1 + D.h) (t := 1) (r := D.h) rfl
  have hM' : ∀ l, ((Finset.univ.filter fun r => D.tag r = l).image D.yL).card ≤ M := fun l => by
    refine le_trans ?_ (card_le_of_fewNonces hM l.1)
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := fun x => Function.uncurry (keep l.2 x)))
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨r, rfl, rfl⟩ := hy
    exact ⟨_, ⟨r.1, rfl, rfl⟩, rfl⟩
  have co := core D.tag D.yL (bL_pos G) (aL_add G) (W_nonneg G) (by convert hM') G.hh
    (sumDist (noise D.cL) Measure.count (dens D.W D.tag D.yL D.bL D.cL) 1 D.h)
  have pr : D.prior D.allShortᶜ ≤ ENNReal.ofReal (Fintype.card J * τ) := by
    have : D.allShortᶜ = ⋃ j, (fun ν => ν j) ⁻¹' D.shortᶜ := by ext ν; simp [allShort]
    rw [this]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    exact ((measurePreserving_eval (fun _ : J => normal D.s) j).measure_preimage
      D.measurableSet_short.compl.nullMeasurableSet).trans_le lg
  set w : Run → J → Bool → ℝ := fun r j t => if t then D.pass r j else D.fail r j with hw
  have k0 : ∀ r j, 0 ≤ D.pass r j := fun r j => mul_nonneg G.hp (Real.exp_pos _).le
  have c0 : 0 ≤ ∑ i, Real.log (D.c i / D.b i) / 2 := Finset.sum_nonneg fun i _ => by
    have h1 : (0 : ℝ) < D.b i := G.hb i
    refine div_nonneg (Real.log_nonneg ?_) zero_le_two
    rw [one_le_div h1, ← G.hc i]; simp
  have s1 : ∑ r, D.W r * Real.exp (gain D.aL D.cL D.h (D.tag r) (D.yL r)) ≤ (1 + τ) ^ Fintype.card J := by
    simp only [W_gain G, Fintype.sum_prod_type, ← Finset.mul_sum]
    calc _ ≤ ∑ r, D.P.real {r} * (1 + τ) ^ Fintype.card J :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by
            refine (sum_pattern (w r)).trans_le ((Finset.prod_le_prod₀ (g := fun _ => 1 + τ)
              (fun j _ => add_nonneg (k0 r j) (fail_nonneg G r j)) fun j _ => (paf r j).2).trans (by simp)))
            measureReal_nonneg
      _ = _ := by rw [← Finset.sum_mul]; simp
  have s2 : (1 - Fintype.card J * τ) * Real.exp (-Fintype.card n * D.h ^ 2 / 2) * (Fintype.card J * D.p) *
      (∑ i, Real.log (D.c i / D.b i) / 2) ≤ ∑ r, D.W r * Real.exp (gain D.aL D.cL D.h (D.tag r) (D.yL r)) *
        score D.aL D.bL D.cL D.h (D.tag r) (D.yL r) := by
    set σ : Run → J → ℝ := fun r j => score (fun _ : Unit => D.a) (fun _ => D.b) D.c D.h () (D.x r j) with hσ
    have σ0 : ∀ r j, 0 ≤ σ r j := fun r j => score_nonneg G.hb G.hc _
    have u0 : 0 ≤ (1 - τ) ^ Fintype.card J := pow_nonneg (by linarith) _
    have u1 : 1 - Fintype.card J * τ ≤ (1 - τ) ^ Fintype.card J := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -τ) (by linarith) (Fintype.card J)
    have one : ∀ j, Real.exp (-Fintype.card n * D.h ^ 2 / 2) * D.p * (∑ i, Real.log (D.c i / D.b i) / 2) ≤
        ∑ r, D.P.real {r} * (D.pass r j * σ r j) := fun j => by
      have a1 := gain_score (fun _ : Unit => D.a) (fun _ => D.b) D.c D.h () G.hb G.hc (fun r => D.P.real {r})
        (fun r => measureReal_nonneg) (by simp) (fun r => D.x r j) (hm j)
      have a2 := mean_exp_gain G.ha G.hb G.hc (fun r => D.P.real {r}) (fun r => measureReal_nonneg) (by simp)
        (fun r => D.x r j) (hm j)
      have a3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a2 c0).trans a1) G.hp
      rw [Finset.mul_sum _ _ D.p] at a3
      calc _ = D.p * (Real.exp (-Fintype.card n * D.h ^ 2 / 2) * ∑ i, Real.log (D.c i / D.b i) / 2) := by ring
        _ ≤ _ := a3.trans (le_of_eq (Finset.sum_congr rfl fun r _ => by simp only [pass, hσ]; ring))
    calc _ ≤ (1 - τ) ^ Fintype.card J * ∑ _j : J, Real.exp (-Fintype.card n * D.h ^ 2 / 2) * D.p *
          (∑ i, Real.log (D.c i / D.b i) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have := G.hp
          calc _ = (1 - Fintype.card J * τ) * (Fintype.card J * (Real.exp (-Fintype.card n * D.h ^ 2 / 2) * D.p *
                ∑ i, Real.log (D.c i / D.b i) / 2)) := by ring
            _ ≤ _ := by gcongr
      _ ≤ (1 - τ) ^ Fintype.card J * ∑ j, ∑ r, D.P.real {r} * (D.pass r j * σ r j) := by
          gcongr with j; exact one j
      _ ≤ _ := by
          simp only [W_gain G, score_tag G, Fintype.sum_prod_type, mul_assoc]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun j _ => ?_
          refine le_trans ?_ (sum_pattern_at (w r) j (σ r j)).ge
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (k0 r j) (σ0 r j))
          refine le_trans (pow_le_pow_of_le_one (by linarith) (by linarith)
            (Finset.card_le_univ (Finset.univ.erase j))) ?_
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => (paf r i).1
  have M0 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  have hT : ∀ ν ∈ D.allShort, ∑ j, blockCap D.a D.b D.s D.h (ν j) ≤
      Fintype.card J * (g * D.B ^ 2 / (2 * D.h) + ∑ i, Real.log (1 + D.h * D.a i / D.b i) / 2) := fun ν hν =>
    (Finset.sum_le_card_nsmul _ _ _ fun j _ => blockCap_short G.ha G.hb G.hc G.hh G.hs g0 hg (hν j trivial)).trans
      (by rw [nsmul_eq_mul, Finset.card_univ])
  have pu : 1 - Fintype.card J * τ ≤ D.prior.real D.allShort := by
    have h1 := probReal_add_probReal_compl (μ := D.prior) D.measurableSet_allShort
    have h2 : D.prior.real D.allShortᶜ ≤ Fintype.card J * τ := ENNReal.toReal_le_of_le_ofReal (by positivity) pr
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (γ + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have up := (klDiv_Q_le G Ω hβ loss hT (N := |Real.log δ|) (abs_nonneg _)).trans (add_le_add le_rfl cap)
  have eε : γ * Real.exp (-|Real.log δ|) ≤ ε := by
    have h1 : Real.exp (-|Real.log δ|) ≤ δ := by
      conv_rhs => rw [← Real.exp_log δ0]
      exact Real.exp_le_exp.mpr (neg_abs_le _)
    have h2 : (γ + 1) * δ = ε := by rw [hδ]; field_simp
    nlinarith
  rw [← ofReal_measureReal (μ := D.prior), ← ENNReal.ofReal_mul hα] at up
  have tot := ENNReal.ofReal_add_le.trans ((add_le_add co le_rfl).trans up)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ← ENNReal.ofReal_mul hγ,
    ← ENNReal.ofReal_add hβ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at tot
  have tot' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp tot
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at tot'
  have hκ : (0 : ℝ) ≤ D.h / (1 + D.h) := by positivity
  have jt : (0 : ℝ) ≤ Fintype.card J * τ := by positivity
  rw [slack]
  nlinarith [mul_le_mul_of_nonneg_left s2 hκ, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 M0) hκ,
    mul_le_mul_of_nonneg_left pu hα, mul_le_mul_of_nonneg_right hα1 jt]

end LowerBounds.Squares.Data

end
