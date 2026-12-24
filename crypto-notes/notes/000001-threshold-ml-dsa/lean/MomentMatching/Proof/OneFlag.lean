import MomentMatching.Proof.Conditional
import MomentMatching.Proof.Pointwise
import MomentMatching.Proof.Tails
/-! # One flag -/

section
open scoped ENNReal BigOperators
namespace MomentMatching.Proof

theorem coin_apply_true {x : ℝ} (hx1 : x ≤ 1) : coin (ENNReal.ofReal x) true = ENNReal.ofReal x := by
  simp [coin, PMF.ofFintype_apply, min_eq_left (ENNReal.ofReal_le_one.2 hx1)]

theorem coin_apply_false {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    coin (ENNReal.ofReal x) false = ENNReal.ofReal (1 - x) := by
  simp [coin, PMF.ofFintype_apply, min_eq_left (ENNReal.ofReal_le_one.2 hx1),
    ENNReal.ofReal_sub _ hx0]

theorem rpow_pair {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hα : 0 ≤ α) :
    ENNReal.ofReal a ^ α * ENNReal.ofReal b ^ (1 - α) = ENNReal.ofReal (b * (a / b) ^ α) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha hα, ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow ha hb.le, Real.rpow_sub hb, Real.rpow_one]
  field_simp

theorem coin_SR_le {p p' α D ε : ℝ} (hα : 2 ≤ α) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ p') (hq1 : p' ≤ 1)
    (hy0 : 0 ≤ D + 3 * ε) (hy : |p' / p - 1| ≤ D + 3 * ε) :
    SR α (coin (ENNReal.ofReal p')) (coin (ENNReal.ofReal p)) ≤ 1 + ENNReal.ofReal (fF α (1 / p) D ε) := by
  have hα0 : (0 : ℝ) ≤ α := by linarith
  unfold SR
  rw [tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_bool, coin_apply_true hq1,
    coin_apply_true hp1.le, coin_apply_false hq0 hq1, coin_apply_false hp0.le hp1.le,
    rpow_pair hq0 hp0 hα0, rpow_pair (by linarith) (by linarith) hα0,
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))]
  set y := D + 3 * ε
  set x1 := p' / p - 1 with hx1
  have hq : 1 - p > 0 := by linarith
  have hx0 : (1 - p') / (1 - p) - 1 = -(p * x1) / (1 - p) := by
    rw [hx1]; field_simp; ring
  set y' := y * max 1 (1 / (1 / p - 1))
  have hM : 1 / p - 1 = (1 - p) / p := by field_simp
  have hmax1 : y ≤ y' := le_mul_of_one_le_right hy0 (le_max_left _ _)
  have hmax2 : y * (p / (1 - p)) ≤ y' := by
    refine mul_le_mul_of_nonneg_left ?_ hy0
    rw [hM, one_div_div]; exact le_max_right _ _
  have hab1 : |x1| ≤ y := hy
  have hab0 : |(-(p * x1)) / (1 - p)| ≤ y * (p / (1 - p)) := by
    have e : |(-(p * x1)) / (1 - p)| = |x1| * (p / (1 - p)) := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hp0, abs_of_pos hq]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hab1 (by positivity)
  have hP1 := psiT_holds α x1 hα (by have h := div_nonneg hq0 hp0.le; rw [hx1]; linarith)
  have hP0 := psiT_holds α ((-(p * x1)) / (1 - p)) hα (by
    rw [← hx0]; have : 0 ≤ (1 - p') / (1 - p) := div_nonneg (by linarith) hq.le; linarith)
  have e1 : (1 + x1) = p' / p := by rw [hx1]; ring
  have e0 : (1 + (-(p * x1)) / (1 - p)) = (1 - p') / (1 - p) := by rw [← hx0]; ring
  rw [e1] at hP1
  rw [e0] at hP0
  unfold Renyi.Psi at hP1 hP0
  have hexp1 : Real.exp (α * max x1 0) ≤ Real.exp (α * y') := by
    gcongr; exact (max_le (le_abs_self _ |>.trans hab1) hy0).trans hmax1
  have hexp0 : Real.exp (α * max ((-(p * x1)) / (1 - p)) 0) ≤ Real.exp (α * y') := by
    gcongr; exact (max_le (le_abs_self _ |>.trans hab0) (by positivity)).trans hmax2
  have hE : 0 ≤ Real.exp (α * y') := (Real.exp_pos _).le
  have hsq1 : x1 ^ 2 ≤ y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab1 2
  have key : p * (p' / p) ^ α + (1 - p) * ((1 - p') / (1 - p)) ^ α ≤
      1 + α ^ 2 / 2 * Real.exp (α * y') * (p * y ^ 2 / (1 - p)) := by
    have hlin : p * (p' / p) + (1 - p) * ((1 - p') / (1 - p)) = 1 := by field_simp; ring
    have h1 : (p' / p) ^ α ≤ 1 + α * (p' / p - 1) + α ^ 2 / 2 * x1 ^ 2 * Real.exp (α * y') := by
      nlinarith [mul_le_mul_of_nonneg_left hexp1 (by positivity : (0:ℝ) ≤ α ^ 2 / 2 * x1 ^ 2)]
    have h0 : ((1 - p') / (1 - p)) ^ α ≤ 1 + α * ((1 - p') / (1 - p) - 1) +
        α ^ 2 / 2 * ((-(p * x1)) / (1 - p)) ^ 2 * Real.exp (α * y') := by
      nlinarith [mul_le_mul_of_nonneg_left hexp0 (by positivity : (0:ℝ) ≤ α ^ 2 / 2 * ((-(p * x1)) / (1 - p)) ^ 2)]
    have hsum : p * (α ^ 2 / 2 * x1 ^ 2 * Real.exp (α * y')) +
        (1 - p) * (α ^ 2 / 2 * ((-(p * x1)) / (1 - p)) ^ 2 * Real.exp (α * y')) =
        α ^ 2 / 2 * Real.exp (α * y') * (p * x1 ^ 2 / (1 - p)) := by field_simp; ring
    have hmono : α ^ 2 / 2 * Real.exp (α * y') * (p * x1 ^ 2 / (1 - p)) ≤
        α ^ 2 / 2 * Real.exp (α * y') * (p * y ^ 2 / (1 - p)) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h0 hq.le]
  have hF : α ^ 2 / 2 * Real.exp (α * y') * (p * y ^ 2 / (1 - p)) = fF α (1 / p) D ε := by
    have hy'e : y' = y * max 1 (p / (1 - p)) := by simp only [y', hM, one_div_div]
    rw [hy'e]
    unfold fF
    rw [hM, one_div_div]
    field_simp
    rw [show y = D + 3 * ε from rfl]
    ring_nf
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by rw [← hF]; positivity)]
  exact ENNReal.ofReal_le_ofReal (by rw [← hF]; exact key)

end MomentMatching.Proof
end

section
set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_kS (σ v : ι → ℝ) (B : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (kS σ v B g) := by
  unfold kS
  have : Measurable fun q : (ι → ℝ) × ℝ => g (score σ v B q.1 q.2) := hg.comp (by unfold score ipS; fun_prop)
  exact this.lintegral_prod_right'

theorem fS_int {σ v : ι → ℝ} {B : ℝ} (hσ : ∀ k, 0 < σ k) (hB : 0 < B) (hb : nsq σ v < B ^ 2)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, fS σ v B g x = ∫⁻ θ, g θ ∂γ1 := by
  have hNm : Measurable fun x : ι → ℝ => ENNReal.ofReal (Discrete.Nd σ x) :=
    ENNReal.measurable_ofReal.comp (by unfold Discrete.Nd rho nsq; fun_prop)
  have h1 := lintegral_withDensity_eq_lintegral_mul (volume : Measure (ι → ℝ)) hNm (measurable_kS σ v B hg)
  simp only [Pi.mul_apply] at h1
  unfold fS
  rw [← h1, withDensity_Nd hσ, lintegral_map (measurable_kS σ v B hg) (by fun_prop)]
  unfold kS
  simp_rw [score_eq σ v hB.ne']
  have e : ∀ z : ι → ℝ, ipS σ (fun k => σ k * z k) v / B = ∑ k, aOf σ v B k * z k := by
    intro z
    unfold ipS aOf
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hσ k; field_simp
  simp_rw [e]
  have hbt : ∑ k, aOf σ v B k ^ 2 + tS σ v B ^ 2 = 1 := by
    rw [sum_aOf_sq σ v hB.ne', tS, div_pow, Real.sq_sqrt (by linarith)]
    field_simp; ring
  have hm : Measurable fun q : (ι → ℝ) × ℝ => ∑ k, aOf σ v B k * q.1 k + tS σ v B * q.2 := by fun_prop
  rw [← lintegral_prod (fun q : (ι → ℝ) × ℝ => g (∑ k, aOf σ v B k * q.1 k + tS σ v B * q.2))
    (hg.comp hm).aemeasurable, ← lintegral_map hg hm, dist_bt (aOf σ v B) hbt]

theorem lint_R {B p : ℝ} (hp : 0 < p) {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ u, ENNReal.ofReal (Rf B p f u) ∂γ1 = ENNReal.ofReal (1 / p) * ∫⁻ u, ENNReal.ofReal (f u) ∂γ1 := by
  have hRm : Measurable fun u => ENNReal.ofReal (Rf B p f u) :=
    ENNReal.measurable_ofReal.comp (by unfold Rf; fun_prop)
  rw [lintegral_γ1 hRm, lintegral_γ1 (g := fun u => ENNReal.ofReal (f u)) (ENNReal.measurable_ofReal.comp hf),
    ← lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (gaussianPDFReal 0 1 u) * ENNReal.ofReal (f u)) B,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have h1 : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg _ _ _
  have h2 : 0 ≤ gaussianPDFReal 0 1 (u - B) := gaussianPDFReal_nonneg _ _ _
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold Rf
  rw [gpdf01, gpdf01]
  have e : Real.exp (-u ^ 2 / 2) * Real.exp (B * u - B ^ 2 / 2) = Real.exp (-(u - B) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e]; ring

theorem integrable_bdd {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f γ1 :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)

theorem integral_R {B p : ℝ} (hp : 0 < p) {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (Rf B p f) γ1 ∧ ∫ u, Rf B p f u ∂γ1 = (∫ u, f u ∂γ1) / p := by
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hb x).1
  have hRm : Measurable (Rf B p f) := by unfold Rf; fun_prop
  have hR0 : ∀ u, 0 ≤ Rf B p f u := fun u => Rf_nonnegS hp hf0 u
  have hfi := integrable_bdd hf hb
  have hL := lint_R (B := B) hp hf hf0
  have hfin : ∫⁻ u, ENNReal.ofReal (f u) ∂γ1 ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)]; exact ENNReal.ofReal_ne_top
  have hRi : Integrable (Rf B p f) γ1 := by
    refine ⟨hRm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hR0), hL]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin)
  refine ⟨hRi, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hRi (Filter.Eventually.of_forall hR0)
  have h2 := ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)
  rw [← h1, ← h2, ← ENNReal.ofReal_mul (one_div_nonneg.2 hp.le)] at hL
  rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hR0)
    (mul_nonneg (one_div_nonneg.2 hp.le) (integral_nonneg hf0))] at hL
  rw [hL]; ring

theorem D0_eq (B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) (hη : 0 ≤ η) (hp : 0 < pr ψ.ψ) :
    D0 B ψ E = ((∫ u, E.ψp u ∂γ1) - ∫ u, E.ψm u ∂γ1) / pr ψ.ψ := by
  have hp' := integral_R (B := B) hp E.mp fun x => ⟨(E.bd x).1.trans (E.le x x (by simpa using hη)).1 |>.trans
    (E.le x x (by simpa using hη)).2, (E.bd x).2⟩
  have hm' := integral_R (B := B) hp E.mm fun x => ⟨(E.bd x).1,
    ((E.le x x (by simpa using hη)).1.trans (E.le x x (by simpa using hη)).2).trans (E.bd x).2⟩
  unfold D0
  rw [integral_sub hp'.1 hm'.1, hp'.2, hm'.2]
  ring

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem condDG_sum {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ}
    (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (w : G) (H : (ι → ℤ) → ℝ≥0∞) :
    ∑' r, cond (DG σ 0) (fun r => Ab r = w) r * H r =
      (∑' r : ι → ℤ, if Ab r = w then ENNReal.ofReal (Discrete.Nd σ fun k => r k) * H r else 0) *
        (∑' r : ι → ℤ, if Ab r = w then ENNReal.ofReal (Discrete.Nd σ fun k => r k) else 0)⁻¹ := by
  set K := ∏ i, (σ i * √(2 * Real.pi))⁻¹ with hK
  have hK0 : 0 < K := Finset.prod_pos fun i _ => by have := hσ i; have := Real.pi_pos; positivity
  set f : (ι → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (rho σ fun i => (z i : ℝ) - (0 : ι → ℝ) i)
  have hNf : ∀ z : ι → ℤ, ENNReal.ofReal (Discrete.Nd σ fun k => z k) = ENNReal.ofReal K * f z := by
    intro z
    rw [Nd_exp, ENNReal.ofReal_mul hK0.le]
    simp [f, rho]
  have hW0 := Tilt.W_pos hσ 0
  have hWt := Tilt.W_ne_top hσ 0
  have hcond : cond (DG σ 0) (fun r => Ab r = w) = wP fun z => if Ab z = w then ENNReal.ofReal (Discrete.Nd σ fun k => z k) else 0 := by
    have h1 : DG σ 0 = wP f := rfl
    rw [h1, Discrete.cond_wP hW0 hWt]
    have h2 : (fun z => if Ab z = w then ENNReal.ofReal (Discrete.Nd σ fun k => z k) else 0) =
        fun z => ENNReal.ofReal K * (if Ab z = w then f z else 0) := by
      funext z; split_ifs <;> simp [hNf]
    rw [h2, Discrete.wP_smul (ENNReal.ofReal_pos.2 hK0).ne' ENNReal.ofReal_ne_top]
  obtain ⟨z0, hz0⟩ := hA w
  have hS0 : ∑' z, (if Ab z = w then ENNReal.ofReal (Discrete.Nd σ fun k => z k) else 0) ≠ 0 := by
    intro h
    have := (ENNReal.tsum_eq_zero.1 h) z0
    simp only [hz0, if_true, ENNReal.ofReal_eq_zero] at this
    have : 0 < Discrete.Nd σ fun k => (z0 k : ℝ) := by rw [Nd_exp]; exact mul_pos hK0 (Real.exp_pos _)
    linarith
  have hSt : ∑' z, (if Ab z = w then ENNReal.ofReal (Discrete.Nd σ fun k => z k) else 0) ≠ ⊤ := by
    have : ∑' z, (if Ab z = w then ENNReal.ofReal (Discrete.Nd σ fun k => z k) else 0) ≤
        ENNReal.ofReal K * Tilt.W σ 0 := by
      rw [Tilt.W, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun z => ?_
      split_ifs
      · rw [hNf]
      · exact bot_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt) this
  rw [hcond]
  simp only [Discrete.wP_apply hS0 hSt]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun z => ?_
  split_ifs <;> ring

theorem kS_one (σ v : ι → ℝ) (B : ℝ) (x : ι → ℝ) : kS σ v B (fun _ => 1) x = 1 := by
  simp [kS]

theorem fS_one (σ v : ι → ℝ) (B : ℝ) (x : ι → ℝ) : fS σ v B (fun _ => 1) x = ENNReal.ofReal (Discrete.Nd σ x) := by
  simp [fS, kS_one]

end

theorem oneFlag_holds : OneFlagForm := by
  intro ι G _ _ _ _ Ab σ v ϖ ε B η α ψ E θ' w hA hσ hϖ hϖ1 hε0 hε1 hg hB hα hp0 hp1 hD0 hv hN
  set p := pr ψ.ψ with hpd
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hN.2 0 0)
  have hb : nsq σ v < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  have hε : ε < 1 := by linarith
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hG' : (0 : ℝ) < Fintype.card G := by exact_mod_cast hG
  set A := ENNReal.ofReal ((1 - ε) / Fintype.card G) with hAd
  set Bc := ENNReal.ofReal ((1 + ε) / Fintype.card G) with hBd
  have hA0 : A ≠ 0 := by rw [hAd]; exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG')).ne'
  have hB0 : Bc ≠ 0 := by rw [hBd]; exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG')).ne'
  have hr := e1_ratio hG hε hε0
  have hψ01 : ∀ x, 0 ≤ ψ.ψ x ∧ ψ.ψ x ≤ 1 := ψ.mem
  have hpm : ∀ x, 0 ≤ E.ψp x ∧ E.ψp x ≤ 1 := fun x =>
    ⟨(hψ01 x).1.trans (E.le x x (by simpa using hη)).2, (E.bd x).2⟩
  have hmm : ∀ x, 0 ≤ E.ψm x ∧ E.ψm x ≤ 1 := fun x =>
    ⟨(E.bd x).1, (E.le x x (by simpa using hη)).1.trans (hψ01 x).2⟩
  have hacc : ∀ r : ι → ℤ, kS σ v B (fun θ => ENNReal.ofReal (E.ψm θ)) (fun k => r k) ≤ ENNReal.ofReal (acc ψ θ' r) ∧
      ENNReal.ofReal (acc ψ θ' r) ≤ kS σ v B (fun θ => ENNReal.ofReal (E.ψp θ)) (fun k => r k) := by
    intro r
    have hm : Measurable fun ξ => ψ.ψ (θ' r ξ) := ψ.meas.comp (hN.1 r)
    have hi : Integrable (fun ξ => ψ.ψ (θ' r ξ)) γ1 := integrable_bdd hm fun ξ => hψ01 _
    unfold acc kS
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ξ => (hψ01 _).1)]
    have hw : ∀ ξ, |score σ v B (fun k => (r k : ℝ)) ξ - θ' r ξ| ≤ η := fun ξ => by
      rw [abs_sub_comm]; exact hN.2 r ξ
    constructor
    · exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (E.le _ _ (hw ξ)).1
    · exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (E.le _ _ (hw ξ)).2
  have hsh := fun (g : ℝ → ℝ≥0∞) (hgm : Measurable g) => one_shape hA hσ hϖ hε0 hg hB hv hgm w
  have hpI := fS_int hσ hB hb (g := fun θ => ENNReal.ofReal (E.ψp θ)) (ENNReal.measurable_ofReal.comp E.mp)
  have hmI := fS_int hσ hB hb (g := fun θ => ENNReal.ofReal (E.ψm θ)) (ENNReal.measurable_ofReal.comp E.mm)
  have h1I := fS_int hσ hB hb (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1I
  have hsp := hsh (fun θ => ENNReal.ofReal (E.ψp θ)) (ENNReal.measurable_ofReal.comp E.mp)
  have hsm := hsh (fun θ => ENNReal.ofReal (E.ψm θ)) (ENNReal.measurable_ofReal.comp E.mm)
  have hs1 := hsh (fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [fS_one] at hs1 h1I
  rw [h1I, mul_one, mul_one] at hs1
  rw [hpI] at hsp
  rw [hmI] at hsm
  set D := ∑' r : ι → ℤ, if Ab r = w then ENNReal.ofReal (Discrete.Nd σ fun k => r k) else 0
  set N := ∑' r : ι → ℤ, if Ab r = w then ENNReal.ofReal (Discrete.Nd σ fun k => r k) * ENNReal.ofReal (acc ψ θ' r) else 0
  have hNup : N ≤ ∑' z : ι → ℤ, if Ab z = w then fS σ v B (fun θ => ENNReal.ofReal (E.ψp θ)) (fun i => z i) else 0 :=
    ENNReal.tsum_le_tsum fun r => by
      split_ifs
      · exact mul_le_mul' le_rfl (hacc r).2
      · exact le_rfl
  have hNlo : (∑' z : ι → ℤ, if Ab z = w then fS σ v B (fun θ => ENNReal.ofReal (E.ψm θ)) (fun i => z i) else 0) ≤ N :=
    ENNReal.tsum_le_tsum fun r => by
      split_ifs
      · exact mul_le_mul' le_rfl (hacc r).1
      · exact le_rfl
  have hP := condDG_sum (σ := σ) hA hσ w (fun r => ENNReal.ofReal (acc ψ θ' r))
  set P' := ∑' r, cond (DG σ 0) (fun r => Ab r = w) r * ENNReal.ofReal (acc ψ θ' r) with hP'd
  have hP1 : P' ≤ 1 := by
    calc P' ≤ ∑' r, cond (DG σ 0) (fun r => Ab r = w) r * 1 := ENNReal.tsum_le_tsum fun r =>
          mul_le_mul' le_rfl (ENNReal.ofReal_le_one.2 (by
            unfold acc
            calc ∫ ξ, ψ.ψ (θ' r ξ) ∂γ1 ≤ ∫ _ξ, (1 : ℝ) ∂γ1 :=
                  integral_mono (integrable_bdd (ψ.meas.comp (hN.1 r)) fun ξ => hψ01 _)
                    (integrable_const _) fun ξ => (hψ01 _).2
              _ = 1 := by simp))
      _ = 1 := by simp
  have hPt : P' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  have hup : P' ≤ ENNReal.ofReal (e1r ε) * ENNReal.ofReal (∫ u, E.ψp u ∂γ1) := by
    rw [hP, ← hr.1]
    have := ratio_le (x := N) (y := D) (a := A) (b := Bc) (I := 1) (E := ENNReal.ofReal (∫ u, E.ψp u ∂γ1)) hA0 one_ne_zero
      ENNReal.one_ne_top ENNReal.ofReal_ne_top (by
        rw [one_mul, ofReal_integral_eq_lintegral_ofReal (integrable_bdd E.mp hpm)
          (Filter.Eventually.of_forall fun x => (hpm x).1)]
        exact hNup.trans hsp.2) (by rw [mul_one]; exact hs1.1)
    exact this
  have hlo : ENNReal.ofReal (1 / e1r ε) * ENNReal.ofReal (∫ u, E.ψm u ∂γ1) ≤ P' := by
    rw [hP, ← hr.2]
    exact ratio_ge (x := N) (y := D) (a := A) (b := Bc) (I := 1) hB0 ENNReal.ofReal_ne_top one_ne_zero ENNReal.one_ne_top (by
        rw [one_mul, ofReal_integral_eq_lintegral_ofReal (integrable_bdd E.mm hmm)
          (Filter.Eventually.of_forall fun x => (hmm x).1)]
        exact hsm.1.trans hNlo) (by rw [mul_one]; exact hs1.2)
  set q := P'.toReal with hqd
  have hPq : P' = ENNReal.ofReal q := (ENNReal.ofReal_toReal hPt).symm
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hP1; simpa using this
  have he1 : 0 < e1r ε := div_pos (by linarith) (by linarith)
  have hIp : 0 ≤ ∫ u, E.ψp u ∂γ1 := integral_nonneg fun x => (hpm x).1
  have hIm : 0 ≤ ∫ u, E.ψm u ∂γ1 := integral_nonneg fun x => (hmm x).1
  have hq_up : q ≤ e1r ε * ∫ u, E.ψp u ∂γ1 := by
    rw [hPq, ← ENNReal.ofReal_mul he1.le] at hup
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hup
  have hq_lo : (1 / e1r ε) * ∫ u, E.ψm u ∂γ1 ≤ q := by
    rw [hPq, ← ENNReal.ofReal_mul (by positivity)] at hlo
    exact (ENNReal.ofReal_le_ofReal_iff hq0).1 hlo
  have hpi := integrable_bdd ψ.meas hψ01
  have hIpp : p ≤ ∫ u, E.ψp u ∂γ1 := integral_mono hpi (integrable_bdd E.mp hpm)
    fun x => (E.le x x (by simpa using hη)).2
  have hImp : ∫ u, E.ψm u ∂γ1 ≤ p := integral_mono (integrable_bdd E.mm hmm) hpi
    fun x => (E.le x x (by simpa using hη)).1
  have hD := D0_eq B ψ E hη hp0
  set D0v := D0 B ψ E
  have hDv : D0v * p = (∫ u, E.ψp u ∂γ1) - ∫ u, E.ψm u ∂γ1 := by
    rw [hD]; exact div_mul_cancel₀ _ hp0.ne'
  have hDp : ∫ u, E.ψp u ∂γ1 = p * (1 + D0v) - (p - ∫ u, E.ψm u ∂γ1) := by
    have : p * (1 + D0v) - (p - ∫ u, E.ψm u ∂γ1) = D0v * p + ∫ u, E.ψm u ∂γ1 := by ring
    rw [this, hDv]; ring
  have hD0nn : 0 ≤ D0v := by
    by_contra h
    push Not at h
    nlinarith
  have hy : |q / p - 1| ≤ D0v + 3 * ε := by
    have e1d : e1r ε = (1 + ε) / (1 - ε) := rfl
    have h1ε : 0 < 1 - ε := by linarith
    rw [abs_le]
    constructor
    ·
      have hmlo : p * (1 - D0v) ≤ ∫ u, E.ψm u ∂γ1 := by
        have : p * (1 - D0v) = p - D0v * p := by ring
        rw [this, hDv]; linarith
      have : (1 / e1r ε) * (p * (1 - D0v)) ≤ q := le_trans (by gcongr) hq_lo
      rw [e1d, one_div_div] at this
      rw [le_sub_iff_add_le, le_div_iff₀ hp0]
      have key : (1 - ε) / (1 + ε) * (p * (1 - D0v)) ≥ (-(D0v + 3 * ε) + 1) * p := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg hD0nn hε0, mul_nonneg hε0 hε0, mul_nonneg hp0.le hε0,
          mul_nonneg (mul_nonneg hp0.le hD0nn) hε0, mul_nonneg (mul_nonneg hp0.le hε0) hε0]
      linarith
    ·
      have hpup : ∫ u, E.ψp u ∂γ1 ≤ p * (1 + D0v) := by rw [hDp]; linarith
      have : q ≤ e1r ε * (p * (1 + D0v)) := le_trans hq_up (by gcongr)
      rw [e1d] at this
      rw [sub_le_iff_le_add, div_le_iff₀ hp0]
      have key : (1 + ε) / (1 - ε) * (p * (1 + D0v)) ≤ (D0v + 3 * ε + 1) * p := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1ε]
        have hD04 : D0v ≤ 0.4 := hD0
        nlinarith [mul_nonneg (mul_nonneg hp0.le hε0) (by linarith : (0:ℝ) ≤ 1 - 2 * D0v - 3 * ε)]
      linarith
  rw [hPq]
  exact coin_SR_le hα hp0 hp1 hq0 hq1 (by positivity) hy

end MomentMatching.Proof
end
