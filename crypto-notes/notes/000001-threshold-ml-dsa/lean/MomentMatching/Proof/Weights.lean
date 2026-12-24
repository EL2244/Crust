import MomentMatching.Proof.Conditional
import MomentMatching.Proof.Coupling
/-! # Normalisations and the weight of the masked sum -/

set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof

theorem cm_lint {B p : ℝ} (hp : 0 < p) {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x) :
    ∫⁻ u, ENNReal.ofReal (Rf B p g u) ∂γ1 = ENNReal.ofReal (1 / p) * ∫⁻ u, ENNReal.ofReal (g u) ∂γ1 := by
  have hm1 : Measurable fun u => ENNReal.ofReal (Rf B p g u) :=
    ENNReal.measurable_ofReal.comp (measurable_Rf B p hgm)
  have hm2 : Measurable fun u => ENNReal.ofReal (g u) := ENNReal.measurable_ofReal.comp hgm
  rw [lintegral_γ1 hm1, lintegral_γ1 hm2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (1 / p) *
      (ENNReal.ofReal (gaussianPDFReal 0 1 u) * ENNReal.ofReal (g u))) B]
  refine lintegral_congr fun u => ?_
  simp only [sub_sub_cancel, Rf]
  have h1 : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg _ _ _
  have h2 : 0 ≤ gaussianPDFReal 0 1 (u - B) := gaussianPDFReal_nonneg _ _ _
  have h3 : 0 ≤ 1 / p := by positivity
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h3]
  congr 1
  rw [gpdf01, gpdf01]
  have e : Real.exp (-u ^ 2 / 2) * Real.exp (B * u - B ^ 2 / 2) = Real.exp (-(u - B) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e]
  field_simp

theorem integrable_of01 {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : Integrable g γ1 := by
  refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg x).1]; exact (hg x).2

theorem integrable_Rf {B p : ℝ} (hp : 0 < p) {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Integrable (Rf B p g) γ1 := by
  refine ⟨(measurable_Rf B p hgm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (Rf_nonnegS hp fun x => (hg x).1)),
    cm_lint hp hgm fun x => (hg x).1]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono fun u => ?_)
    (by simp : ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂γ1 < ⊤))
  exact ENNReal.ofReal_le_one.2 (hg u).2

theorem cm_int {B p : ℝ} (hp : 0 < p) {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∫ u, Rf B p g u ∂γ1 = (∫ u, g u ∂γ1) / p := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_Rf (B := B) hp hgm hg)
    (Filter.Eventually.of_forall (Rf_nonnegS hp fun x => (hg x).1))
  have h2 := ofReal_integral_eq_lintegral_ofReal (integrable_of01 hgm hg)
    (Filter.Eventually.of_forall fun x => (hg x).1)
  rw [cm_lint hp hgm fun x => (hg x).1, ← h2, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 : 0 ≤ ∫ u, Rf B p g u ∂γ1 := integral_nonneg (Rf_nonnegS hp fun x => (hg x).1)
  have h4 : 0 ≤ ∫ u, g u ∂γ1 := integral_nonneg fun x => (hg x).1
  rw [ENNReal.ofReal_eq_ofReal_iff h3 (by positivity)] at h1
  rw [h1]; ring

theorem env_le {ψ : Rule} {η : ℝ} (E : Env ψ.ψ η) (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ E.ψm x ∧ E.ψm x ≤ ψ.ψ x ∧ ψ.ψ x ≤ E.ψp x ∧ E.ψp x ≤ 1 := by
  have h := E.le x x (by simpa using hη)
  exact ⟨(E.bd x).1, h.1, h.2, (E.bd x).2⟩

theorem D0_bounds (B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) (hη : 0 ≤ η) (hp : 0 < pr ψ.ψ) :
    pr ψ.ψ * (1 - D0 B ψ E) ≤ ∫ u, E.ψm u ∂γ1 ∧ ∫ u, E.ψp u ∂γ1 ≤ pr ψ.ψ * (1 + D0 B ψ E) := by
  have hp1 : ∀ x, 0 ≤ E.ψp x ∧ E.ψp x ≤ 1 := fun x =>
    ⟨((env_le E hη x).1.trans (env_le E hη x).2.1).trans (env_le E hη x).2.2.1, (env_le E hη x).2.2.2⟩
  have hm1 : ∀ x, 0 ≤ E.ψm x ∧ E.ψm x ≤ 1 := fun x =>
    ⟨(env_le E hη x).1, (((env_le E hη x).2.1.trans (env_le E hη x).2.2.1)).trans (env_le E hη x).2.2.2⟩
  have hpsi : ∀ x, 0 ≤ ψ.ψ x ∧ ψ.ψ x ≤ 1 := ψ.mem
  have hD : D0 B ψ E = ((∫ u, E.ψp u ∂γ1) - ∫ u, E.ψm u ∂γ1) / pr ψ.ψ := by
    unfold D0
    rw [integral_sub (integrable_Rf hp E.mp hp1) (integrable_Rf hp E.mm hm1), cm_int hp E.mp hp1,
      cm_int hp E.mm hm1]
    ring
  have hmp : ∫ u, E.ψm u ∂γ1 ≤ pr ψ.ψ :=
    integral_mono (integrable_of01 E.mm hm1) (integrable_of01 ψ.meas hpsi) fun x => (env_le E hη x).2.1
  have hpp : pr ψ.ψ ≤ ∫ u, E.ψp u ∂γ1 :=
    integral_mono (integrable_of01 ψ.meas hpsi) (integrable_of01 E.mp hp1) fun x => (env_le E hη x).2.2.1
  rw [hD]
  constructor
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']; linarith
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne']; linarith

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lintegral_unit {G : ℝ → ℝ≥0∞} (hG : Measurable G) : ∫⁻ ξ, G (ξ ()) ∂(Hermite.γ Unit) = ∫⁻ t, G t ∂γ1 :=
  (measurePreserving_eval (fun _ : Unit => γ1) ()).lintegral_comp hG

theorem Fg_unit (a : ι → ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (Y : ι → ℝ) :
    Fg (fun _ : Unit => a) (fun u => g (u ())) Y = ∫⁻ t, g ((∑ k, a k * Y k) + √(1 - ∑ k, a k ^ 2) * t) ∂γ1 := by
  have hu : ∀ (x : Unit → ι → ℝ) (ξ : Unit → ℝ), uOf (fun _ : Unit => a) Y x ξ () =
      (∑ k, a k * Y k) + √(1 - ∑ k, a k ^ 2) * ξ () := by
    intro x ξ
    simp [uOf]
  unfold Fg cpl
  simp only [hu]
  have hm : Measurable fun t : ℝ => g ((∑ k, a k * Y k) + √(1 - ∑ k, a k ^ 2) * t) := hg.comp (by fun_prop)
  rw [lintegral_prod (fun q : (Unit → ι → ℝ) × (Unit → ℝ) => g ((∑ k, a k * Y k) + √(1 - ∑ k, a k ^ 2) * q.2 ()))
    (hm.comp ((measurable_pi_apply ()).comp measurable_snd)).aemeasurable]
  simp only [lintegral_unit hm, lintegral_const, measure_univ, mul_one]

theorem measurable_kSS (σ v : ι → ℝ) (B : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (kS σ v B g) := by
  unfold kS
  exact Measurable.lintegral_prod_right' (f := fun q : (ι → ℝ) × ℝ => g (score σ v B q.1 q.2))
    (hg.comp (by unfold score ipS; fun_prop))

theorem measurable_fS (σ v : ι → ℝ) (B : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (fS σ v B g) :=
  (measurable_Nd σ).mul (measurable_kSS σ v B hg)

theorem fS_intS {σ v : ι → ℝ} (hσ : ∀ k, 0 < σ k) {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, fS σ v B g x = ∫⁻ t, g t ∂γ1 := by
  unfold fS
  have e0 := lintegral_withDensity_eq_lintegral_mul (volume : Measure (ι → ℝ)) (measurable_Nd σ)
    (measurable_kSS σ v B hg)
  simp only [Pi.mul_apply] at e0
  rw [← e0, withDensity_Nd hσ, lintegral_map (measurable_kSS σ v B hg) (by fun_prop)]
  have hk : ∀ z : ι → ℝ, kS σ v B g (fun k => σ k * z k) =
      Fg (fun _ : Unit => aOf σ v B) (fun u => g (u ())) z := by
    intro z
    rw [Fg_unit _ hg, ← tS_eq_sqrt hB hb]
    unfold kS
    refine lintegral_congr fun ξ => ?_
    congr 1
    rw [score_eq σ v hB.ne']
    congr 1
    unfold ipS aOf
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hσ k
    field_simp
  simp only [hk]
  have hm := marg_holds ι Unit (fun _ => aOf σ v B) (fun u => g (u ())) inferInstance
    (fun _ => by rw [sum_aOf_sq σ v hB.ne']; exact (div_le_one (by positivity)).2 hb.le)
    (hg.comp (measurable_pi_apply ()))
  rw [hm, lintegral_unit hg]

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Kd (σ : ι → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (∏ k, (σ k * √(2 * Real.pi))⁻¹))⁻¹ * (Tilt.W σ 0)⁻¹

theorem Cn_pos' {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : 0 < ∏ k, (σ k * √(2 * Real.pi))⁻¹ :=
  Finset.prod_pos fun k _ => by have := hσ k; have := Real.pi_pos; positivity

theorem Kd_ne_zero {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : Kd σ ≠ 0 := by
  unfold Kd
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_zero.2 (Tilt.W_ne_top hσ 0))

theorem Kd_ne_top {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : Kd σ ≠ ⊤ := by
  unfold Kd
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simpa using Cn_pos' hσ))
    (ENNReal.inv_ne_top.2 (Tilt.W_pos hσ 0))

theorem DG_eq {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (z : ι → ℤ) :
    DG σ 0 z = ENNReal.ofReal (Discrete.Nd σ (cv z)) * Kd σ := by
  have hW0 := Tilt.W_pos hσ 0
  have hWt := Tilt.W_ne_top hσ 0
  have hC := Cn_pos' hσ
  have e : DG σ 0 = wP fun z : ι → ℤ => ENNReal.ofReal (rho σ fun i => (z i : ℝ) - (0 : ι → ℝ) i) := rfl
  rw [e, Discrete.wP_apply hW0 hWt]
  have hr : ENNReal.ofReal (rho σ fun i => (z i : ℝ) - (0 : ι → ℝ) i) =
      ENNReal.ofReal (Discrete.Nd σ (cv z)) * (ENNReal.ofReal (∏ k, (σ k * √(2 * Real.pi))⁻¹))⁻¹ := by
    rw [show Discrete.Nd σ (cv z) = (∏ k, (σ k * √(2 * Real.pi))⁻¹) * rho σ (cv z) from rfl,
      ENNReal.ofReal_mul hC.le, mul_comm (ENNReal.ofReal _), mul_assoc,
      ENNReal.mul_inv_cancel (by simpa using hC) ENNReal.ofReal_ne_top, mul_one]
    congr 2; funext i; simp [cv]
  rw [hr, Kd, mul_assoc]
  rfl

theorem acc_bounds {σ v : ι → ℝ} {B η : ℝ} {ψ : Rule} (E : Env ψ.ψ η) {θ' : (ι → ℤ) → ℝ → ℝ}
    (hN : NearS σ v B η θ') (z : ι → ℤ) :
    kS σ v B (fun t => ENNReal.ofReal (E.ψm t)) (cv z) ≤ ENNReal.ofReal (acc ψ θ' z) ∧
      ENNReal.ofReal (acc ψ θ' z) ≤ kS σ v B (fun t => ENNReal.ofReal (E.ψp t)) (cv z) := by
  have hint : Integrable (fun ξ => ψ.ψ (θ' z ξ)) γ1 :=
    Integrable.of_bound (ψ.meas.comp (hN.1 z)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ψ.mem _).1]; exact (ψ.mem _).2)
  have he : ENNReal.ofReal (acc ψ θ' z) = ∫⁻ ξ, ENNReal.ofReal (ψ.ψ (θ' z ξ)) ∂γ1 :=
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ξ => (ψ.mem _).1)
  rw [he]
  have hle : ∀ ξ, E.ψm (score σ v B (cv z) ξ) ≤ ψ.ψ (θ' z ξ) ∧ ψ.ψ (θ' z ξ) ≤ E.ψp (score σ v B (cv z) ξ) := by
    intro ξ
    refine E.le _ _ ?_
    rw [abs_sub_comm]; exact hN.2 z ξ
  exact ⟨lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hle ξ).1,
    lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hle ξ).2⟩
theorem mulL {a b : ℝ≥0∞} (c : ℝ≥0∞) (h : a ≤ b) : c * a ≤ c * b := by gcongr

theorem signer_sum {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ v : ι → ℝ}
    {B ϖ ε η : ℝ} {ψ : Rule} (E : Env ψ.ψ η) {θ' : (ι → ℤ) → ℝ → ℝ} (hA : Function.Surjective Ab)
    (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hε : 0 ≤ ε) (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε)
    (hB : 0 < B) (hv : nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2) (hN : NearS σ v B η θ') (w : G) :
    Kd σ * (ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ t, ENNReal.ofReal (E.ψm t) ∂γ1) ≤
        (∑' z : ι → ℤ, if Ab z = w then DG σ 0 z * ENNReal.ofReal (acc ψ θ' z) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then DG σ 0 z * ENNReal.ofReal (acc ψ θ' z) else 0) ≤
        Kd σ * (ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ t, ENNReal.ofReal (E.ψp t) ∂γ1) := by
  have hb : nsq σ v < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  have hm := ENNReal.measurable_ofReal.comp E.mm
  have hp := ENNReal.measurable_ofReal.comp E.mp
  have o1 := one_shape hA hσ hϖ hε hg hB hv hm w
  have o2 := one_shape hA hσ hϖ hε hg hB hv hp w
  rw [fS_intS hσ hB hb hm] at o1
  rw [fS_intS hσ hB hb hp] at o2
  have e : (∑' z : ι → ℤ, if Ab z = w then DG σ 0 z * ENNReal.ofReal (acc ψ θ' z) else 0) =
      Kd σ * ∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (Discrete.Nd σ (cv z)) * ENNReal.ofReal (acc ψ θ' z) else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    split_ifs
    · rw [DG_eq hσ]; ring
    · simp
  rw [e]
  constructor
  · refine mulL _ (o1.1.trans (ENNReal.tsum_le_tsum fun z => ?_))
    split_ifs
    · exact mulL _ (acc_bounds E hN z).1
    · exact le_rfl
  · refine mulL _ ((ENNReal.tsum_le_tsum fun z => ?_).trans o2.2)
    split_ifs
    · exact mulL _ (acc_bounds E hN z).2
    · exact le_rfl

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G)

noncomputable def WPw {κ : Type} [Fintype κ] (F : κ → (ι → ℤ) → ℝ≥0∞) (w : κ → G) (Cs Z : ι → ℤ) : ℝ≥0∞ :=
  ∑' r : κ → ι → ℤ, if (∑ i, r i) + Cs = Z ∧ ∀ i, Ab (r i) = w i then ∏ i, F i (r i) else 0

theorem WPw_total {κ : Type} [Fintype κ] (F : κ → (ι → ℤ) → ℝ≥0∞) (w : κ → G) (Cs : ι → ℤ) :
    ∑' Z, WPw Ab F w Cs Z = ∏ i, ∑' x : ι → ℤ, if Ab x = w i then F i x else 0 := by
  unfold WPw
  rw [ENNReal.tsum_comm]
  have e : ∀ r : κ → ι → ℤ, (∑' Z : ι → ℤ, if (∑ i, r i) + Cs = Z ∧ ∀ i, Ab (r i) = w i then ∏ i, F i (r i) else 0) =
      ∏ i, if Ab (r i) = w i then F i (r i) else 0 := by
    intro r
    rw [tsum_eq_single ((∑ i, r i) + Cs) fun Z hZ => by simp [Ne.symm hZ]]
    by_cases h : ∀ i, Ab (r i) = w i
    · simp [h]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      rw [if_neg (by tauto), eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp only [e]
  exact Means.tsum_pi_prod κ fun i x => if Ab x = w i then F i x else 0

theorem WPw_off {κ : Type} [Fintype κ] (F : κ → (ι → ℤ) → ℝ≥0∞) (w : κ → G) (Cs Z : ι → ℤ)
    (hZ : Ab Z ≠ ∑ i, w i + Ab Cs) : WPw Ab F w Cs Z = 0 := by
  unfold WPw
  refine ENNReal.tsum_eq_zero.2 fun r => if_neg fun h => hZ ?_
  rw [← h.1, map_add, map_sum]
  simp only [h.2]

theorem WPw_fin {n : ℕ} (F : Fin (n + 1) → (ι → ℤ) → ℝ≥0∞) (w : Fin (n + 1) → G) (Cs Z : ι → ℤ)
    (hZ : Ab Z = ∑ i, w i + Ab Cs) :
    WPw Ab F w Cs Z = ∑' p : Fin n → ι → ℤ, if ∀ j, Ab (p j) = w j.castSucc then
      (∏ j, F j.castSucc (p j)) * F (Fin.last n) (Z - Cs - ∑ j, p j) else 0 := by
  unfold WPw
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => ι → ℤ).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  have hsum : ∀ a : ι → ℤ, ∑ i, (Fin.snoc p a : Fin (n + 1) → ι → ℤ) i = (∑ j, p j) + a := by
    intro a; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hprod : ∀ a : ι → ℤ, ∏ i, F i ((Fin.snoc p a : Fin (n + 1) → ι → ℤ) i) =
      (∏ j, F j.castSucc (p j)) * F (Fin.last n) a := by
    intro a; rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hall : ∀ a : ι → ℤ, (∀ i, Ab ((Fin.snoc p a : Fin (n + 1) → ι → ℤ) i) = w i) ↔
      (∀ j, Ab (p j) = w j.castSucc) ∧ Ab a = w (Fin.last n) := by
    intro a; rw [Fin.forall_fin_succ']; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, hsum, hprod, hall]
  rw [tsum_eq_single (Z - Cs - ∑ j, p j) fun a ha => if_neg fun h => ha (by rw [← h.1]; abel)]
  by_cases hp : ∀ j, Ab (p j) = w j.castSucc
  · have hL : Ab (Z - Cs - ∑ j, p j) = w (Fin.last n) := by
      rw [map_sub, map_sub, map_sum, hZ, Fin.sum_univ_castSucc]
      simp only [hp]
      abel
    rw [if_pos ⟨by abel, hp, hL⟩, if_pos hp]
  · rw [if_neg fun h => hp h.2.1, if_neg hp]

end
section
variable {ι G κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
  {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {ϖ ε B η : ℝ} {ψ : Rule} {E : Env ψ.ψ η} {C : Matrix ι ι ℤ} {x : κ → ι → ℝ}
  {s : ι → ℤ} {o : ι → ℝ} {θ' : κ → (ι → ℤ) → ℝ → ℝ}

theorem Premises.eta (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') : 0 ≤ η := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by linarith [h.h2])
  obtain ⟨i⟩ := this
  exact (abs_nonneg _).trans ((h.near i).2 0 0)

theorem Premises.cls' (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') (i : κ) : nsq σ (cR C (x i)) < B ^ 2 := by
  nlinarith [h.cls i, sq_pos_of_pos h.ϖ0, sq_pos_of_pos h.B0]

noncomputable def Fw (σ : ι → ℝ) (ψ : Rule) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (i : κ) (r : ι → ℤ) : ℝ≥0∞ :=
  DG σ 0 r * ENNReal.ofReal (acc ψ (θ' i) r)

theorem distP_eq_wP (w : κ → G) :
    lawP Ab σ ψ θ' w (C *ᵥ s) = wP (WPw Ab (Fw σ ψ θ') w (C *ᵥ s)) := rfl

theorem lint_ofReal_eq {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∫⁻ t, ENNReal.ofReal (g t) ∂γ1 = ENNReal.ofReal (∫ t, g t ∂γ1) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_of01 hgm hg) (Filter.Eventually.of_forall fun x => (hg x).1)).symm

theorem total_pos (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') (w : κ → G) :
    ∑' Z, WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z ≠ 0 ∧ ∑' Z, WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z ≠ ⊤ := by
  have hη := h.eta
  have hb := fun i => signer_sum E h.surj h.σ0 h.ϖ0 h.ε0 h.good h.B0 (h.cls i) (h.near i) (w i)
  rw [WPw_total]
  have hm1 : ∀ t, 0 ≤ E.ψm t ∧ E.ψm t ≤ 1 := fun t =>
    ⟨(env_le E hη t).1, ((env_le E hη t).2.1.trans (env_le E hη t).2.2.1).trans (env_le E hη t).2.2.2⟩
  have hp1 : ∀ t, 0 ≤ E.ψp t ∧ E.ψp t ≤ 1 := fun t =>
    ⟨((env_le E hη t).1.trans (env_le E hη t).2.1).trans (env_le E hη t).2.2.1, (env_le E hη t).2.2.2⟩
  have hD := D0_bounds B ψ E hη h.p0
  have hG : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨0⟩
  constructor
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    refine ne_of_gt (lt_of_lt_of_le ?_ (hb i).1)
    rw [lint_ofReal_eq E.mm hm1]
    refine ENNReal.mul_pos (Kd_ne_zero h.σ0) (mul_ne_zero ?_ ?_)
    · have := h.ε1; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (by linarith) hG
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have := h.d0; nlinarith [h.p0, hD.1]
  · refine ENNReal.prod_ne_top fun i _ => ne_top_of_le_ne_top ?_ (hb i).2
    refine ENNReal.mul_ne_top (Kd_ne_top h.σ0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    rw [lint_ofReal_eq E.mp hp1]; exact ENNReal.ofReal_ne_top

theorem distP_apply (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') (w : κ → G) (Z : ι → ℤ) :
    lawP Ab σ ψ θ' w (C *ᵥ s) Z =
      WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z * (∑' Z, WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z)⁻¹ := by
  rw [distP_eq_wP, Discrete.wP_apply (total_pos h w).1 (total_pos h w).2]

theorem distP_off (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') (w : κ → G) (Z : ι → ℤ)
    (hZ : Ab Z ≠ ∑ i, w i + Ab (C *ᵥ s)) : lawP Ab σ ψ θ' w (C *ᵥ s) Z = 0 := by
  rw [distP_apply h w Z, WPw_off Ab _ w _ Z hZ, zero_mul]

end
end MomentMatching.Proof
