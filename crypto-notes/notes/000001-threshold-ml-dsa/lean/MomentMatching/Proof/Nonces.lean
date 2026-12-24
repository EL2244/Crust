import MomentMatching.Proof.Shapes
import MomentMatching.Proof.Steps
/-! # The free nonces summed out -/

set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G)
def cv (z : ι → ℤ) : ι → ℝ := fun i => z i

noncomputable def Lat (n : ℕ) (f : Fin n → (ι → ℝ) → ℝ≥0∞) (w : Fin n → G) (fL : (ι → ℝ) → ℝ≥0∞)
    (c : ι → ℝ) : ℝ≥0∞ :=
  ∑' r : Fin n → ι → ℤ, if ∀ i, Ab (r i) = w i then (∏ i, f i (cv (r i))) * fL (c - ∑ i, cv (r i)) else 0

noncomputable def Con (n : ℕ) (f : Fin n → (ι → ℝ) → ℝ≥0∞) (fL : (ι → ℝ) → ℝ≥0∞) (c : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ι → ℝ, (∏ i, f i (x i)) * fL (c - ∑ i, x i)

theorem Lat_zero (f : Fin 0 → (ι → ℝ) → ℝ≥0∞) (w : Fin 0 → G) (fL : (ι → ℝ) → ℝ≥0∞) (c : ι → ℝ) :
    Lat Ab 0 f w fL c = fL c := by
  unfold Lat
  rw [tsum_eq_single (fun i => i.elim0) fun r hr => (hr (funext fun i => i.elim0)).elim]
  simp

theorem Con_zero (f : Fin 0 → (ι → ℝ) → ℝ≥0∞) (fL : (ι → ℝ) → ℝ≥0∞) (c : ι → ℝ) :
    Con 0 f fL c = fL c := by
  unfold Con
  have h1 : (volume : Measure (Fin 0 → ι → ℝ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]; simp
  simp [h1]

theorem Lat_succ (n : ℕ) (f : Fin (n + 1) → (ι → ℝ) → ℝ≥0∞) (w : Fin (n + 1) → G) (fL : (ι → ℝ) → ℝ≥0∞)
    (c : ι → ℝ) : Lat Ab (n + 1) f w fL c = ∑' z : ι → ℤ, if Ab z = w 0 then
      f 0 (cv z) * Lat Ab n (Fin.tail f) (Fin.tail w) fL (c - cv z) else 0 := by
  unfold Lat
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι → ℤ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  by_cases hz : Ab z = w 0
  · rw [if_pos hz, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hz, true_and,
      Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.tail]
    by_cases hr : ∀ i : Fin n, Ab (r i) = w i.succ
    · simp only [hr, implies_true, if_true]
      rw [mul_assoc]; congr 2; abel
    · simp only [hr, if_false, mul_zero]
  · rw [if_neg hz]
    refine ENNReal.tsum_eq_zero.2 fun r => ?_
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, hz, false_and, if_false]

theorem measurable_Con_integrand (n : ℕ) {f : Fin n → (ι → ℝ) → ℝ≥0∞} {fL : (ι → ℝ) → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hL : Measurable fL) :
    Measurable fun p : (ι → ℝ) × (Fin n → ι → ℝ) => (∏ i, f i (p.2 i)) * fL (p.1 - ∑ i, p.2 i) := by
  refine (Finset.measurable_prod _ fun i _ => (hf i).comp ((measurable_pi_apply i).comp measurable_snd)).mul
    (hL.comp (measurable_fst.sub (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd)))

theorem Con_succ (n : ℕ) {f : Fin (n + 1) → (ι → ℝ) → ℝ≥0∞} {fL : (ι → ℝ) → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hL : Measurable fL) (c : ι → ℝ) :
    Con (n + 1) f fL c = ∫⁻ x0, f 0 x0 * Con n (Fin.tail f) fL (c - x0) := by
  unfold Con
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ι → ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure (ι → ℝ))) 0
  set F : (Fin (n + 1) → ι → ℝ) → ℝ≥0∞ := fun x => (∏ i, f i (x i)) * fL (c - ∑ i, x i) with hFd
  have hF : Measurable F :=
    (measurable_Con_integrand (n + 1) hf hL).comp (measurable_const.prodMk measurable_id)
  have key : ∫⁻ x, F x = ∫⁻ p, F (e.symm p) ∂(volume.prod volume) := by
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    simp
  rw [key, lintegral_prod (fun p => F (e.symm p)) (hF.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun x0 => ?_
  have hm : Measurable fun y : Fin n → ι → ℝ => (∏ i, Fin.tail f i (y i)) * fL (c - x0 - ∑ i, y i) :=
    (measurable_Con_integrand n (fun i => hf i.succ) hL).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun y => ?_
  simp only [hFd, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  rw [mul_assoc]; congr 2; abel

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G)

theorem mix_step (n : ℕ) {g : Fin n → (ι → ℝ) → ℝ≥0∞} {f0 fL : (ι → ℝ) → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (hf0 : Measurable f0) (hL : Measurable fL) {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) (w0 : G)
    (two0 : ∀ c' : ι → ℝ, a * ∫⁻ x, f0 x * fL (c' - x) ≤
        (∑' z : ι → ℤ, if Ab z = w0 then f0 (cv z) * fL (c' - cv z) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w0 then f0 (cv z) * fL (c' - cv z) else 0) ≤ b * ∫⁻ x, f0 x * fL (c' - x))
    (c : ι → ℝ) :
    a * ∫⁻ x, f0 x * Con n g fL (c - x) ≤
        (∑' z : ι → ℤ, if Ab z = w0 then f0 (cv z) * Con n g fL (c - cv z) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w0 then f0 (cv z) * Con n g fL (c - cv z) else 0) ≤
        b * ∫⁻ x, f0 x * Con n g fL (c - x) := by
  set Φ : (Fin n → ι → ℝ) → (ι → ℝ) → ℝ≥0∞ := fun y x =>
    (∏ i, g i (y i)) * (f0 x * fL ((c - ∑ i, y i) - x)) with hΦd
  have hP : Measurable fun y : Fin n → ι → ℝ => ∏ i, g i (y i) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  have hΦ : Measurable (Function.uncurry Φ) := by
    refine (hP.comp measurable_fst).mul ((hf0.comp measurable_snd).mul (hL.comp ?_))
    exact (measurable_const.sub (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_fst)).sub measurable_snd
  have hInt : ∀ x : ι → ℝ, ∫⁻ y, Φ y x = f0 x * Con n g fL (c - x) := by
    intro x
    unfold Con
    have hm : Measurable fun y : Fin n → ι → ℝ => (∏ i, g i (y i)) * fL (c - x - ∑ i, y i) :=
      (measurable_Con_integrand n hg hL).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun y => ?_
    simp only [hΦd]
    rw [show c - ∑ i, y i - x = c - x - ∑ i, y i by abel]
    ring
  have hbd : ∀ y : Fin n → ι → ℝ, a * ∫⁻ x, Φ y x ≤
      (∑' z : ι → ℤ, if Ab z = w0 then Φ y (cv z) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w0 then Φ y (cv z) else 0) ≤ b * ∫⁻ x, Φ y x := by
    intro y
    have h := two0 (c - ∑ i, y i)
    have e1 : (∑' z : ι → ℤ, if Ab z = w0 then Φ y (cv z) else 0) = (∏ i, g i (y i)) *
        ∑' z : ι → ℤ, if Ab z = w0 then f0 (cv z) * fL ((c - ∑ i, y i) - cv z) else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      split_ifs <;> simp [hΦd]
    have e2 : ∫⁻ x, Φ y x = (∏ i, g i (y i)) * ∫⁻ x, f0 x * fL ((c - ∑ i, y i) - x) :=
      lintegral_const_mul _ (hf0.mul (hL.comp (measurable_const.sub measurable_id)))
    rw [e1, e2]
    exact scale_bound _ h
  have hm := mix_coset (μ := (volume : Measure (Fin n → ι → ℝ))) Ab w0 Φ hΦ a b ha hb hbd
  simp only [hInt] at hm
  exact hm

theorem lat_con (n : ℕ) : ∀ {f : Fin n → (ι → ℝ) → ℝ≥0∞} {w : Fin n → G} {fL : (ι → ℝ) → ℝ≥0∞},
    (∀ i, Measurable (f i)) → Measurable fL → ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ →
    (∀ i (c' : ι → ℝ), a * ∫⁻ x, f i x * fL (c' - x) ≤
        (∑' z : ι → ℤ, if Ab z = w i then f i (cv z) * fL (c' - cv z) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w i then f i (cv z) * fL (c' - cv z) else 0) ≤ b * ∫⁻ x, f i x * fL (c' - x)) →
    ∀ c, a ^ n * Con n f fL c ≤ Lat Ab n f w fL c ∧ Lat Ab n f w fL c ≤ b ^ n * Con n f fL c := by
  induction n with
  | zero =>
    intro f w fL _ _ a b _ _ _ c
    rw [Lat_zero, Con_zero]; simp
  | succ n ih =>
    intro f w fL hf hL a b ha hb two c
    have ih' := fun c' => @ih (Fin.tail f) (Fin.tail w) fL (fun i => hf i.succ) hL a b ha hb
      (fun i => two i.succ) c'
    have hms := mix_step Ab n (g := Fin.tail f) (fun i => hf i.succ) (hf 0) hL ha hb (w 0) (two 0) c
    rw [Lat_succ, Con_succ n hf hL]
    constructor
    · calc a ^ (n + 1) * ∫⁻ x0, f 0 x0 * Con n (Fin.tail f) fL (c - x0)
          = a ^ n * (a * ∫⁻ x0, f 0 x0 * Con n (Fin.tail f) fL (c - x0)) := by rw [pow_succ, mul_assoc]
        _ ≤ a ^ n * ∑' z : ι → ℤ, if Ab z = w 0 then f 0 (cv z) * Con n (Fin.tail f) fL (c - cv z) else 0 := by
          gcongr; exact hms.1
        _ = ∑' z : ι → ℤ, if Ab z = w 0 then f 0 (cv z) * (a ^ n * Con n (Fin.tail f) fL (c - cv z)) else 0 := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun z => ?_
          split_ifs <;> ring
        _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          split_ifs
          · gcongr; exact (ih' (c - cv z)).1
          · exact le_rfl
    · have h1 : (∑' z : ι → ℤ, if Ab z = w 0 then
            f 0 (cv z) * Lat Ab n (Fin.tail f) (Fin.tail w) fL (c - cv z) else 0) ≤
          ∑' z : ι → ℤ, if Ab z = w 0 then f 0 (cv z) * (b ^ n * Con n (Fin.tail f) fL (c - cv z)) else 0 := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        split_ifs
        · gcongr; exact (ih' (c - cv z)).2
        · exact le_rfl
      have h2 : (∑' z : ι → ℤ, if Ab z = w 0 then
            f 0 (cv z) * (b ^ n * Con n (Fin.tail f) fL (c - cv z)) else 0) =
          b ^ n * ∑' z : ι → ℤ, if Ab z = w 0 then f 0 (cv z) * Con n (Fin.tail f) fL (c - cv z) else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        split_ifs <;> ring
      rw [h2] at h1
      refine h1.trans ?_
      rw [pow_succ, mul_assoc]
      gcongr
      exact hms.2

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nsq_add (σ x v : ι → ℝ) : nsq σ (fun k => x k + v k) = nsq σ x + 2 * ipS σ x v + nsq σ v := by
  unfold nsq ipS
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : σ k = 0
  · simp [h]
  · field_simp; ring

theorem lin_aOf (σ v : ι → ℝ) (B : ℝ) (x : ι → ℝ) :
    lin (aOf σ v B) (fun k => (x k + v k) / σ k) = (ipS σ x v + nsq σ v) / B := by
  unfold lin aOf ipS nsq
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : σ k = 0
  · simp [h]
  · by_cases hB : B = 0
    · simp [hB]
    · field_simp

theorem sum_aOf_sq (σ v : ι → ℝ) {B : ℝ} (hB : B ≠ 0) : ∑ k, aOf σ v B k ^ 2 = nsq σ v / B ^ 2 := by
  unfold aOf nsq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : σ k = 0
  · simp [h]
  · field_simp

theorem tS_eq_sqrt {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) :
    tS σ v B = √(1 - ∑ k, aOf σ v B k ^ 2) := by
  rw [sum_aOf_sq σ v hB.ne', tS]
  rw [show 1 - nsq σ v / B ^ 2 = (B ^ 2 - nsq σ v) / B ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg B),
    Real.sqrt_sq hB.le]

theorem gpdf01 (y : ℝ) : gaussianPDFReal 0 1 y = (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  unfold gaussianPDFReal; simp
theorem Nd_exp (σ y : ι → ℝ) : Discrete.Nd σ y = (∏ i, (σ i * √(2 * Real.pi))⁻¹) * Real.exp (-nsq σ y / 2) := rfl

theorem tS_sq {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) :
    (B * tS σ v B) ^ 2 = B ^ 2 - nsq σ v := by
  have hs : 0 ≤ B ^ 2 - nsq σ v := by linarith
  unfold tS; rw [mul_div_cancel₀ _ hB.ne', Real.sq_sqrt hs]

theorem shift_E {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) (x : ι → ℝ) (ξ : ℝ) :
    Discrete.Nd σ x * gaussianPDFReal 0 1 (ξ - B * tS σ v B) =
      Discrete.Nd σ (fun k => x k + v k) * gaussianPDFReal 0 1 ξ *
        Real.exp (B * (lin (aOf σ v B) (fun k => (x k + v k) / σ k) + tS σ v B * ξ) - B ^ 2 / 2) := by
  have ht2 := tS_sq hB hb
  rw [Nd_exp, Nd_exp, gpdf01, gpdf01, nsq_add, lin_aOf]
  have key : Real.exp (-nsq σ x / 2) * Real.exp (-(ξ - B * tS σ v B) ^ 2 / 2) =
      Real.exp (-(nsq σ x + 2 * ipS σ x v + nsq σ v) / 2) * Real.exp (-ξ ^ 2 / 2) *
        Real.exp (B * ((ipS σ x v + nsq σ v) / B + tS σ v B * ξ) - B ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [mul_add, mul_div_cancel₀ _ hB.ne']
    linear_combination (-1 / 2) * ht2
  linear_combination (∏ i, (σ i * √(2 * Real.pi))⁻¹) * (√(2 * Real.pi))⁻¹ * key

theorem shift_pt {σ v : ι → ℝ} {B p : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) (hp : 0 < p) (ψ : ℝ → ℝ)
    (x : ι → ℝ) (ξ : ℝ) :
    Discrete.Nd σ x * gaussianPDFReal 0 1 (ξ - B * tS σ v B) * ψ (score σ v B x (ξ - B * tS σ v B)) =
      p * Discrete.Nd σ (fun k => x k + v k) * (gaussianPDFReal 0 1 ξ *
        Rf B p ψ (lin (aOf σ v B) (fun k => (x k + v k) / σ k) + tS σ v B * ξ)) := by
  have ht2 := tS_sq hB hb
  have hsc : score σ v B x (ξ - B * tS σ v B) =
      lin (aOf σ v B) (fun k => (x k + v k) / σ k) + tS σ v B * ξ - B := by
    rw [lin_aOf, score]
    have hs : √(B ^ 2 - nsq σ v) = B * tS σ v B := by unfold tS; field_simp
    rw [hs]
    field_simp
    linear_combination (-1) * ht2
  rw [hsc, shift_E hB hb]
  unfold Rf
  field_simp

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Rf_nonnegS {B p : ℝ} (hp : 0 < p) {ψ : ℝ → ℝ} (hψ : ∀ x, 0 ≤ ψ x) (u : ℝ) : 0 ≤ Rf B p ψ u :=
  div_nonneg (mul_nonneg (hψ _) (Real.exp_pos _).le) hp.le

theorem lintegral_γ1 {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, g ξ ∂γ1 = ∫⁻ ξ, ENNReal.ofReal (gaussianPDFReal 0 1 ξ) * g ξ := by
  rw [show γ1 = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg]
  rfl

theorem fS_shift {σ v : ι → ℝ} {B p : ℝ} (hσ : ∀ k, 0 < σ k) (hB : 0 < B) (hb : nsq σ v < B ^ 2)
    (hp : 0 < p) {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : ∀ x, 0 ≤ ψ x) (x : ι → ℝ) :
    fS σ v B (fun θ => ENNReal.ofReal (ψ θ)) x = ENNReal.ofReal p * ENNReal.ofReal (Discrete.Nd σ (fun k => x k + v k)) *
      ∫⁻ ξ, ENNReal.ofReal (Rf B p ψ (lin (aOf σ v B) (fun k => (x k + v k) / σ k) + tS σ v B * ξ)) ∂γ1 := by
  have hgm : Measurable fun ξ => ENNReal.ofReal (ψ (score σ v B x ξ)) :=
    ENNReal.measurable_ofReal.comp (hψm.comp (by unfold score; fun_prop))
  have hRm : Measurable fun ξ =>
      ENNReal.ofReal (Rf B p ψ (lin (aOf σ v B) (fun k => (x k + v k) / σ k) + tS σ v B * ξ)) :=
    ENNReal.measurable_ofReal.comp ((by unfold Rf; fun_prop : Measurable fun u => Rf B p ψ u).comp
      (by fun_prop))
  unfold fS kS
  rw [lintegral_γ1 hgm, lintegral_γ1 hRm,
    ← lintegral_sub_right_eq_self (fun ξ => ENNReal.ofReal (gaussianPDFReal 0 1 ξ) *
      ENNReal.ofReal (ψ (score σ v B x ξ))) (B * tS σ v B),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal p * ENNReal.ofReal (Discrete.Nd σ fun k => x k + v k)) _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun ξ => ?_
  have h1 : 0 ≤ Discrete.Nd σ x := Nd_nonneg hσ x
  have h2 : 0 ≤ gaussianPDFReal 0 1 (ξ - B * tS σ v B) := gaussianPDFReal_nonneg _ _ _
  have h3 : 0 ≤ Discrete.Nd σ (fun k => x k + v k) := Nd_nonneg hσ _
  have h4 : 0 ≤ gaussianPDFReal 0 1 ξ := gaussianPDFReal_nonneg _ _ _
  have h5 := Rf_nonnegS (B := B) hp hψ (lin (aOf σ v B) (fun k => (x k + v k) / σ k) + tS σ v B * ξ)
  rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h1, ← mul_assoc,
    shift_pt hB hb hp ψ x ξ, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul]
  all_goals first | exact mul_nonneg hp.le h3 | ring_nf

end
end MomentMatching.Proof
