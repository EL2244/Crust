import Moulin.Proof.Renyi.AdInterBase
import Moulin.Proof.Renyi.AdSpec
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]

lemma stepK_apply {M : Type} [MeasurableSpace M] (m : Move β J V → Measure M) {H : Type}
    [MeasurableSpace H] (c : H → Move β J V) (hc : Measurable c) (h : H) :
    stepK m c hc h = m (c h) := rfl

lemma measurable_kd {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (x : β → ι → ℝ) :
    Measurable fun p : Move β J V × Obs ι => kd ρ A x p.1 p.2 := by
  refine measurable_from_prod_countable_right fun m => ?_
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, b⟩
  · exact measurable_const
  · show Measurable fun o : Obs ι => kd ρ A x (some (B, j, b) : Option (β × J × V)) o
    simp only [kd_some]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_const.mul ((measurable_nI hρ A j b (x B)).comp measurable_snd)) measurable_const

noncomputable def Dx (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (ch : ∀ t, Hs A₀ ι t → Move β J V) :
    ∀ t, Hs A₀ ι t → ℝ≥0∞
  | 0 => fun _ => 1
  | t + 1 => fun h : Hs A₀ ι t × Obs ι =>
      Dx ρ A x ch t h.1 * ENNReal.ofReal (kd ρ A x (ch t h.1) h.2)

lemma measurable_Dx {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (x : β → ι → ℝ)
    (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) :
    ∀ t, Measurable (Dx ρ A x ch t)
  | 0 => measurable_const
  | t + 1 => by
    show Measurable fun h : Hs A₀ ι t × Obs ι =>
      Dx ρ A x ch t h.1 * ENNReal.ofReal (kd ρ A x (ch t h.1) h.2)
    exact ((measurable_Dx hρ A x ch hch t).comp measurable_fst).mul
      ((measurable_kd hρ A x).comp (((hch t).comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal

lemma K0_finite {A : Acts Y V} (hg0 : ∀ j b, 0 ≤ A.g j b) (hg1 : ∀ j b, A.g j b ≤ 1)
    (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (t : ℕ) :
    IsFiniteKernel (K0 A ch hch t) :=
  stepK_finite (baseR A) (fun m => (baseR_univ hg0 hg1 m).le) (ch t) (hch t)

lemma R_finite {ρ : ℝ} {A : Acts Y V} (hp0 : ∀ j b x, 0 ≤ A.p j b x) (hp1 : ∀ j b x, A.p j b x ≤ 1)
    (x : β → ι → ℝ) (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (t : ℕ) :
    IsFiniteKernel (stepK (respond ρ A x) (ch t) (hch t)) :=
  stepK_finite (respond ρ A x) (fun m => (respond_univ hp0 hp1 x m).le) (ch t) (hch t)

theorem law_dens {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V} (hg0 : ∀ j b, 0 < A.g j b)
    (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x) (hp1 : ∀ j b x, A.p j b x ≤ 1)
    (x : β → ι → ℝ) (μ : Measure A₀) [IsFiniteMeasure μ] (ch : ∀ t, Hs A₀ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) :
    ∀ T (f : Hs A₀ ι T → ℝ≥0∞), Measurable f →
      ∫⁻ h, f h ∂(Renyi.law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T) =
        ∫⁻ h, f h * Dx ρ A x ch T h ∂(Renyi.law μ (K0 A ch hch) T)
  | 0, f, hf => by simp [Renyi.law, Dx]
  | T + 1, f, hf => by
    have := R_finite (ρ := ρ) hp0 hp1 x ch hch
    have := K0_finite (fun j b => (hg0 j b).le) (fun j b => (hg1 j b).le) ch hch
    have := Renyi.finite_law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T
    have := Renyi.finite_law μ (K0 A ch hch) T
    have hf' : Measurable fun z : Hs A₀ ι T × Obs ι => f z := hf
    have hD : Measurable fun z : Hs A₀ ι T × Obs ι => f z * Dx ρ A x ch (T + 1) z :=
      hf'.mul (measurable_Dx hρ A x ch hch (T + 1))
    change ∫⁻ z, f z ∂(Renyi.law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T ⊗ₘ
        stepK (respond ρ A x) (ch T) (hch T)) =
      ∫⁻ z, f z * Dx ρ A x ch (T + 1) z ∂(Renyi.law μ (K0 A ch hch) T ⊗ₘ K0 A ch hch T)
    rw [Measure.lintegral_compProd hf', Measure.lintegral_compProd hD]
    have hg : Measurable fun z : Hs A₀ ι T × Obs ι =>
        f z * ENNReal.ofReal (kd ρ A x (ch T z.1) z.2) :=
      hf'.mul ((measurable_kd hρ A x).comp (((hch T).comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal
    have hG : Measurable fun a : Hs A₀ ι T =>
        ∫⁻ b, f (a, b) * ENNReal.ofReal (kd ρ A x (ch T a) b) ∂(K0 A ch hch T a) :=
      hg.lintegral_kernel_prod_right'
    calc ∫⁻ a, ∫⁻ b, f (a, b) ∂(stepK (respond ρ A x) (ch T) (hch T) a)
          ∂(Renyi.law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T)
        = ∫⁻ a, ∫⁻ b, f (a, b) * ENNReal.ofReal (kd ρ A x (ch T a) b) ∂(K0 A ch hch T a)
          ∂(Renyi.law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T) :=
          lintegral_congr fun a => lint_respond hρ hg0 hg1 hp0 hp1 x (ch T a)
            (hf'.comp measurable_prodMk_left)
      _ = ∫⁻ a, (∫⁻ b, f (a, b) * ENNReal.ofReal (kd ρ A x (ch T a) b) ∂(K0 A ch hch T a)) *
            Dx ρ A x ch T a ∂(Renyi.law μ (K0 A ch hch) T) := law_dens hρ hg0 hg1 hp0 hp1 x μ ch hch T _ hG
      _ = ∫⁻ a, ∫⁻ b, f (a, b) * Dx ρ A x ch (T + 1) (a, b) ∂(K0 A ch hch T a)
            ∂(Renyi.law μ (K0 A ch hch) T) := by
          refine lintegral_congr fun a => ?_
          have hmb : Measurable fun b : Obs ι => f (a, b) * ENNReal.ofReal (kd ρ A x (ch T a) b) :=
            hg.comp measurable_prodMk_left
          refine (lintegral_mul_const _ hmb).symm.trans (lintegral_congr fun b => ?_)
          change f (a, b) * ENNReal.ofReal (kd ρ A x (ch T a) b) * Dx ρ A x ch T a =
            f (a, b) * (Dx ρ A x ch T a * ENNReal.ofReal (kd ρ A x (ch T a) b))
          ring

lemma lik_nonneg {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V} (hg0 : ∀ j b, 0 < A.g j b)
    (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x) (hp1 : ∀ j b x, A.p j b x ≤ 1)
    (s : St ι J V) (x : ι → ℝ) : 0 ≤ lik ρ A A.p (fun j b x => 1 - A.p j b x) s x := by
  unfold lik
  refine prod_nonneg fun j _ => ?_
  split
  · exact zero_le_one
  · exact mul_nonneg (div_nonneg (hp0 _ _ _) (hg0 _ _).le) (nI_pos hρ _ _ _ _ _).le
  · exact div_nonneg (sub_nonneg.2 (hp1 _ _ _)) (sub_nonneg.2 (hg1 _ _).le)

lemma lik_upd_self (hL : SpecLik ι J V) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (x : β → ι → ℝ) (B : β) (j : J) (b : V)
    (s : St ι J V) (hs : s.1 j = none) (o : Obs ι) :
    lik ρ A A.p (fun j b x => 1 - A.p j b x) (upd Y B (some (B, j, b) : Option (β × J × V)) o s) (x B) =
      lik ρ A A.p (fun j b x => 1 - A.p j b x) s (x B) *
        kd ρ A x (some (B, j, b) : Option (β × J × V)) o := by
  obtain ⟨-, -, -, hl⟩ := hL Y ρ A hρ hg0 hg1
  obtain ⟨-, -, hup⟩ := hl A.p fun j b x => 1 - A.p j b x
  obtain ⟨ha, hr⟩ := hup s j b hs (x B)
  rcases o with ⟨_ | _, z⟩
  · rw [upd_self_rej, hr, kd_some]; rfl
  · rw [upd_self_acc, ha, kd_some, if_pos rfl]
    simp only [accU, nI_merge]

theorem Dx_eq (hL : SpecLik ι J V) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x)
    (hp1 : ∀ j b x, A.p j b x ≤ 1) (x : β → ι → ℝ) {ch : ∀ t, Hs A₀ ι t → Move β J V}
    (hLeg : Legal ch) :
    ∀ T (h : Hs A₀ ι T), Dx ρ A x ch T h =
      ENNReal.ofReal (∏ B, lik ρ A A.p (fun j b x => 1 - A.p j b x) (stB Y ch B T h) (x B))
  | 0, h => by
    obtain ⟨-, -, -, hl⟩ := hL Y ρ A hρ hg0 hg1
    simp [Dx, stB, (hl A.p fun j b x => 1 - A.p j b x).1]
  | T + 1, p => by
    change Dx ρ A x ch T p.1 * ENNReal.ofReal (kd ρ A x (ch T p.1) p.2) = ENNReal.ofReal
      (∏ B, lik ρ A A.p (fun j b x => 1 - A.p j b x) (upd Y B (ch T p.1) p.2 (stB Y ch B T p.1)) (x B))
    rw [Dx_eq hL hρ hg0 hg1 hp0 hp1 x hLeg T p.1]
    have hl0 := fun B s => lik_nonneg hρ hg0 hg1 hp0 hp1 (Y := Y) (V := V) (A := A) s (x B)
    rcases hc : (ch T p.1 : Option (β × J × V)) with _ | ⟨B0, j, b⟩
    · rw [kd_none, ENNReal.ofReal_one, mul_one]; rfl
    · have hfree := free_of_legal (Y := Y) hLeg hc
      rw [← Finset.mul_prod_erase _ _ (mem_univ B0), ← Finset.mul_prod_erase _ _ (mem_univ B0)]
      have e : ∏ B ∈ univ.erase B0, lik ρ A A.p (fun j b x => 1 - A.p j b x)
          (upd Y B (some (B0, j, b) : Option (β × J × V)) p.2 (stB Y ch B T p.1)) (x B) =
          ∏ B ∈ univ.erase B0, lik ρ A A.p (fun j b x => 1 - A.p j b x) (stB Y ch B T p.1) (x B) :=
        prod_congr rfl fun B hB => by rw [upd_other (Ne.symm (ne_of_mem_erase hB))]
      rw [e, lik_upd_self hL hρ hg0 hg1 x B0 j b _ hfree p.2,
        ← ENNReal.ofReal_mul (mul_nonneg (hl0 B0 _) (prod_nonneg fun B _ => hl0 B _))]
      congr 1; ring

lemma sum_weights (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x)
    (hp1 : ∀ j b x, A.p j b x ≤ 1) {ch : ∀ t, Hs A₀ ι t → Move β J V} (hLeg : Legal ch) (T : ℕ)
    (h : Hs A₀ ι T) (c : ℝ≥0∞) :
    ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (c * Dx ρ A (fun B => S.x (ξ B)) ch T h) =
      c * ENNReal.ofReal (∏ B, Rp S ρ A (stB Y ch B T h)) := by
  have hl0 := fun s x => lik_nonneg hρ hg0 hg1 hp0 hp1 (Y := Y) (V := V) (A := A) s x
  simp only [Dx_eq hL hρ hg0 hg1 hp0 hp1 _ hLeg T h]
  have e : ∀ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (c * ENNReal.ofReal
      (∏ B, lik ρ A A.p (fun j b x => 1 - A.p j b x) (stB Y ch B T h) (S.x (ξ B)))) =
      c * ENNReal.ofReal ((∏ B, S.w (ξ B)) *
        ∏ B, lik ρ A A.p (fun j b x => 1 - A.p j b x) (stB Y ch B T h) (S.x (ξ B))) := fun ξ => by
    rw [ENNReal.ofReal_mul (prod_nonneg fun B _ => S.w_nonneg _)]; ring
  simp only [e]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun ξ _ => mul_nonneg
    (prod_nonneg fun B _ => S.w_nonneg _) (prod_nonneg fun B _ => hl0 _ _)]
  congr 2
  simp only [Rp, Dens, Src.Ex]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun ξ _ => Finset.prod_mul_distrib.symm

theorem proc_lint (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x)
    (hp1 : ∀ j b x, A.p j b x ≤ 1) (μ : Measure A₀) [IsFiniteMeasure μ]
    {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch) (T : ℕ)
    {f : Hs A₀ ι T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂(proc S ρ A μ ch hch T) =
      ∫⁻ h, f h * ENNReal.ofReal (∏ B, Rp S ρ A (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T) := by
  unfold proc
  rw [lintegral_finset_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, law_dens hρ hg0 hg1 hp0 hp1 _ μ ch hch T f hf]
  have hm : ∀ ξ : β → Ξ, Measurable fun h => ENNReal.ofReal (∏ B, S.w (ξ B)) *
      (f h * Dx ρ A (fun B => S.x (ξ B)) ch T h) := fun ξ =>
    (hf.mul (measurable_Dx hρ A _ ch hch T)).const_mul _
  calc ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) *
        ∫⁻ h, f h * Dx ρ A (fun B => S.x (ξ B)) ch T h ∂(Renyi.law μ (K0 A ch hch) T)
      = ∑ ξ : β → Ξ, ∫⁻ h, ENNReal.ofReal (∏ B, S.w (ξ B)) *
          (f h * Dx ρ A (fun B => S.x (ξ B)) ch T h) ∂(Renyi.law μ (K0 A ch hch) T) :=
        sum_congr rfl fun ξ _ =>
          (lintegral_const_mul _ (hf.mul (measurable_Dx hρ A _ ch hch T))).symm
    _ = ∫⁻ h, ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) *
          (f h * Dx ρ A (fun B => S.x (ξ B)) ch T h) ∂(Renyi.law μ (K0 A ch hch) T) :=
        (lintegral_finset_sum _ fun ξ _ => hm ξ).symm
    _ = _ := lintegral_congr fun h => sum_weights hL S hρ hg0 hg1 hp0 hp1 hLeg T h (f h)

theorem proc_apply (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x)
    (hp1 : ∀ j b x, A.p j b x ≤ 1) (μ : Measure A₀) [IsFiniteMeasure μ]
    {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch) (T : ℕ)
    {E : Set (Hs A₀ ι T)} (hE : MeasurableSet E) :
    proc S ρ A μ ch hch T E = ((Renyi.law μ (K0 A ch hch) T).withDensity
      fun h => ENNReal.ofReal (∏ B, Rp S ρ A (stB Y ch B T h))) E := by
  rw [withDensity_apply _ hE, ← lintegral_indicator_one hE,
    proc_lint hL S hρ hg0 hg1 hp0 hp1 μ hch hLeg T (measurable_one.indicator hE),
    ← lintegral_indicator hE]
  refine lintegral_congr fun h => ?_
  by_cases hh : h ∈ E <;> simp [hh]

lemma Rp_nonneg {S : Src Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V} (hg0 : ∀ j b, 0 < A.g j b)
    (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x) (hp1 : ∀ j b x, A.p j b x ≤ 1)
    (s : St ι J V) : 0 ≤ Rp S ρ A s :=
  sum_nonneg fun c _ => mul_nonneg (S.w_nonneg c) (lik_nonneg hρ hg0 hg1 hp0 hp1 s _)

lemma Rp_init (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) : Rp S ρ A (init ι J V) = 1 := by
  obtain ⟨-, -, -, hl⟩ := hL Y ρ A hρ hg0 hg1
  simp only [Rp, Dens, Src.Ex, (hl A.p fun j b x => 1 - A.p j b x).1, mul_one, S.sum_w]

lemma Rp_meas (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (d : Dst J V) :
    Measurable fun y => Rp S ρ A (d, y) := by
  obtain ⟨-, -, -, hl⟩ := hL Y ρ A hρ hg0 hg1
  exact Finset.measurable_sum _ fun c _ =>
    ((hl A.p fun j b x => 1 - A.p j b x).2.1 d (S.x c)).const_mul _

theorem Rp_sup (hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) : Sup A (Rp S ρ A) := by
  obtain ⟨-, -, hn, hl⟩ := hL Y ρ A hρ hg0 hg1
  obtain ⟨-, hlm, hup⟩ := hl A.p fun j b x => 1 - A.p j b x
  have hacc : ∀ (s : St ι J V) j b, s.1 j = none → ∀ z, Rp S ρ A (accU Y s j b z) =
      ∑ c, S.w c * lik ρ A A.p (fun j b x => 1 - A.p j b x) s (S.x c) * (A.p j b (S.x c) / A.g j b) *
        nI ρ A j b (accU Y s j b z).2 (S.x c) := fun s j b hs z => by
    simp only [Rp, Dens, Src.Ex]
    refine sum_congr rfl fun c _ => ?_
    rw [((hup s j b hs (S.x c)).1 z)]; ring
  have hint : ∀ (s : St ι J V) j b, s.1 j = none →
      Integrable (fun z => Rp S ρ A (accU Y s j b z)) (γ ι) := fun s j b hs => by
    simp only [hacc s j b hs]
    exact integrable_finset_sum _ fun c _ => ((hn s j b (S.x c)).1.const_mul _)
  refine ⟨fun d => Rp_meas hL S hρ hg0 hg1 d, hint, fun s j b hs => ?_⟩
  rw [one_mul, Estep]
  simp only [hacc s j b hs]
  rw [integral_finset_sum _ fun c _ => ((hn s j b (S.x c)).1.const_mul _)]
  simp only [integral_const_mul, (hn s j b _).2, mul_one]
  simp only [Rp, Dens, Src.Ex, (hup s j b hs _).2]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun c _ => ?_)
  have hg := hg0 j b
  have hg' : 1 - A.g j b ≠ 0 := by linarith [hg1 j b]
  field_simp
  ring

lemma Rp_sim_pos (_hL : SpecLik ι J V) (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (s : St ι J V) : 0 < Rp S ρ A.sim s := by
  have hpos : ∀ x, 0 < lik ρ A.sim A.sim.p (fun j b x => 1 - A.sim.p j b x) s x := fun x => by
    unfold lik
    refine prod_pos fun j _ => ?_
    split
    · exact zero_lt_one
    · exact mul_pos (div_pos (hg0 _ _) (hg0 _ _)) (nI_pos hρ _ _ _ _ _)
    · exact div_pos (sub_pos.2 (hg1 _ _)) (sub_pos.2 (hg1 _ _))
  obtain ⟨c, hc⟩ : ∃ c, 0 < S.w c := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h1 := S.sum_w
    have h2 : ∑ c, S.w c ≤ 0 := sum_nonpos fun c _ => h c
    linarith
  exact sum_pos' (fun c _ => mul_nonneg (S.w_nonneg c) (hpos _).le)
    ⟨c, mem_univ c, mul_pos hc (hpos _)⟩

end Moulin.Proof.Renyi.Ad.Inter
