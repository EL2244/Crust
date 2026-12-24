import Graupel.Proof.GLawGLInterBase
import Graupel.Proof.Gauss.Lemmas.RenyiChain
import Graupel.Proof.Rejection.AdLik
import Graupel.Proof.Rejection.Chain
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.Inter

open Graupel.Rejection.Abstract (Layout Move)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep nI)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

lemma measurable_kd {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Tests Y V Λ Ξ) (ξ : β → Ξ) :
    Measurable fun p : Move β J V × Shown Λ ι => kd S ρ A ξ p.1 p.2 :=
  measurable_from_prod_countable_right fun m => measurable_kd_o hρ A ξ m

noncomputable def Dx (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (ξ : β → Ξ)
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) : ∀ t, Past A₀ Λ ι t → ℝ≥0∞
  | 0 => fun _ => 1
  | t + 1 => fun h : Past A₀ Λ ι t × Shown Λ ι =>
      Dx S ρ A ξ ch t h.1 * ENNReal.ofReal (kd S ρ A ξ (ch t h.1) h.2)

lemma measurable_Dx {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Tests Y V Λ Ξ) (ξ : β → Ξ)
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) :
    ∀ t, Measurable (Dx S ρ A ξ ch t)
  | 0 => measurable_const
  | t + 1 => by
    show Measurable fun h : Past A₀ Λ ι t × Shown Λ ι =>
      Dx S ρ A ξ ch t h.1 * ENNReal.ofReal (kd S ρ A ξ (ch t h.1) h.2)
    exact ((measurable_Dx hρ A ξ ch hch t).comp measurable_fst).mul
      ((measurable_kd hρ A ξ).comp (((hch t).comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal

lemma K0_finite {A : Tests Y V Λ Ξ} (hg0 : ∀ j b l, 0 ≤ A.g j b l) (hg1 : ∀ j b l, A.g j b l ≤ 1)
    (hP0 : ∀ j b l, 0 ≤ A.P0 j b l) (hPs : ∀ j b, ∑ l, A.P0 j b l = 1)
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (t : ℕ) :
    IsFiniteKernel (K0 A ch hch t) :=
  stepK_finite (baseR A) (fun m => (baseR_univ hg0 hg1 hP0 hPs m).le) (ch t) (hch t)

lemma R_finite {S : Source Ξ ι} {ρ : ℝ} {A : Tests Y V Λ Ξ}
    (hpa : ∀ j b l ξ, 0 ≤ A.pa j b l ξ) (hpr : ∀ j b l ξ, 0 ≤ A.pr j b l ξ)
    (htot : ∀ j b ξ, ∑ l, (A.pa j b l ξ + A.pr j b l ξ) = 1) (ξ : β → Ξ)
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (t : ℕ) :
    IsFiniteKernel (step (respond S ρ A ξ) (ch t) (hch t)) :=
  stepK_finite (respond S ρ A ξ) (fun m => (respond_univ hpa hpr htot ξ m).le) (ch t) (hch t)

structure Ok (A : Tests Y V Λ Ξ) : Prop where
  g0 : ∀ j b l, 0 < A.g j b l
  g1 : ∀ j b l, A.g j b l < 1
  P0 : ∀ j b l, 0 < A.P0 j b l
  Ps : ∀ j b, ∑ l, A.P0 j b l = 1
  pa : ∀ j b l ξ, 0 ≤ A.pa j b l ξ
  pr : ∀ j b l ξ, 0 ≤ A.pr j b l ξ
  tot : ∀ j b ξ, ∑ l, (A.pa j b l ξ + A.pr j b l ξ) = 1

lemma Ok.sim {A : Tests Y V Λ Ξ} (h : Ok A) : Ok A.simulated where
  g0 := h.g0
  g1 := h.g1
  P0 := h.P0
  Ps := h.Ps
  pa j b l ξ := mul_nonneg (h.P0 j b l).le (h.g0 j b l).le
  pr j b l ξ := mul_nonneg (h.P0 j b l).le (by linarith [h.g1 j b l])
  tot j b ξ := by
    simp only [Tests.simulated]
    have e : ∀ l, A.P0 j b l * A.g j b l + A.P0 j b l * (1 - A.g j b l) = A.P0 j b l := fun l => by
      ring
    simp only [e]
    exact h.Ps j b

theorem law_dens {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (ξ : β → Ξ) (μ : Measure A₀) [IsFiniteMeasure μ] (ch : ∀ t, Past A₀ Λ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) :
    ∀ T (f : Past A₀ Λ ι T → ℝ≥0∞), Measurable f →
      ∫⁻ h, f h ∂(run μ (fun t => step (respond S ρ A ξ) (ch t) (hch t)) T) =
        ∫⁻ h, f h * Dx S ρ A ξ ch T h ∂(run μ (K0 A ch hch) T)
  | 0, f, hf => by simp [run, Dx]
  | T + 1, f, hf => by
    have := R_finite (S := S) (ρ := ρ) hA.pa hA.pr hA.tot ξ ch hch
    have := K0_finite (fun j b l => (hA.g0 j b l).le) (fun j b l => (hA.g1 j b l).le)
      (fun j b l => (hA.P0 j b l).le) hA.Ps ch hch
    have := Renyi.finite_law μ (fun t => step (respond S ρ A ξ) (ch t) (hch t)) T
    have := Renyi.finite_law μ (K0 A ch hch) T
    have hf' : Measurable fun z : Past A₀ Λ ι T × Shown Λ ι => f z := hf
    have hD : Measurable fun z : Past A₀ Λ ι T × Shown Λ ι => f z * Dx S ρ A ξ ch (T + 1) z :=
      hf'.mul (measurable_Dx hρ A ξ ch hch (T + 1))
    change ∫⁻ z, f z ∂(run μ (fun t => step (respond S ρ A ξ) (ch t) (hch t)) T ⊗ₘ
        step (respond S ρ A ξ) (ch T) (hch T)) =
      ∫⁻ z, f z * Dx S ρ A ξ ch (T + 1) z ∂(run μ (K0 A ch hch) T ⊗ₘ K0 A ch hch T)
    rw [Measure.lintegral_compProd hf', Measure.lintegral_compProd hD]
    have hg : Measurable fun z : Past A₀ Λ ι T × Shown Λ ι =>
        f z * ENNReal.ofReal (kd S ρ A ξ (ch T z.1) z.2) :=
      hf'.mul ((measurable_kd hρ A ξ).comp (((hch T).comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal
    have hG : Measurable fun a : Past A₀ Λ ι T =>
        ∫⁻ b, f (a, b) * ENNReal.ofReal (kd S ρ A ξ (ch T a) b) ∂(K0 A ch hch T a) :=
      hg.lintegral_kernel_prod_right'
    calc ∫⁻ a, ∫⁻ b, f (a, b) ∂(step (respond S ρ A ξ) (ch T) (hch T) a)
          ∂(run μ (fun t => step (respond S ρ A ξ) (ch t) (hch t)) T)
        = ∫⁻ a, ∫⁻ b, f (a, b) * ENNReal.ofReal (kd S ρ A ξ (ch T a) b) ∂(K0 A ch hch T a)
          ∂(run μ (fun t => step (respond S ρ A ξ) (ch t) (hch t)) T) :=
          lintegral_congr fun a => lint_respond hρ hA.g0 hA.g1 hA.P0 hA.pa hA.pr ξ (ch T a)
            (hf'.comp measurable_prodMk_left)
      _ = ∫⁻ a, (∫⁻ b, f (a, b) * ENNReal.ofReal (kd S ρ A ξ (ch T a) b) ∂(K0 A ch hch T a)) *
            Dx S ρ A ξ ch T a ∂(run μ (K0 A ch hch) T) :=
          law_dens hρ hA ξ μ ch hch T _ hG
      _ = ∫⁻ a, ∫⁻ b, f (a, b) * Dx S ρ A ξ ch (T + 1) (a, b) ∂(K0 A ch hch T a)
            ∂(run μ (K0 A ch hch) T) := by
          refine lintegral_congr fun a => ?_
          have hmb : Measurable fun b : Shown Λ ι =>
              f (a, b) * ENNReal.ofReal (kd S ρ A ξ (ch T a) b) :=
            hg.comp measurable_prodMk_left
          refine (lintegral_mul_const _ hmb).symm.trans (lintegral_congr fun b => ?_)
          change f (a, b) * ENNReal.ofReal (kd S ρ A ξ (ch T a) b) * Dx S ρ A ξ ch T a =
            f (a, b) * (Dx S ρ A ξ ch T a * ENNReal.ofReal (kd S ρ A ξ (ch T a) b))
          ring

noncomputable def alp (A : Tests Y V Λ Ξ) : J → V × Λ → Ξ → ℝ :=
  fun j b ξ => A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2
noncomputable def bet (A : Tests Y V Λ Ξ) : J → V × Λ → Ξ → ℝ :=
  fun j b ξ => A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2

lemma lik_eq_ad (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (al be : J → V × Λ → Ξ → ℝ)
    (s : St ι J (V × Λ)) (ξ : Ξ) :
    lik S ρ A al be s ξ = Ad.lik ρ A.act (fun j b _ => al j b ξ) (fun j b _ => be j b ξ) s (S.x ξ) := by
  unfold lik Ad.lik
  refine prod_congr rfl fun j _ => ?_
  rcases s.1 j with _ | ⟨b, _ | _⟩ <;> rfl

lemma act_g0 {A : Tests Y V Λ Ξ} (hA : Ok A) : ∀ j b, 0 < A.act.g j b := fun j b => hA.g0 j b.1 b.2
lemma act_g1 {A : Tests Y V Λ Ξ} (hA : Ok A) : ∀ j b, A.act.g j b < 1 := fun j b => hA.g1 j b.1 b.2

lemma lik_nonneg {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (s : St ι J (V × Λ)) (ξ : Ξ) : 0 ≤ lik S ρ A (alp A) (bet A) s ξ := by
  unfold lik
  refine prod_nonneg fun j _ => ?_
  split
  · exact zero_le_one
  · exact mul_nonneg (div_nonneg (div_nonneg (hA.pa _ _ _ _) (hA.P0 _ _ _).le) (hA.g0 _ _ _).le)
      (Ad.Inter.nI_pos hρ _ _ _ _ _).le
  · exact div_nonneg (div_nonneg (hA.pr _ _ _ _) (hA.P0 _ _ _).le) (sub_nonneg.2 (hA.g1 _ _ _).le)

lemma lik_upd_self {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (ξ : β → Ξ) (B : β) (j : J) (a : V) (s : St ι J (V × Λ)) (hs : s.1 j = none) (o : Shown Λ ι) :
    lik S ρ A (alp A) (bet A) (upd Y B (some (B, j, a) : Option (β × J × V)) o s) (ξ B) =
      lik S ρ A (alp A) (bet A) s (ξ B) * kd S ρ A ξ (some (B, j, a) : Option (β × J × V)) o := by
  obtain ⟨-, -, -, hl⟩ := Ad.specLik Y ρ A.act hρ (act_g0 hA) (act_g1 hA)
  rcases o with ⟨_ | l, ⟨_ | _, z⟩⟩
  · rw [upd_self_nolab]; simp [kd]
  · rw [upd_self_nolab]; simp [kd]
  · obtain ⟨-, -, hup⟩ := hl (fun j b _ => alp A j b (ξ B)) (fun j b _ => bet A j b (ξ B))
    rw [upd_self_rej, lik_eq_ad, lik_eq_ad, (hup s j (a, l) hs (S.x (ξ B))).2, kd_some]
    all_goals simp [kl, alp, bet, Tests.act]
  · obtain ⟨-, -, hup⟩ := hl (fun j b _ => alp A j b (ξ B)) (fun j b _ => bet A j b (ξ B))
    rw [upd_self_acc, lik_eq_ad, lik_eq_ad, (hup s j (a, l) hs (S.x (ξ B))).1 z, kd_some]
    simp only [kl, alp, if_true, accU, Tests.act]
    rw [Ad.Inter.nI_merge]

theorem Dx_eq {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A) (ξ : β → Ξ)
    {ch : ∀ t, Past A₀ Λ ι t → Move β J V} (hLeg : Legal ch) :
    ∀ T (h : Past A₀ Λ ι T), Dx S ρ A ξ ch T h =
      ENNReal.ofReal (∏ B, lik S ρ A (alp A) (bet A) (stB Y ch B T h) (ξ B))
  | 0, h => by
    obtain ⟨-, -, -, hl⟩ := Ad.specLik Y ρ A.act hρ (act_g0 hA) (act_g1 hA)
    have e : ∀ B, lik S ρ A (alp A) (bet A) (init ι J (V × Λ)) (ξ B) = 1 := fun B => by
      rw [lik_eq_ad]; exact (hl _ _).1 _
    simp [Dx, stB, e]
  | T + 1, p => by
    change Dx S ρ A ξ ch T p.1 * ENNReal.ofReal (kd S ρ A ξ (ch T p.1) p.2) = ENNReal.ofReal
      (∏ B, lik S ρ A (alp A) (bet A) (upd Y B (ch T p.1) p.2 (stB Y ch B T p.1)) (ξ B))
    rw [Dx_eq hρ hA ξ hLeg T p.1]
    have hl0 := fun B s => lik_nonneg (S := S) hρ hA (Y := Y) s (ξ B)
    rcases hc : (ch T p.1 : Option (β × J × V)) with _ | ⟨B0, j, a⟩
    · rw [kd_none, ENNReal.ofReal_one, mul_one]
      congr 1
    · have hfree := free_of_legal (Y := Y) hLeg hc
      rw [← Finset.mul_prod_erase _ _ (mem_univ B0), ← Finset.mul_prod_erase _ _ (mem_univ B0)]
      have e : ∏ B ∈ univ.erase B0, lik S ρ A (alp A) (bet A)
          (upd Y B (some (B0, j, a) : Option (β × J × V)) p.2 (stB Y ch B T p.1)) (ξ B) =
          ∏ B ∈ univ.erase B0, lik S ρ A (alp A) (bet A) (stB Y ch B T p.1) (ξ B) :=
        prod_congr rfl fun B hB => by rw [upd_other (Ne.symm (ne_of_mem_erase hB))]
      rw [e, lik_upd_self hρ hA ξ B0 j a _ hfree p.2,
        ← ENNReal.ofReal_mul (mul_nonneg (hl0 B0 _) (prod_nonneg fun B _ => hl0 B _))]
      congr 1; ring

lemma sum_weights (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    {ch : ∀ t, Past A₀ Λ ι t → Move β J V} (hLeg : Legal ch) (T : ℕ) (h : Past A₀ Λ ι T) (c : ℝ≥0∞) :
    ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (c * Dx S ρ A ξ ch T h) =
      c * ENNReal.ofReal (∏ B, Rp S ρ A (stB Y ch B T h)) := by
  have hl0 := fun s ξ => lik_nonneg (S := S) hρ hA (Y := Y) s ξ
  simp only [Dx_eq hρ hA _ hLeg T h]
  have e : ∀ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (c * ENNReal.ofReal
      (∏ B, lik S ρ A (alp A) (bet A) (stB Y ch B T h) (ξ B))) =
      c * ENNReal.ofReal ((∏ B, S.w (ξ B)) *
        ∏ B, lik S ρ A (alp A) (bet A) (stB Y ch B T h) (ξ B)) := fun ξ => by
    rw [ENNReal.ofReal_mul (prod_nonneg fun B _ => S.w_nonneg _)]; ring
  simp only [e]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun ξ _ => mul_nonneg
    (prod_nonneg fun B _ => S.w_nonneg _) (prod_nonneg fun B _ => hl0 _ _)]
  congr 2
  simp only [Rp, Dens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun ξ _ => Finset.prod_mul_distrib.symm

theorem proc_lint (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (μ : Measure A₀) [IsFiniteMeasure μ] {ch : ∀ t, Past A₀ Λ ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch) (T : ℕ) {f : Past A₀ Λ ι T → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ h, f h ∂(process S ρ A μ ch hch T) =
      ∫⁻ h, f h * ENNReal.ofReal (∏ B, Rp S ρ A (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T) := by
  unfold process
  rw [lintegral_finset_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, law_dens hρ hA _ μ ch hch T f hf]
  have hm : ∀ ξ : β → Ξ, Measurable fun h => ENNReal.ofReal (∏ B, S.w (ξ B)) *
      (f h * Dx S ρ A ξ ch T h) := fun ξ =>
    (hf.mul (measurable_Dx hρ A _ ch hch T)).const_mul _
  calc ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) *
        ∫⁻ h, f h * Dx S ρ A ξ ch T h ∂(run μ (K0 A ch hch) T)
      = ∑ ξ : β → Ξ, ∫⁻ h, ENNReal.ofReal (∏ B, S.w (ξ B)) *
          (f h * Dx S ρ A ξ ch T h) ∂(run μ (K0 A ch hch) T) :=
        sum_congr rfl fun ξ _ =>
          (lintegral_const_mul _ (hf.mul (measurable_Dx hρ A ξ ch hch T))).symm
    _ = ∫⁻ h, ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) *
          (f h * Dx S ρ A ξ ch T h) ∂(run μ (K0 A ch hch) T) :=
        (lintegral_finsetSum _ fun ξ _ => hm ξ).symm
    _ = _ := lintegral_congr fun h => sum_weights S hρ hA hLeg T h (f h)

theorem proc_apply (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (μ : Measure A₀) [IsFiniteMeasure μ] {ch : ∀ t, Past A₀ Λ ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch) (T : ℕ) {E : Set (Past A₀ Λ ι T)}
    (hE : MeasurableSet E) :
    process S ρ A μ ch hch T E = ((run μ (K0 A ch hch) T).withDensity
      fun h => ENNReal.ofReal (∏ B, Rp S ρ A (stB Y ch B T h))) E := by
  rw [withDensity_apply _ hE, ← lintegral_indicator_one hE,
    proc_lint S hρ hA μ hch hLeg T (measurable_one.indicator hE), ← lintegral_indicator hE]
  refine lintegral_congr fun h => ?_
  by_cases hh : h ∈ E <;> simp [hh]

lemma Rp_nonneg {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (s : St ι J (V × Λ)) : 0 ≤ Rp S ρ A s :=
  sum_nonneg fun c _ => mul_nonneg (S.w_nonneg c) (lik_nonneg hρ hA s _)

lemma Rp_init (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A) :
    Rp S ρ A (init ι J (V × Λ)) = 1 := by
  obtain ⟨-, -, -, hl⟩ := Ad.specLik Y ρ A.act hρ (act_g0 hA) (act_g1 hA)
  have e : ∀ ξ, lik S ρ A (alp A) (bet A) (init ι J (V × Λ)) ξ = 1 := fun ξ => by
    rw [lik_eq_ad]; exact (hl _ _).1 _
  change ∑ ξ, S.w ξ * lik S ρ A (alp A) (bet A) (init ι J (V × Λ)) ξ = 1
  simp only [e, mul_one, S.sum_w]

lemma Rp_meas (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (d : Dst J (V × Λ)) : Measurable fun y => Rp S ρ A (d, y) := by
  obtain ⟨-, -, -, hl⟩ := Ad.specLik Y ρ A.act hρ (act_g0 hA) (act_g1 hA)
  change Measurable fun y => ∑ ξ, S.w ξ * lik S ρ A (alp A) (bet A) (d, y) ξ
  simp only [lik_eq_ad]
  exact Finset.measurable_sum _ fun c _ =>
    ((hl (fun j b _ => alp A j b c) (fun j b _ => bet A j b c)).2.1 d (S.x c)).const_mul _

theorem Rp_sup (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A) :
    Sup A (Rp S ρ A) := by
  obtain ⟨-, -, hn, hl⟩ := Ad.specLik Y ρ A.act hρ (act_g0 hA) (act_g1 hA)
  have hacc : ∀ (s : St ι J (V × Λ)) j b, s.1 j = none → ∀ z, Rp S ρ A (accU Y s j b z) =
      ∑ c, S.w c * lik S ρ A (alp A) (bet A) s c * (alp A j b c / A.g j b.1 b.2) *
        nI ρ A.act j b (accU Y s j b z).2 (S.x c) := fun s j b hs z => by
    change ∑ c, S.w c * lik S ρ A (alp A) (bet A) (accU Y s j b z) c = _
    refine sum_congr rfl fun c _ => ?_
    rw [lik_eq_ad, lik_eq_ad, ((hl (fun j b _ => alp A j b c) (fun j b _ => bet A j b c)).2.2 s j b
      hs (S.x c)).1 z]
    simp only [Tests.act]; ring
  have hrej : ∀ (s : St ι J (V × Λ)) j b, s.1 j = none → Rp S ρ A (rejU s j b) =
      ∑ c, S.w c * lik S ρ A (alp A) (bet A) s c * (bet A j b c / (1 - A.g j b.1 b.2)) :=
    fun s j b hs => by
      change ∑ c, S.w c * lik S ρ A (alp A) (bet A) (rejU s j b) c = _
      refine sum_congr rfl fun c _ => ?_
      rw [lik_eq_ad, lik_eq_ad, ((hl (fun j b _ => alp A j b c) (fun j b _ => bet A j b c)).2.2 s j b
        hs (S.x c)).2]
      simp only [Tests.act]; ring
  have hint : ∀ (s : St ι J (V × Λ)) j b, s.1 j = none →
      Integrable (fun z => Rp S ρ A (accU Y s j b z)) (gaussian ι) := fun s j b hs => by
    simp only [hacc s j b hs]
    exact integrable_finset_sum _ fun c _ => ((hn s j b (S.x c)).1.const_mul _)
  refine ⟨fun d => Rp_meas S hρ hA d, hint, fun s j a hs => ?_⟩
  rw [one_mul, EstepL]
  have eS : ∀ l, Estep A.act (Rp S ρ A) s j (a, l) =
      ∑ c, S.w c * lik S ρ A (alp A) (bet A) s c * ((A.pa j a l c + A.pr j a l c) / A.P0 j a l) := by
    intro l
    rw [Estep]
    simp only [hacc s j (a, l) hs, hrej s j (a, l) hs]
    rw [integral_finset_sum _ fun c _ => ((hn s j (a, l) (S.x c)).1.const_mul _)]
    simp only [integral_const_mul, (hn s j (a, l) _).2, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have hg := hA.g0 j a l
    have hg' : 1 - A.g j a l ≠ 0 := by linarith [hA.g1 j a l]
    have hP := (hA.P0 j a l).ne'
    simp only [Tests.act, alp, bet]
    field_simp
  simp only [eS]
  calc ∑ l, A.P0 j a l * ∑ c, S.w c * lik S ρ A (alp A) (bet A) s c *
        ((A.pa j a l c + A.pr j a l c) / A.P0 j a l)
      = ∑ c, S.w c * lik S ρ A (alp A) (bet A) s c *
          ∑ l, A.P0 j a l * ((A.pa j a l c + A.pr j a l c) / A.P0 j a l) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun l _ => by ring
    _ = ∑ c, S.w c * lik S ρ A (alp A) (bet A) s c := by
        refine sum_congr rfl fun c _ => ?_
        have : ∑ l, A.P0 j a l * ((A.pa j a l c + A.pr j a l c) / A.P0 j a l) = 1 := by
          rw [← hA.tot j a c]
          exact sum_congr rfl fun l _ => by field_simp [(hA.P0 j a l).ne']
        rw [this, mul_one]
    _ ≤ Rp S ρ A s := le_rfl

lemma Rp_sim_pos (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ} (hA : Ok A)
    (s : St ι J (V × Λ)) : 0 < Rp S ρ A.simulated s := by
  have hpos : ∀ ξ, 0 < lik S ρ A.simulated (alp A.simulated) (bet A.simulated) s ξ := fun ξ => by
    unfold lik
    refine prod_pos fun j _ => ?_
    split
    · exact zero_lt_one
    · simp only [alp, Tests.simulated]
      exact mul_pos (div_pos (div_pos (mul_pos (hA.P0 _ _ _) (hA.g0 _ _ _)) (hA.P0 _ _ _))
        (hA.g0 _ _ _)) (Ad.Inter.nI_pos hρ _ _ _ _ _)
    · simp only [bet, Tests.simulated]
      exact div_pos (div_pos (mul_pos (hA.P0 _ _ _) (sub_pos.2 (hA.g1 _ _ _))) (hA.P0 _ _ _))
        (sub_pos.2 (hA.g1 _ _ _))
  obtain ⟨c, hc⟩ : ∃ c, 0 < S.w c := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h1 := S.sum_w
    have h2 : ∑ c, S.w c ≤ 0 := sum_nonpos fun c _ => h c
    linarith
  exact sum_pos' (fun c _ => mul_nonneg (S.w_nonneg c) (hpos _).le)
    ⟨c, mem_univ c, mul_pos hc (hpos _)⟩

end Mldsa.LawG.Lb.Inter
