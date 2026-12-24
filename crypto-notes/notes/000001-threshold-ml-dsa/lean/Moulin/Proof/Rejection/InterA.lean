import Moulin.Proof.Outcomes.InterCut
import Moulin.Proof.Outcomes.InterSup
open Shared
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Moulin.Proof.Outcomes.Blocks
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes Moulin.Proof.Outcomes.InterD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]

noncomputable def respondB (ρ : ℝ) (A : β → ActsD Y V D) (x : β → ι → ℝ) (m : Move β J V) : Measure (ObsD D ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (none, 0)
  | some m => stepD ρ (A m.1) m.2.1 m.2.2 (x m.1)
noncomputable def procB (S : Src Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (μ : Measure A₀)
    (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) : Measure (HsD A₀ D ι T) :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) •
    Mldsa.Renyi.law μ (fun t => stepK (respondB ρ A fun B => S.x (ξ B)) (ch t) (hch t)) T
noncomputable def baseB (A : β → ActsD Y V D) (ρ : ℝ) (Smax cap : β → ℝ) (m : Move β J V) : Measure (ObsL D ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (none, (false, 0))
  | some m => baseL (A m.1) ρ (Smax m.1) (cap m.1) (some m : Option (β × J × V))
noncomputable def K0B (A : β → ActsD Y V D) (ρ : ℝ) (Smax cap : β → ℝ) (ch : ∀ t, HsD A₀ D ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (t : ℕ) : Kernel (HsL A₀ D ι t) (ObsL D ι) :=
  stepK (baseB A ρ Smax cap) (fun h => ch t (projH t h)) ((hch t).comp (measurable_projH t))
lemma K0B_apply (A : β → ActsD Y V D) (ρ : ℝ) (Smax cap : β → ℝ) (ch : ∀ t, HsD A₀ D ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (t : ℕ) (h : HsL A₀ D ι t) :
    K0B A ρ Smax cap ch hch t h = baseB A ρ Smax cap (ch t (projH t h)) := rfl
noncomputable def kdB (ρ : ℝ) (L' : β → Acts Y (V × D)) (al be : β → J → V × D → (ι → ℝ) → ℝ)
    (x : β → ι → ℝ) (m : Move β J V) (o : ObsL D ι) : ℝ :=
  match (m : Option (β × J × V)) with
  | none => 1
  | some m => kdL ρ (L' m.1) (al m.1) (be m.1) x (some m : Option (β × J × V)) o
variable {ρ : ℝ} {Smax cap : β → ℝ} {A A' : β → ActsD Y V D} {L' : β → Acts Y (V × D)}
  {al be : β → J → V × D → (ι → ℝ) → ℝ}
lemma K0B_finite (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (ch : ∀ t, HsD A₀ D ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (t : ℕ) : IsFiniteKernel (K0B A ρ Smax cap ch hch t) :=
  stepK_finite _ (fun m => by
    rcases hm : (m : Option (β × J × V)) with _ | m'
    · simp [baseB]
    · exact (baseL_univ (h0 m'.1) (hpos m'.1) (hlt m'.1) _).le) _ _
lemma respondB_univ (hp0 : ∀ B j a d x, 0 ≤ (A' B).p j a d x) (hp1 : ∀ B j a x, ∑ d, (A' B).p j a d x ≤ 1)
    (x : β → ι → ℝ) (m : Move β J V) : respondB ρ A' x m Set.univ = 1 := by
  rcases hm : (m : Option (β × J × V)) with _ | m'
  · simp [respondB]
  · exact respondD_univ (ρ := ρ) (hp0 m'.1) (hp1 m'.1) x (some m' : Option (β × J × V))
lemma measurable_kdB (hρ : ρ ^ 2 < 1) (x : β → ι → ℝ) (m : Move β J V) :
    Measurable fun o : ObsL D ι => kdB ρ L' al be x m o := by
  rcases hm : (m : Option (β × J × V)) with _ | m'
  · exact measurable_const
  · exact measurable_kdL (L' := L' m'.1) (al := al m'.1) (be := be m'.1) hρ x (some m' : Option (β × J × V))
theorem dens_stepB (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hW : ∀ B, Wts (A B) (A' B) (L' B) (al B) (be B)) (x : β → ι → ℝ)
    (m : Move β J V) {f : ObsD D ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ o, f o ∂(respondB ρ A' x m) =
      ∫⁻ o, f (proj o) * ENNReal.ofReal (kdB ρ L' al be x m o) ∂(baseB A ρ Smax cap m) := by
  rcases hm : (m : Option (β × J × V)) with _ | m'
  · simp only [baseB, respondB, kdB]
    rw [lintegral_dirac, lintegral_dirac]
    simp [proj]
  · exact dens_step (Smax := Smax m'.1) (cap := cap m'.1) hρ (h0 m'.1) (hpos m'.1) (hlt m'.1) (hW m'.1) x
      (some m' : Option (β × J × V)) hf
theorem supProdB (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (μ : Measure A₀) [IsProbabilityMeasure μ]
    {ch : ∀ t, HsD A₀ D ι t → Move β J V} (hch : ∀ t, Measurable (ch t))
    (Φ : β → St ι J (V × D) → ℝ) {c : ℝ} (hc : 1 ≤ c) (hΦ0 : ∀ B s, 0 ≤ Φ B s)
    (hm : ∀ B dd, Measurable fun y => Φ B (dd, y))
    (hstep : ∀ t (h : HsL A₀ D ι t) B j a,
      ch t (projH t h) = (some (B, j, a) : Option (β × J × V)) →
      (∀ d, Integrable (fun z => Φ B (accU Y (stL Y ch B t h) j (a, d) z)) (γ ι)) ∧
      (A B).EstepD ρ (Smax B) (cap B) (Φ B) (stL Y ch B t h) j a ≤ c * Φ B (stL Y ch B t h)) :
    ∀ T, ∫⁻ h, ENNReal.ofReal (∏ B, Φ B (stL Y ch B T h))
        ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) ≤
      ENNReal.ofReal c ^ T * ENNReal.ofReal (∏ B, Φ B (init ι J (V × D)))
  | 0 => by
    change ∫⁻ _h : A₀, ENNReal.ofReal (∏ B, Φ B (init ι J (V × D))) ∂μ ≤ ENNReal.ofReal c ^ 0 * _
    rw [lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
  | T + 1 => by
    have hKf : ∀ t, IsFiniteKernel (K0B A ρ Smax cap ch hch t) := fun t =>
      K0B_finite h0 hpos hlt ch hch t
    have := Mldsa.Renyi.finite_law μ (K0B A ρ Smax cap ch hch) T
    have hmP : ∀ t, Measurable fun h : HsL A₀ D ι t => ENNReal.ofReal (∏ B, Φ B (stL Y ch B t h)) :=
      fun t => (Finset.measurable_prod _ fun B _ => meas_stateL Y ch hch B t (hm B)).ennreal_ofReal
    have hF : Measurable fun z : HsL A₀ D ι T × ObsL D ι =>
        ENNReal.ofReal (∏ B, Φ B (stL Y ch B (T + 1) z)) := hmP (T + 1)
    change ∫⁻ z, ENNReal.ofReal (∏ B, Φ B (stL Y ch B (T + 1) z))
      ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T ⊗ₘ K0B A ρ Smax cap ch hch T) ≤ _
    rw [Measure.lintegral_compProd hF]
    have hc1 : 1 ≤ ENNReal.ofReal c := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc
    have inner : ∀ a : HsL A₀ D ι T, ∫⁻ o, ENNReal.ofReal (∏ B, Φ B (stL Y ch B (T + 1) (a, o)))
        ∂(K0B A ρ Smax cap ch hch T a) ≤
        ENNReal.ofReal c * ENNReal.ofReal (∏ B, Φ B (stL Y ch B T a)) := by
      intro a
      rw [K0B_apply]
      rcases hcm : (ch T (projH T a) : Option (β × J × V)) with _ | ⟨B0, j, a'⟩
      · have hd : Measurable fun o : ObsL D ι =>
            ENNReal.ofReal (∏ B, Φ B (stL Y ch B (T + 1) (a, o))) := hF.comp measurable_prodMk_left
        change ∫⁻ o, _ ∂(Measure.dirac ((none, (false, 0)) : ObsL D ι)) ≤ _
        rw [lintegral_dirac' _ hd]
        have e : ∀ B, stL Y ch B (T + 1) ((a, ((none, (false, 0)) : ObsL D ι)) : HsL A₀ D ι T × ObsL D ι) =
            stL Y ch B T a := fun B => by rw [stL_succ, hcm, labm_none, upd_none]
        simp only [e]
        exact le_mul_of_one_le_left zero_le hc1
      · obtain ⟨hi, hle⟩ := hstep T a B0 j a' hcm
        set s0 := stL Y ch B0 T a
        have e : ∀ o : ObsL D ι, ENNReal.ofReal (∏ B, Φ B (stL Y ch B (T + 1) (a, o))) =
            ENNReal.ofReal (Φ B0 (upd Y B0 (labm (some (B0, j, a') : Move β J V) o.1) o.2 s0)) *
              ENNReal.ofReal (∏ B ∈ univ.erase B0, Φ B (stL Y ch B T a)) := fun o => by
          rw [← ENNReal.ofReal_mul (hΦ0 _ _), ← Finset.mul_prod_erase _ _ (mem_univ B0)]
          congr 2
          · rw [stL_succ, hcm]
          · refine prod_congr rfl fun B hB => ?_
            rw [stL_succ, hcm, upd_labm_other (ne_of_mem_erase hB)]
        simp only [e]
        refine (lintegral_mul_const _ (measurable_updL s0 B0 _ (hm B0))).trans_le ?_
        refine (congrArg (· * ENNReal.ofReal (∏ B ∈ univ.erase B0, Φ B (stL Y ch B T a)))
          (lint_updL (h0 B0) (hpos B0) (hlt B0) s0 B0 j a' (hΦ0 B0) (hm B0) hi)).trans_le ?_
        rw [← Finset.mul_prod_erase _ _ (mem_univ B0), ENNReal.ofReal_mul (hΦ0 _ _), ← mul_assoc,
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ c by linarith)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl
    calc ∫⁻ a, ∫⁻ o, ENNReal.ofReal (∏ B, Φ B (stL Y ch B (T + 1) (a, o))) ∂(K0B A ρ Smax cap ch hch T a)
          ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T)
        ≤ ∫⁻ a, ENNReal.ofReal c * ENNReal.ofReal (∏ B, Φ B (stL Y ch B T a))
          ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) := lintegral_mono inner
      _ = ENNReal.ofReal c * ∫⁻ a, ENNReal.ofReal (∏ B, Φ B (stL Y ch B T a))
          ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) := lintegral_const_mul _ (hmP T)
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c ^ T * ENNReal.ofReal (∏ B, Φ B (init ι J (V × D)))) :=
          by gcongr; exact supProdB h0 hpos hlt μ hch Φ hc hΦ0 hm hstep T
      _ = _ := by ring

noncomputable def DxB (ρ : ℝ) (L' : β → Acts Y (V × D)) (al be : β → J → V × D → (ι → ℝ) → ℝ)
    (x : β → ι → ℝ) (ch : ∀ t, HsD A₀ D ι t → Move β J V) : ∀ t, HsL A₀ D ι t → ℝ≥0∞
  | 0 => fun _ => 1
  | t + 1 => fun h : HsL A₀ D ι t × ObsL D ι =>
      DxB ρ L' al be x ch t h.1 * ENNReal.ofReal (kdB ρ L' al be x (ch t (projH t h.1)) h.2)

lemma measurable_kdB2 (hρ : ρ ^ 2 < 1) (x : β → ι → ℝ) :
    Measurable fun p : Move β J V × ObsL D ι => kdB ρ L' al be x p.1 p.2 :=
  measurable_from_prod_countable_right fun m => measurable_kdB hρ x m

lemma measurable_DxB (hρ : ρ ^ 2 < 1) (x : β → ι → ℝ) (ch : ∀ t, HsD A₀ D ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) : ∀ t, Measurable (DxB ρ L' al be x ch t)
  | 0 => measurable_const
  | t + 1 => by
    show Measurable fun h : HsL A₀ D ι t × ObsL D ι =>
      DxB ρ L' al be x ch t h.1 * ENNReal.ofReal (kdB ρ L' al be x (ch t (projH t h.1)) h.2)
    exact ((measurable_DxB hρ x ch hch t).comp measurable_fst).mul
      ((measurable_kdB2 hρ x).comp ((((hch t).comp (measurable_projH t)).comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal

theorem law_densB (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hW : ∀ B, Wts (A B) (A' B) (L' B) (al B) (be B)) (hp0 : ∀ B j a d x, 0 ≤ (A' B).p j a d x)
    (hp1 : ∀ B j a x, ∑ d, (A' B).p j a d x ≤ 1) (x : β → ι → ℝ) (μ : Measure A₀) [IsFiniteMeasure μ]
    (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) :
    ∀ T (f : HsD A₀ D ι T → ℝ≥0∞), Measurable f →
      ∫⁻ h, f h ∂(Mldsa.Renyi.law μ (fun t => stepK (respondB ρ A' x) (ch t) (hch t)) T) =
        ∫⁻ h, f (projH T h) * DxB ρ L' al be x ch T h ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T)
  | 0, f, _ => by
    simp only [Mldsa.Renyi.law, DxB, projH, mul_one]
    rfl
  | T + 1, f, hf => by
    have hRf : ∀ t, IsFiniteKernel (stepK (respondB ρ A' x) (ch t) (hch t)) := fun t =>
      stepK_finite _ (fun m => (respondB_univ hp0 hp1 x m).le) _ _
    have hKf : ∀ t, IsFiniteKernel (K0B A ρ Smax cap ch hch t) := fun t =>
      K0B_finite h0 hpos hlt ch hch t
    have := Mldsa.Renyi.finite_law μ (fun t => stepK (respondB ρ A' x) (ch t) (hch t)) T
    have := Mldsa.Renyi.finite_law μ (K0B A ρ Smax cap ch hch) T
    have hf' : Measurable fun z : HsD A₀ D ι T × ObsD D ι => f z := hf
    have hD : Measurable fun z : HsL A₀ D ι T × ObsL D ι =>
        f (projH (T + 1) z) * DxB ρ L' al be x ch (T + 1) z :=
      (hf.comp (measurable_projH (T + 1))).mul (measurable_DxB hρ x ch hch (T + 1))
    change ∫⁻ z, f z ∂(Mldsa.Renyi.law μ (fun t => stepK (respondB ρ A' x) (ch t) (hch t)) T ⊗ₘ
        stepK (respondB ρ A' x) (ch T) (hch T)) =
      ∫⁻ z, f (projH (T + 1) z) * DxB ρ L' al be x ch (T + 1) z
        ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T ⊗ₘ K0B A ρ Smax cap ch hch T)
    rw [Measure.lintegral_compProd hf', Measure.lintegral_compProd hD]
    have hG : Measurable fun a : HsD A₀ D ι T =>
        ∫⁻ b, f (a, b) ∂(stepK (respondB ρ A' x) (ch T) (hch T) a) :=
      hf'.lintegral_kernel_prod_right'
    rw [law_densB hρ h0 hpos hlt hW hp0 hp1 x μ ch hch T _ hG]
    refine lintegral_congr fun h => ?_
    have hmb : Measurable fun o : ObsL D ι =>
        f (projH T h, proj o) * ENNReal.ofReal (kdB ρ L' al be x (ch T (projH T h)) o) :=
      (hf'.comp (measurable_const.prodMk measurable_proj)).mul (measurable_kdB hρ x _).ennreal_ofReal
    have hstep := dens_stepB (Smax := Smax) (cap := cap) hρ h0 hpos hlt hW x (ch T (projH T h))
      (f := fun o => f (projH T h, o))
      (show Measurable fun o : ObsD D ι => f (projH T h, o) from hf'.comp measurable_prodMk_left)
    calc (∫⁻ b, f (projH T h, b) ∂(stepK (respondB ρ A' x) (ch T) (hch T) (projH T h))) *
          DxB ρ L' al be x ch T h
        = (∫⁻ o, f (projH T h, proj o) * ENNReal.ofReal (kdB ρ L' al be x (ch T (projH T h)) o)
            ∂(baseB A ρ Smax cap (ch T (projH T h)))) * DxB ρ L' al be x ch T h :=
          congrArg (fun t => t * DxB ρ L' al be x ch T h) hstep
      _ = ∫⁻ o, f (projH T h, proj o) * ENNReal.ofReal (kdB ρ L' al be x (ch T (projH T h)) o) *
            DxB ρ L' al be x ch T h ∂(baseB A ρ Smax cap (ch T (projH T h))) :=
          (lintegral_mul_const _ hmb).symm
      _ = ∫⁻ o, f (projH T h, proj o) * (DxB ρ L' al be x ch T h *
            ENNReal.ofReal (kdB ρ L' al be x (ch T (projH T h)) o))
            ∂(baseB A ρ Smax cap (ch T (projH T h))) :=
          lintegral_congr fun o => by ring

lemma prod_stepB (hL : SpecLik ι J (V × D)) (hρ : ρ ^ 2 < 1) (hg0' : ∀ B j b, 0 < (L' B).g j b)
    (hg1' : ∀ B j b, (L' B).g j b < 1) (x : β → ι → ℝ) (m : Move β J V) (o : ObsL D ι)
    (sB : β → St ι J (V × D))
    (hfree : ∀ B j a, (m : Option (β × J × V)) = some (B, j, a) → (sB B).1 j = none) :
    (∏ B, lik ρ (L' B) (al B) (be B) (sB B) (x B)) * kdB ρ L' al be x m o =
      ∏ B, lik ρ (L' B) (al B) (be B) (upd Y B (labm m o.1) o.2 (sB B)) (x B) := by
  rcases hc : (m : Option (β × J × V)) with _ | ⟨B0, j, a⟩
  · rw [show kdB ρ L' al be x (none : Option (β × J × V)) o = 1 from rfl, mul_one]
    refine prod_congr rfl fun B _ => ?_
    rw [labm_none, upd_none]
  · rcases o with ⟨_ | d, o⟩
    · rw [show kdB ρ L' al be x (some (B0, j, a) : Option (β × J × V)) (none, o) = 1 from rfl, mul_one]
      refine prod_congr rfl fun B _ => ?_
      rw [labm_some_none, upd_none]
    · have hs := hfree B0 j a hc
      rw [← Finset.mul_prod_erase _ _ (mem_univ B0), ← Finset.mul_prod_erase _ _ (mem_univ B0)]
      have e : ∏ B ∈ univ.erase B0, lik ρ (L' B) (al B) (be B)
          (upd Y B (labm (some (B0, j, a) : Move β J V) (some d)) o (sB B)) (x B) =
          ∏ B ∈ univ.erase B0, lik ρ (L' B) (al B) (be B) (sB B) (x B) :=
        prod_congr rfl fun B hB => by
          rw [labm_some, upd_other (Ne.symm (ne_of_mem_erase hB))]
      rw [e, labm_some, likL_upd hL hρ (hg0' B0) (hg1' B0) x B0 j a d _ hs o]
      simp only [kdB]
      ring

theorem DxB_eq (hL : SpecLik ι J (V × D)) (hρ : ρ ^ 2 < 1) (hg0' : ∀ B j b, 0 < (L' B).g j b)
    (hg1' : ∀ B j b, (L' B).g j b < 1) (hal : ∀ B j b x, 0 ≤ al B j b x) (hbe : ∀ B j b x, 0 ≤ be B j b x)
    (x : β → ι → ℝ) {ch : ∀ t, HsD A₀ D ι t → Move β J V} (hLeg : LegalD ch) :
    ∀ T (h : HsL A₀ D ι T), DxB ρ L' al be x ch T h =
      ENNReal.ofReal (∏ B, lik ρ (L' B) (al B) (be B) (stL Y ch B T h) (x B))
  | 0, h => by
    have hl := fun B => ((hL Y ρ (L' B) hρ (hg0' B) (hg1' B)).2.2.2 (al B) (be B)).1
    simp [DxB, stL, hl]
  | T + 1, p => by
    change DxB ρ L' al be x ch T p.1 * ENNReal.ofReal (kdB ρ L' al be x (ch T (projH T p.1)) p.2) =
      ENNReal.ofReal (∏ B, lik ρ (L' B) (al B) (be B)
        (upd Y B (labm (ch T (projH T p.1)) p.2.1) p.2.2 (stL Y ch B T p.1)) (x B))
    rw [DxB_eq hL hρ hg0' hg1' hal hbe x hLeg T p.1]
    have hl0 : ∀ B, 0 ≤ lik ρ (L' B) (al B) (be B) (stL Y ch B T p.1) (x B) := fun B =>
      lik_nonnegL hρ (hg0' B) (hg1' B) (hal B) (hbe B) _ _
    have hk0 : 0 ≤ kdB ρ L' al be x (ch T (projH T p.1)) p.2 := by
      rcases hc : (ch T (projH T p.1) : Option (β × J × V)) with _ | ⟨B0, j, a⟩
      · exact zero_le_one
      · rcases p with ⟨p, od, _ | _, z⟩
        · rcases od with _ | d
          · exact zero_le_one
          · exact div_nonneg (hbe _ _ _ _) (sub_nonneg.2 (hg1' _ _ _).le)
        · rcases od with _ | d
          · exact zero_le_one
          · exact mul_nonneg (div_nonneg (hal _ _ _ _) (hg0' _ _ _).le) (nI_pos hρ _ _ _ _ _).le
    rw [← ENNReal.ofReal_mul (prod_nonneg fun B _ => hl0 B),
      prod_stepB hL hρ hg0' hg1' x _ p.2 (fun B => stL Y ch B T p.1)
        (fun B j a hc => free_of_legalL hLeg hc)]

lemma sum_weightsB (hL : SpecLik ι J (V × D)) (S : Src Ξ ι) (hρ : ρ ^ 2 < 1)
    (hg0' : ∀ B j b, 0 < (L' B).g j b) (hg1' : ∀ B j b, (L' B).g j b < 1) (hal : ∀ B j b x, 0 ≤ al B j b x)
    (hbe : ∀ B j b x, 0 ≤ be B j b x) {ch : ∀ t, HsD A₀ D ι t → Move β J V} (hLeg : LegalD ch) (T : ℕ)
    (h : HsL A₀ D ι T) (c : ℝ≥0∞) :
    ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (c * DxB ρ L' al be (fun B => S.x (ξ B)) ch T h) =
      c * ENNReal.ofReal (∏ B, Dens S ρ (L' B) (al B) (be B) (stL Y ch B T h)) := by
  have hl0 := fun B s x => lik_nonnegL (Y := Y) (V := V) (D := D) (L' := L' B) (al := al B) (be := be B)
    hρ (hg0' B) (hg1' B) (hal B) (hbe B) s x
  simp only [DxB_eq hL hρ hg0' hg1' hal hbe _ hLeg T h]
  have e : ∀ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (c * ENNReal.ofReal
      (∏ B, lik ρ (L' B) (al B) (be B) (stL Y ch B T h) (S.x (ξ B)))) =
      c * ENNReal.ofReal ((∏ B, S.w (ξ B)) *
        ∏ B, lik ρ (L' B) (al B) (be B) (stL Y ch B T h) (S.x (ξ B))) := fun ξ => by
    rw [ENNReal.ofReal_mul (prod_nonneg fun B _ => S.w_nonneg _)]; ring
  simp only [e]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun ξ _ => mul_nonneg
    (prod_nonneg fun B _ => S.w_nonneg _) (prod_nonneg fun B _ => hl0 _ _ _)]
  congr 2
  simp only [Dens, Src.Ex]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun ξ _ => Finset.prod_mul_distrib.symm

theorem procB_lint (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d)
    (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d) (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hW : ∀ B, Wts (A B) (A' B) (L' B) (al B) (be B))
    (hp0 : ∀ B j a d x, 0 ≤ (A' B).p j a d x) (hp1 : ∀ B j a x, ∑ d, (A' B).p j a d x ≤ 1) (S : Src Ξ ι)
    (μ : Measure A₀) [IsFiniteMeasure μ] {ch : ∀ t, HsD A₀ D ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (hLeg : LegalD ch) (T : ℕ) {f : HsD A₀ D ι T → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ h, f h ∂(procB S ρ A' μ ch hch T) =
      ∫⁻ h, f (projH T h) * ENNReal.ofReal (∏ B, Dens S ρ (L' B) (al B) (be B) (stL Y ch B T h))
        ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) := by
  have hg0' : ∀ B j b, 0 < (L' B).g j b := fun B j b => by rw [(hW B).g]; exact hpos B j b.1
  have hg1' : ∀ B j b, (L' B).g j b < 1 := fun B j b => by rw [(hW B).g]; exact hlt B j b.1
  have hL : SpecLik ι J (V × D) := specLik
  have hKf : ∀ t, IsFiniteKernel (K0B A ρ Smax cap ch hch t) := fun t =>
    K0B_finite h0 hpos hlt ch hch t
  unfold procB
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul,
    law_densB (Smax := Smax) (cap := cap) hρ h0 hpos hlt hW hp0 hp1 _ μ ch hch T f hf]
  have hm : ∀ ξ : β → Ξ, Measurable fun h => ENNReal.ofReal (∏ B, S.w (ξ B)) *
      (f (projH T h) * DxB ρ L' al be (fun B => S.x (ξ B)) ch T h) := fun ξ =>
    ((hf.comp (measurable_projH T)).mul (measurable_DxB hρ _ ch hch T)).const_mul _
  calc ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) *
        ∫⁻ h, f (projH T h) * DxB ρ L' al be (fun B => S.x (ξ B)) ch T h
          ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T)
      = ∑ ξ : β → Ξ, ∫⁻ h, ENNReal.ofReal (∏ B, S.w (ξ B)) *
          (f (projH T h) * DxB ρ L' al be (fun B => S.x (ξ B)) ch T h)
          ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) :=
        sum_congr rfl fun ξ _ => (lintegral_const_mul _
          ((hf.comp (measurable_projH T)).mul (measurable_DxB hρ _ ch hch T))).symm
    _ = ∫⁻ h, ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) *
          (f (projH T h) * DxB ρ L' al be (fun B => S.x (ξ B)) ch T h)
          ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) :=
        (lintegral_finsetSum _ fun ξ _ => hm ξ).symm
    _ = _ := lintegral_congr fun h =>
        sum_weightsB hL S hρ hg0' hg1' (fun B => (hW B).al0) (fun B => (hW B).be0) hLeg T h (f (projH T h))

theorem procB_apply (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d)
    (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d) (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hW : ∀ B, Wts (A B) (A' B) (L' B) (al B) (be B))
    (hp0 : ∀ B j a d x, 0 ≤ (A' B).p j a d x) (hp1 : ∀ B j a x, ∑ d, (A' B).p j a d x ≤ 1) (S : Src Ξ ι)
    (μ : Measure A₀) [IsFiniteMeasure μ] {ch : ∀ t, HsD A₀ D ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (hLeg : LegalD ch) (T : ℕ) {E : Set (HsD A₀ D ι T)}
    (hE : MeasurableSet E) :
    procB S ρ A' μ ch hch T E = ((Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T).withDensity
      fun h => ENNReal.ofReal (∏ B, Dens S ρ (L' B) (al B) (be B) (stL Y ch B T h))) (projH T ⁻¹' E) := by
  rw [withDensity_apply _ (measurable_projH T hE), ← lintegral_indicator_one hE,
    procB_lint (Smax := Smax) (cap := cap) hρ h0 hpos hlt hW hp0 hp1 S μ hch hLeg T
      (measurable_one.indicator hE),
    ← lintegral_indicator (measurable_projH T hE)]
  refine lintegral_congr fun h => ?_
  by_cases hh : projH T h ∈ E
  · simp [hh]
  · simp [hh]

theorem law_univB (hp0 : ∀ B j a d x, 0 ≤ (A' B).p j a d x)
    (hp1 : ∀ B j a x, ∑ d, (A' B).p j a d x ≤ 1) (x : β → ι → ℝ) (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) :
    ∀ T, Mldsa.Renyi.law μ (fun t => stepK (respondB ρ A' x) (ch t) (hch t)) T Set.univ = 1
  | 0 => by
    show μ Set.univ = 1
    exact measure_univ
  | T + 1 => by
    have hRf : ∀ t, IsFiniteKernel (stepK (respondB ρ A' x) (ch t) (hch t)) := fun t =>
      stepK_finite _ (fun m => (respondB_univ hp0 hp1 x m).le) _ _
    have := Mldsa.Renyi.finite_law μ (fun t => stepK (respondB ρ A' x) (ch t) (hch t)) T
    change (Mldsa.Renyi.law μ (fun t => stepK (respondB ρ A' x) (ch t) (hch t)) T ⊗ₘ
      stepK (respondB ρ A' x) (ch T) (hch T)) Set.univ = 1
    rw [Measure.compProd_apply MeasurableSet.univ]
    have e : ∀ a, stepK (respondB ρ A' x) (ch T) (hch T) a (Prod.mk a ⁻¹' Set.univ) = 1 := fun a => by
      rw [Set.preimage_univ, stepK_apply, respondB_univ hp0 hp1 x]
    simp only [e, lintegral_const, one_mul]
    exact law_univB hp0 hp1 x μ ch hch T

theorem procB_univ (hp0 : ∀ B j a d x, 0 ≤ (A' B).p j a d x)
    (hp1 : ∀ B j a x, ∑ d, (A' B).p j a d x ≤ 1) (S : Src Ξ ι) (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    procB S ρ A' μ ch hch T Set.univ = 1 := by
  unfold procB
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    law_univB hp0 hp1 _ μ ch hch T, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ => prod_nonneg fun B _ => S.w_nonneg _]
  have : ∑ ξ : β → Ξ, ∏ B, S.w (ξ B) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [S.sum_w]
  rw [this, ENNReal.ofReal_one]

theorem massB (hρ : ρ ^ 2 < 1) (h0 : ∀ B j a d, 0 ≤ (A B).g j a d) (hpos : ∀ B j a, 0 < ∑ d, (A B).g j a d)
    (hlt : ∀ B j a, ∑ d, (A B).g j a d < 1) (hp0 : ∀ B j a d x, 0 ≤ (A B).p j a d x)
    (hp1 : ∀ B j a x, ∑ d, (A B).p j a d x ≤ 1) (hshut : ∀ B j a d x, (A B).g j a d = 0 → (A B).p j a d x = 0)
    (hbe : ∀ B j b x, 0 ≤ (A B).beL ρ (Smax B) (cap B) j b x) (S : Src Ξ ι) (μ : Measure A₀)
    [IsProbabilityMeasure μ] {ch : ∀ t, HsD A₀ D ι t → Move β J V} (hch : ∀ t, Measurable (ch t))
    (hLeg : LegalD ch) (T : ℕ) :
    ∫⁻ h, ENNReal.ofReal (∏ B, RpL S ρ (Smax B) (cap B) (A B) (stL Y ch B T h))
      ∂(Mldsa.Renyi.law μ (K0B A ρ Smax cap ch hch) T) = 1 := by
  have := procB_apply (Smax := Smax) (cap := cap) hρ h0 hpos hlt (fun B => wts_real (h0 B) (hpos B) (hp0 B) (hshut B) (hbe B))
    hp0 hp1 S μ hch hLeg T MeasurableSet.univ
  rw [procB_univ hp0 hp1 S μ ch hch T, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at this
  exact this.symm

end Moulin.Proof.Outcomes.Blocks
