import Graupel.Proof.GLawGLInterProc
import Graupel.Proof.Rejection.AdInterSup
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

lemma measurable_accU (s : St ι J (V × Λ)) (j : J) (b : V × Λ) {Φ : St ι J (V × Λ) → ℝ}
    (hm : ∀ d, Measurable fun y => Φ (d, y)) : Measurable fun z => Φ (accU Y s j b z) := by
  have : Measurable fun z : ι → ℝ => merge (Y.I j) s.2 z := by
    refine Measurable.of_eval fun i => ?_
    simp only [merge]; split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  exact (hm _).comp this

lemma measurable_upd (s : St ι J (V × Λ)) (B : β) (j : J) (a : V) {Φ : St ι J (V × Λ) → ℝ}
    (hm : ∀ d, Measurable fun y => Φ (d, y)) :
    Measurable fun o : Shown Λ ι =>
      ENNReal.ofReal (Φ (upd Y B (some (B, j, a) : Option (β × J × V)) o s)) := by
  refine measurable_from_prod_countable_right fun lo => ?_
  rcases lo with _ | l
  · have e : (fun o : Response ι => ENNReal.ofReal (Φ (upd Y B (some (B, j, a) : Option (β × J × V))
        (((none : Option Λ), o) : Shown Λ ι) s))) = fun _ => ENNReal.ofReal (Φ s) := by
      funext o; rw [upd_self_nolab]
    rw [e]; exact measurable_const
  · have e : (fun o : Response ι => ENNReal.ofReal (Φ (upd Y B (some (B, j, a) : Option (β × J × V))
        (((some l : Option Λ), o) : Shown Λ ι) s))) =
        fun o => ENNReal.ofReal (if o.1 then Φ (accU Y s j (a, l) o.2) else Φ (rejU s j (a, l))) := by
      funext o; rcases o with ⟨_ | _, z⟩ <;> simp [upd_self_acc, upd_self_rej]
    rw [e]
    refine Measurable.ennreal_ofReal ?_
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((measurable_accU s j (a, l) hm).comp measurable_snd) measurable_const

theorem lint_upd {A : Tests Y V Λ Ξ} (hA : Ok A) (s : St ι J (V × Λ)) (B : β) (j : J) (a : V)
    {Φ : St ι J (V × Λ) → ℝ} (h0 : ∀ s, 0 ≤ Φ s) (hm : ∀ d, Measurable fun y => Φ (d, y))
    (hi : ∀ l, Integrable (fun z => Φ (accU Y s j (a, l) z)) (gaussian ι)) :
    ∫⁻ o, ENNReal.ofReal (Φ (upd Y B (some (B, j, a) : Option (β × J × V)) o s))
        ∂(baseR A (some (B, j, a) : Option (β × J × V))) = ENNReal.ofReal (EstepL A Φ s j a) := by
  have hF := measurable_upd (Y := Y) (Λ := Λ) s B j a hm
  simp only [baseR]
  rw [lintegral_finset_sum_measure]
  have hE : ∀ l, 0 ≤ Estep A.act Φ s j (a, l) := fun l =>
    add_nonneg (mul_nonneg (hA.g0 j a l).le (integral_nonneg fun z => h0 _))
      (mul_nonneg (sub_nonneg.2 (hA.g1 j a l).le) (h0 _))
  rw [EstepL, ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hA.P0 j a l).le (hE l)]
  refine sum_congr rfl fun l _ => ?_
  have hG0 : Measurable fun z : ι → ℝ =>
      ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι) :=
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)).comp
      (Ad.Inter.measurable_mask' _)
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hF, lintegral_map hF hG0]
  simp only [upd_self_acc, upd_self_rej, accU, Ad.Inter.merge_mask, smul_eq_mul]
  have e2 : ∫⁻ z, ENNReal.ofReal (Φ (accU Y s j (a, l) z)) ∂(gaussian ι) =
      ENNReal.ofReal (∫ z, Φ (accU Y s j (a, l) z) ∂(gaussian ι)) :=
    (ofReal_integral_eq_lintegral_ofReal (hi l) (Filter.Eventually.of_forall fun z => h0 _)).symm
  simp only [accU] at e2
  rw [e2, Estep, ← ENNReal.ofReal_mul (hA.g0 j a l).le,
    ← ENNReal.ofReal_mul (sub_nonneg.2 (hA.g1 j a l).le),
    ← ENNReal.ofReal_add (mul_nonneg (hA.g0 j a l).le (integral_nonneg fun z => h0 _))
      (mul_nonneg (sub_nonneg.2 (hA.g1 j a l).le) (h0 _)),
    ← ENNReal.ofReal_mul (hA.P0 j a l).le]
  rfl

lemma upd_eq_update (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (h : Past A₀ Λ ι t) (o : Shown Λ ι)
    (B0 : β) (j : J) (a : V) (hc : ch t h = (some (B0, j, a) : Option (β × J × V))) :
    (fun B => upd Y B (ch t h) o (stB Y ch B t h)) =
      Function.update (fun B => stB Y ch B t h) B0 (upd Y B0 (some (B0, j, a) : Option (β × J × V)) o
        (stB Y ch B0 t h)) := by
  funext B
  by_cases hB : B = B0
  · subst hB; rw [Function.update_self, hc]
  · rw [Function.update_of_ne hB, hc, upd_other (Ne.symm hB)]

theorem supProd {A : Tests Y V Λ Ξ} (hA : Ok A) (μ : Measure A₀) [IsProbabilityMeasure μ]
    {ch : ∀ t, Past A₀ Λ ι t → Move β J V} (hch : ∀ t, Measurable (ch t))
    (Φ : β → St ι J (V × Λ) → ℝ) {c : ℝ} (hc : 1 ≤ c)
    (h0 : ∀ B s, 0 ≤ Φ B s) (hm : ∀ B d, Measurable fun y => Φ B (d, y))
    (hstep : ∀ t (h : Past A₀ Λ ι t) B j a, ch t h = (some (B, j, a) : Option (β × J × V)) →
      (∀ l, Integrable (fun z => Φ B (accU Y (stB Y ch B t h) j (a, l) z)) (gaussian ι)) ∧
      EstepL A (Φ B) (stB Y ch B t h) j a ≤ c * Φ B (stB Y ch B t h)) :
    ∀ T, ∫⁻ h, ENNReal.ofReal (∏ B, Φ B (stB Y ch B T h)) ∂(run μ (K0 A ch hch) T) ≤
      ENNReal.ofReal c ^ T * ENNReal.ofReal (∏ B, Φ B (init ι J (V × Λ)))
  | 0 => by
    change ∫⁻ _h : A₀, ENNReal.ofReal (∏ B, Φ B (init ι J (V × Λ))) ∂μ ≤ ENNReal.ofReal c ^ 0 * _
    rw [lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
  | T + 1 => by
    have := K0_finite (fun j b l => (hA.g0 j b l).le) (fun j b l => (hA.g1 j b l).le)
      (fun j b l => (hA.P0 j b l).le) hA.Ps ch hch
    have := Renyi.finite_law μ (K0 A ch hch) T
    have hmP : ∀ t, Measurable fun h : Past A₀ Λ ι t => ENNReal.ofReal (∏ B, Φ B (stB Y ch B t h)) :=
      fun t => (Finset.measurable_prod _ fun B _ => meas_state Y ch hch B t (hm B)).ennreal_ofReal
    have hF : Measurable fun z : Past A₀ Λ ι T × Shown Λ ι =>
        ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) z)) := hmP (T + 1)
    change ∫⁻ z, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) z))
      ∂(run μ (K0 A ch hch) T ⊗ₘ K0 A ch hch T) ≤ _
    rw [Measure.lintegral_compProd hF]
    have hc1 : 1 ≤ ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc
    have inner : ∀ a : Past A₀ Λ ι T, ∫⁻ o, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o)))
        ∂(K0 A ch hch T a) ≤ ENNReal.ofReal c * ENNReal.ofReal (∏ B, Φ B (stB Y ch B T a)) := by
      intro a
      have hK : K0 A ch hch T a = baseR A (ch T a) := rfl
      rcases hc : (ch T a : Option (β × J × V)) with _ | ⟨B0, j, b⟩
      · rw [hK, hc]
        have hd : Measurable fun o : Shown Λ ι =>
            ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o))) :=
          hF.comp measurable_prodMk_left
        change ∫⁻ o, _ ∂(Measure.dirac (((none : Option Λ), (false, 0)) : Shown Λ ι)) ≤ _
        rw [lintegral_dirac' _ hd]
        change ENNReal.ofReal (∏ B, Φ B (upd Y B (ch T a) (((none : Option Λ), (false, 0)) :
          Shown Λ ι) (stB Y ch B T a))) ≤ _
        rw [hc]
        simp only [upd_none]
        exact le_mul_of_one_le_left zero_le' hc1
      · obtain ⟨hi, hle⟩ := hstep T a B0 j b hc
        set s0 := stB Y ch B0 T a
        have e : ∀ o : Shown Λ ι, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o))) =
            ENNReal.ofReal (Φ B0 (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o s0)) *
              ENNReal.ofReal (∏ B ∈ univ.erase B0, Φ B (stB Y ch B T a)) := fun o => by
          change ENNReal.ofReal (∏ B : β, Φ B ((fun B => upd Y B (ch T a) o (stB Y ch B T a)) B)) = _
          rw [upd_eq_update ch T a o B0 j b hc, Ad.Inter.prod_split,
            ENNReal.ofReal_mul (h0 _ _)]
        simp only [e]
        rw [hK, hc, lintegral_mul_const _ (measurable_upd s0 B0 j b (hm B0)),
          lint_upd hA s0 B0 j b (h0 B0) (hm B0) hi, ← Finset.mul_prod_erase _ _ (mem_univ B0),
          ENNReal.ofReal_mul (h0 _ _), ← mul_assoc,
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ c by linarith)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl
    calc ∫⁻ a, ∫⁻ o, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o))) ∂(K0 A ch hch T a)
          ∂(run μ (K0 A ch hch) T)
        ≤ ∫⁻ a, ENNReal.ofReal c * ENNReal.ofReal (∏ B, Φ B (stB Y ch B T a))
          ∂(run μ (K0 A ch hch) T) := lintegral_mono inner
      _ = ENNReal.ofReal c * ∫⁻ a, ENNReal.ofReal (∏ B, Φ B (stB Y ch B T a))
          ∂(run μ (K0 A ch hch) T) := lintegral_const_mul _ (hmP T)
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c ^ T * ENNReal.ofReal (∏ B, Φ B (init ι J (V × Λ)))) :=
          by gcongr; exact supProd hA μ hch Φ hc h0 hm hstep T
      _ = _ := by ring

end Mldsa.LawG.Lb.Inter
