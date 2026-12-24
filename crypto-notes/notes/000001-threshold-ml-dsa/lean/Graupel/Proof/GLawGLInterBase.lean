import Graupel.Proof.Rejection.AdInterBase
import Graupel.Proof.Rejection.LDefs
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

instance : MeasurableSingletonClass (Label Λ) := ⟨fun _ => trivial⟩
instance : Countable (Label Λ) := inferInstanceAs (Countable (Option Λ))

noncomputable def baseR (A : Tests Y V Λ Ξ) (m : Move β J V) : Measure (Shown Λ ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (((none : Option Λ), (false, 0)) : Shown Λ ι)
  | some m => ∑ l, ENNReal.ofReal (A.P0 m.2.1 m.2.2 l) •
      (ENNReal.ofReal (A.g m.2.1 m.2.2 l) •
          (gaussian ι).map (fun z => (((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I m.2.1) z)) : Shown Λ ι)) +
        ENNReal.ofReal (1 - A.g m.2.1 m.2.2 l) •
          Measure.dirac (((some l : Option Λ), (false, 0)) : Shown Λ ι))

noncomputable def kl (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (j : J) (a : V) (ξ : Ξ) (l : Λ)
    (o : Response ι) : ℝ :=
  if o.1 then A.pa j a l ξ / A.P0 j a l / A.g j a l * nI ρ A.act j (a, l) o.2 (S.x ξ)
  else A.pr j a l ξ / A.P0 j a l / (1 - A.g j a l)

noncomputable def kd (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (ξ : β → Ξ) (m : Move β J V)
    (o : Shown Λ ι) : ℝ :=
  match (m : Option (β × J × V)) with
  | none => 1
  | some m => match (o.1 : Option Λ) with
    | none => 1
    | some l => kl S ρ A m.2.1 m.2.2 (ξ m.1) l o.2

lemma kd_none (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (ξ : β → Ξ) (o : Shown Λ ι) :
    kd S ρ A ξ (none : Option (β × J × V)) o = 1 := rfl

lemma kd_some (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (ξ : β → Ξ) (B : β) (j : J) (a : V)
    (l : Λ) (o : Response ι) :
    kd S ρ A ξ (some (B, j, a) : Option (β × J × V)) (((some l : Option Λ), o) : Shown Λ ι) =
      kl S ρ A j a (ξ B) l o := rfl

lemma measurable_kl {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Tests Y V Λ Ξ) (j : J) (a : V)
    (ξ : Ξ) (l : Λ) : Measurable (kl S ρ A j a ξ l) := by
  unfold kl
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurable_const.mul ((Ad.Inter.measurable_nI hρ A.act j (a, l) (S.x ξ)).comp measurable_snd))
    measurable_const

lemma measurable_kd_o {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Tests Y V Λ Ξ) (ξ : β → Ξ)
    (m : Move β J V) : Measurable (kd S ρ A ξ m) := by
  rcases m with _ | ⟨B, j, a⟩
  · exact measurable_const
  · refine measurable_from_prod_countable_right fun lo => ?_
    rcases lo with _ | l
    · exact measurable_const
    · exact measurable_kl hρ A j a (ξ B) l

theorem lint_respond {S : Source Ξ ι} {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Tests Y V Λ Ξ}
    (hg0 : ∀ j b l, 0 < A.g j b l) (hg1 : ∀ j b l, A.g j b l < 1) (hP0 : ∀ j b l, 0 < A.P0 j b l)
    (hpa : ∀ j b l ξ, 0 ≤ A.pa j b l ξ) (hpr : ∀ j b l ξ, 0 ≤ A.pr j b l ξ)
    (ξ : β → Ξ) (m : Option (β × J × V)) {f : Shown Λ ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ o, f o ∂(respond S ρ A ξ m) = ∫⁻ o, f o * ENNReal.ofReal (kd S ρ A ξ m o) ∂(baseR A m) := by
  rcases m with _ | ⟨B, j, a⟩
  · simp [respond, baseR, kd, lintegral_dirac' _ hf]
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have hk : Measurable fun o : Shown Λ ι =>
      f o * ENNReal.ofReal (kd S ρ A ξ (some (B, j, a) : Option (β × J × V)) o) :=
    hf.mul (measurable_kd_o hρ A ξ _).ennreal_ofReal
  simp only [respond, attempt, baseR]
  rw [lintegral_finset_sum_measure, lintegral_finset_sum_measure]
  refine sum_congr rfl fun l _ => ?_
  have hg := hg0 j a l
  have hg' := hg1 j a l
  have hP := hP0 j a l
  set x := S.x (ξ B)
  have hw : Measurable fun w : ι → ℝ => ((((some l : Option Λ), (true, w)) : Shown Λ ι)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hmA : Measurable fun z : ι → ℝ => Graupel.Rejection.Abstract.restrict (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z) :=
    (Ad.Inter.measurable_mask' _).comp (by fun_prop)
  have hmk : Measurable fun y : ι → ℝ =>
      ENNReal.ofReal (∏ i ∈ Y.I j, LawG.k1 (1 - ρ ^ 2) ((x + A.v j a) i) (y i)) :=
    (LawG.measurable_prod_k1 _ _ _).ennreal_ofReal
  have hnI : ∀ y, nI ρ A.act j (a, l) y x = ∏ i ∈ Y.I j, LawG.k1 (1 - ρ ^ 2) ((x + A.v j a) i) (y i) :=
    fun y => Ad.Inter.nI_eq_k1 hρ A.act j (a, l) y x
  have hG : Measurable fun z : ι → ℝ =>
      ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z)))) : Shown Λ ι) :=
    hw.comp hmA
  have hG0 : Measurable fun z : ι → ℝ =>
      ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι) :=
    hw.comp (Ad.Inter.measurable_mask' _)
  have acc1 : ∫⁻ o, f o ∂((gaussian ι).map fun z =>
      ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z)))) : Shown Λ ι)) =
      ∫⁻ y, ENNReal.ofReal (∏ i ∈ Y.I j, LawG.k1 (1 - ρ ^ 2) ((x + A.v j a) i) (y i)) *
        f ((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) y)) ∂(gaussian ι) := by
    rw [lintegral_map hf hG]
    have e1 := lintegral_map (μ := gaussian ι) (hf.comp hw) hmA
    rw [LawG.map_mask hφ, lintegral_map (hf.comp hw) (Ad.Inter.measurable_mask' _)] at e1
    have e2 := lintegral_withDensity_eq_lintegral_mul (gaussian ι) hmk
      ((hf.comp hw).comp (Ad.Inter.measurable_mask' (Y.I j)))
    exact (e2.symm.trans e1).symm
  have acc2 : ∫⁻ o, f o * ENNReal.ofReal (kd S ρ A ξ (some (B, j, a) : Option (β × J × V)) o)
      ∂((gaussian ι).map fun z => ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι)) =
      ENNReal.ofReal (A.pa j a l (ξ B) / A.P0 j a l / A.g j a l) *
        ∫⁻ y, ENNReal.ofReal (∏ i ∈ Y.I j, LawG.k1 (1 - ρ ^ 2) ((x + A.v j a) i) (y i)) *
          f ((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) y)) ∂(gaussian ι) := by
    rw [lintegral_map hk hG0]
    refine (lintegral_congr fun y => ?_).trans (lintegral_const_mul _ ?_)
    · change f _ * ENNReal.ofReal (kl S ρ A j a (ξ B) l (true, Graupel.Rejection.Abstract.restrict (Y.I j) y)) = _
      simp only [kl, if_true]
      rw [Ad.Inter.nI_mask, hnI, ENNReal.ofReal_mul (by have := hpa j a l (ξ B); positivity)]
      ring
    · exact hmk.mul (hf.comp (hw.comp (Ad.Inter.measurable_mask' _)))
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
    lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hk, acc1, acc2]
  change _ = ENNReal.ofReal (A.P0 j a l) * (ENNReal.ofReal (A.g j a l) * (ENNReal.ofReal
      (A.pa j a l (ξ B) / A.P0 j a l / A.g j a l) * _) + ENNReal.ofReal (1 - A.g j a l) *
      (f _ * ENNReal.ofReal (kl S ρ A j a (ξ B) l (false, 0))))
  simp only [kl, Bool.false_eq_true, if_false, smul_eq_mul]
  have e1 : ENNReal.ofReal (A.P0 j a l) * (ENNReal.ofReal (A.g j a l) *
      ENNReal.ofReal (A.pa j a l (ξ B) / A.P0 j a l / A.g j a l)) = ENNReal.ofReal (A.pa j a l (ξ B)) := by
    rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul hP.le]
    congr 1; field_simp
  have e2 : ENNReal.ofReal (A.P0 j a l) * (ENNReal.ofReal (1 - A.g j a l) *
      ENNReal.ofReal (A.pr j a l (ξ B) / A.P0 j a l / (1 - A.g j a l))) =
      ENNReal.ofReal (A.pr j a l (ξ B)) := by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hP.le]
    congr 1
    have : 1 - A.g j a l ≠ 0 := by linarith
    field_simp
  calc _ = ENNReal.ofReal (A.pa j a l (ξ B)) * ∫⁻ y, ENNReal.ofReal (∏ i ∈ Y.I j,
          LawG.k1 (1 - ρ ^ 2) ((x + A.v j a) i) (y i)) * f ((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) y))
          ∂(gaussian ι) + ENNReal.ofReal (A.pr j a l (ξ B)) * f (((some l : Option Λ), (false, 0))) := rfl
    _ = _ := by rw [← e1, ← e2]; ring

noncomputable def K0 (A : Tests Y V Λ Ξ) (ch : ∀ t, Past A₀ Λ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (t : ℕ) : Kernel (Past A₀ Λ ι t) (Shown Λ ι) :=
  step (baseR A) (ch t) (hch t)

lemma baseR_univ {A : Tests Y V Λ Ξ} (hg0 : ∀ j b l, 0 ≤ A.g j b l) (hg1 : ∀ j b l, A.g j b l ≤ 1)
    (hP0 : ∀ j b l, 0 ≤ A.P0 j b l) (hPs : ∀ j b, ∑ l, A.P0 j b l = 1) (m : Move β J V) :
    baseR A m Set.univ = 1 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · simp [baseR]
  · simp only [baseR, Measure.coe_finsetSum, Finset.sum_apply, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    have e : ∀ l, ((gaussian ι).map fun z => ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι))
        Set.univ = 1 := fun l => by
      have hG0 : Measurable fun z : ι → ℝ =>
          ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι) :=
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)).comp
          (Ad.Inter.measurable_mask' _)
      have := (Measure.isProbabilityMeasure_map_iff (μ := gaussian ι) hG0.aemeasurable).2 inferInstance
      exact measure_univ
    have e2 : ∀ l, ENNReal.ofReal (A.g j a l) + ENNReal.ofReal (1 - A.g j a l) = 1 := fun l => by
      rw [← ENNReal.ofReal_add (hg0 j a l) (by linarith [hg1 j a l])]; simp
    simp only [e, mul_one, e2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hP0 j a l, hPs j a, ENNReal.ofReal_one]

lemma respond_univ {S : Source Ξ ι} {ρ : ℝ} {A : Tests Y V Λ Ξ}
    (hpa : ∀ j b l ξ, 0 ≤ A.pa j b l ξ) (hpr : ∀ j b l ξ, 0 ≤ A.pr j b l ξ)
    (htot : ∀ j b ξ, ∑ l, (A.pa j b l ξ + A.pr j b l ξ) = 1) (ξ : β → Ξ) (m : Move β J V) :
    respond S ρ A ξ m Set.univ = 1 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · simp [respond]
  · simp only [respond, attempt, Measure.coe_finsetSum, Finset.sum_apply, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    have e : ∀ l, ((gaussian ι).map fun z => ((((some l : Option Λ),
        (true, Graupel.Rejection.Abstract.restrict (Y.I j) (S.x (ξ B) + A.v j a + √(1 - ρ ^ 2) • z)))) : Shown Λ ι)) Set.univ = 1 :=
      fun l => by
        have hG : Measurable fun z : ι → ℝ => ((((some l : Option Λ),
            (true, Graupel.Rejection.Abstract.restrict (Y.I j) (S.x (ξ B) + A.v j a + √(1 - ρ ^ 2) • z)))) : Shown Λ ι) :=
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)).comp
            ((Ad.Inter.measurable_mask' _).comp (by fun_prop))
        have := (Measure.isProbabilityMeasure_map_iff (μ := gaussian ι) hG.aemeasurable).2 inferInstance
        exact measure_univ
    simp only [e, mul_one]
    rw [← ENNReal.ofReal_one, ← htot j a (ξ B), ENNReal.ofReal_sum_of_nonneg fun l _ =>
      add_nonneg (hpa j a l _) (hpr j a l _)]
    exact sum_congr rfl fun l _ => (ENNReal.ofReal_add (hpa j a l _) (hpr j a l _)).symm

def upd (Y : Layout ι J) (B : β) (m : Move β J V) (o : Shown Λ ι) (s : St ι J (V × Λ)) :
    St ι J (V × Λ) :=
  match (m : Option (β × J × V)), (o.1 : Option Λ) with
  | none, _ => s
  | some _, none => s
  | some m, some l => if m.1 = B then (if o.2.1 then accU Y s m.2.1 (m.2.2, l) o.2.2
      else rejU s m.2.1 (m.2.2, l)) else s

def stB (Y : Layout ι J) (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (B : β) :
    ∀ t, Past A₀ Λ ι t → St ι J (V × Λ)
  | 0 => fun _ => init ι J (V × Λ)
  | t + 1 => fun h : Past A₀ Λ ι t × Shown Λ ι => upd Y B (ch t h.1) h.2 (stB Y ch B t h.1)

lemma stB_succ (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (B : β) (t : ℕ) (h : Past A₀ Λ ι t)
    (o : Shown Λ ι) :
    stB Y ch B (t + 1) ((h, o) : Past A₀ Λ ι t × Shown Λ ι) = upd Y B (ch t h) o (stB Y ch B t h) := rfl

lemma upd_other {B B' : β} (hB : B' ≠ B) (j : J) (a : V) (o : Shown Λ ι) (s : St ι J (V × Λ)) :
    upd Y B (some (B', j, a) : Option (β × J × V)) o s = s := by
  rcases o with ⟨_ | l, o⟩ <;> simp [upd, hB]

lemma upd_self_acc (B : β) (j : J) (a : V) (l : Λ) (z : ι → ℝ) (s : St ι J (V × Λ)) :
    upd Y B (some (B, j, a) : Option (β × J × V)) (((some l : Option Λ), (true, z)) : Shown Λ ι) s =
      accU Y s j (a, l) z := by simp [upd]

lemma upd_self_rej (B : β) (j : J) (a : V) (l : Λ) (z : ι → ℝ) (s : St ι J (V × Λ)) :
    upd Y B (some (B, j, a) : Option (β × J × V)) (((some l : Option Λ), (false, z)) : Shown Λ ι) s =
      rejU s j (a, l) := by simp [upd]

lemma upd_self_nolab (B : β) (j : J) (a : V) (o : Response ι) (s : St ι J (V × Λ)) :
    upd Y B (some (B, j, a) : Option (β × J × V)) (((none : Option Λ), o) : Shown Λ ι) s = s := by
  simp [upd]

lemma upd_none (B : β) (o : Shown Λ ι) (s : St ι J (V × Λ)) :
    upd Y B (none : Option (β × J × V)) o s = s := by
  rcases o with ⟨_ | l, o⟩ <;> rfl

lemma used_of_ne (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (B : β) :
    ∀ t (h : Past A₀ Λ ι t) (j : J), (stB Y ch B t h).1 j ≠ none → (B, j) ∈ used ch t h
  | 0, h, j, hj => by simp [stB, init] at hj
  | t + 1, h, j, hj => by
    obtain ⟨h', o⟩ := h
    rw [stB_succ] at hj
    change (B, j) ∈ (match (ch t h' : Option (β × J × V)) with
      | none => used ch t h'
      | some m => insert (m.1, m.2.1) (used ch t h'))
    rcases hc : (ch t h' : Option (β × J × V)) with _ | ⟨B', j', a⟩
    · rw [hc, upd_none] at hj; exact used_of_ne ch B t h' j hj
    · rw [hc] at hj
      simp only [mem_insert, Prod.mk.injEq]
      by_cases hB : B' = B
      · subst hB
        by_cases hjj : j = j'
        · exact Or.inl ⟨rfl, hjj⟩
        · right
          refine used_of_ne ch B' t h' j fun h0 => hj ?_
          rcases o with ⟨_ | l, ⟨_ | _, z⟩⟩
          · simp [upd, h0]
          · simp [upd, h0]
          · simp [upd, rejU, Function.update_of_ne hjj, h0]
          · simp [upd, accU, Function.update_of_ne hjj, h0]
      · right
        exact used_of_ne ch B t h' j (by rwa [upd_other hB] at hj)

lemma free_of_legal {ch : ∀ t, Past A₀ Λ ι t → Move β J V} (hL : Legal ch) {t : ℕ}
    {h : Past A₀ Λ ι t} {B : β} {j : J} {a : V} (hm : ch t h = (some (B, j, a) : Option (β × J × V))) :
    (stB Y ch B t h).1 j = none := by
  by_contra hc
  exact hL t h B j a hm (used_of_ne ch B t h j hc)

lemma stB_init (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (B : β) :
    ∀ t (h : Past A₀ Λ ι t), (∀ j, (stB Y ch B t h).1 j = none) → stB Y ch B t h = init ι J (V × Λ)
  | 0, _, _ => rfl
  | t + 1, h, hj => by
    obtain ⟨h', o⟩ := h
    rw [stB_succ] at hj ⊢
    rcases hc : (ch t h' : Option (β × J × V)) with _ | ⟨B', j', a⟩
    · rw [hc] at hj; exact stB_init ch B t h' hj
    · rw [hc] at hj
      by_cases hB : B' = B
      · subst hB
        rcases o with ⟨_ | l, ⟨_ | _, z⟩⟩
        · exact stB_init ch B' t h' hj
        · exact stB_init ch B' t h' hj
        · exfalso; have := hj j'; simp [upd, rejU] at this
        · exfalso; have := hj j'; simp [upd, accU] at this
      · rw [upd_other hB] at hj ⊢; exact stB_init ch B t h' hj

instance : Countable (Dst J (V × Λ)) := inferInstanceAs (Countable (J → Option ((V × Λ) × Bool)))

def updD (B : β) (m : Move β J V) (lb : Label Λ × Bool) (d : Dst J (V × Λ)) : Dst J (V × Λ) :=
  match (m : Option (β × J × V)), (lb.1 : Option Λ) with
  | none, _ => d
  | some _, none => d
  | some m, some l => if m.1 = B then Function.update d m.2.1 (some ((m.2.2, l), lb.2)) else d

lemma upd_fst (B : β) (m : Move β J V) (o : Shown Λ ι) (s : St ι J (V × Λ)) :
    (upd Y B m o s).1 = updD B m (o.1, o.2.1) s.1 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B', j, a⟩
  · rcases o with ⟨_ | l, o⟩ <;> rfl
  · rcases o with ⟨_ | l, ⟨_ | _, z⟩⟩
    · rfl
    · rfl
    · by_cases hB : B' = B
      · subst hB; simp [upd, updD, rejU]
      · simp [upd, updD, hB]
    · by_cases hB : B' = B
      · subst hB; simp [upd, updD, accU]
      · simp [upd, updD, hB]

def updY (Y : Layout ι J) (B : β) (m : Move β J V) (lb : Label Λ × Bool) (y z : ι → ℝ) : ι → ℝ :=
  match (m : Option (β × J × V)), (lb.1 : Option Λ) with
  | none, _ => y
  | some _, none => y
  | some m, some _ => if m.1 = B ∧ lb.2 = true then merge (Y.I m.2.1) y z else y

lemma upd_snd (B : β) (m : Move β J V) (o : Shown Λ ι) (s : St ι J (V × Λ)) :
    (upd Y B m o s).2 = updY Y B m (o.1, o.2.1) s.2 o.2.2 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B', j, a⟩
  · rcases o with ⟨_ | l, o⟩ <;> rfl
  · rcases o with ⟨_ | l, ⟨_ | _, z⟩⟩
    · rfl
    · rfl
    · by_cases hB : B' = B
      · subst hB; simp [upd, updY, rejU]
      · simp [upd, updY, hB]
    · by_cases hB : B' = B
      · subst hB; simp [upd, updY, accU]
      · simp [upd, updY, hB]

lemma measurable_updY (B : β) (m : Move β J V) (lb : Label Λ × Bool) :
    Measurable fun p : (ι → ℝ) × (ι → ℝ) => updY Y B m lb p.1 p.2 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B', j, a⟩
  · exact measurable_fst
  · rcases lb with ⟨_ | l, b⟩
    · exact measurable_fst
    · simp only [updY]
      split_ifs
      · refine Measurable.of_eval fun i => ?_
        simp only [merge]
        split_ifs
        · exact (measurable_pi_apply i).comp measurable_snd
        · exact (measurable_pi_apply i).comp measurable_fst
      · exact measurable_fst

variable (Y) in
theorem meas_stB (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (B : β) :
    ∀ t, (∀ d, MeasurableSet {h : Past A₀ Λ ι t | (stB Y ch B t h).1 = d}) ∧
      Measurable fun h : Past A₀ Λ ι t => (stB Y ch B t h).2
  | 0 => ⟨fun d => by
      change MeasurableSet {_h : Past A₀ Λ ι 0 | (init ι J (V × Λ)).1 = d}; exact MeasurableSet.const _,
    measurable_const⟩
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := meas_stB ch hch B t
    have hmv : ∀ m : Move β J V, MeasurableSet {p : Past A₀ Λ ι t × Shown Λ ι | ch t p.1 = m} :=
      fun m => measurable_fst (hch t (measurableSet_singleton m))
    have hb : ∀ lb : Label Λ × Bool, MeasurableSet {p : Past A₀ Λ ι t × Shown Λ ι | (p.2.1, p.2.2.1) = lb} :=
      fun lb => ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))) (measurableSet_singleton lb)
    have hd : ∀ d : Dst J (V × Λ),
        MeasurableSet {p : Past A₀ Λ ι t × Shown Λ ι | (stB Y ch B t p.1).1 = d} :=
      fun d => measurable_fst (ih1 d)
    constructor
    · intro d
      classical
      show MeasurableSet {p : Past A₀ Λ ι t × Shown Λ ι |
        (upd Y B (ch t p.1) p.2 (stB Y ch B t p.1)).1 = d}
      simp only [upd_fst]
      have e : {p : Past A₀ Λ ι t × Shown Λ ι |
          updD B (ch t p.1) (p.2.1, p.2.2.1) (stB Y ch B t p.1).1 = d} =
          ⋃ k : Move β J V × (Label Λ × Bool) × Dst J (V × Λ), if updD B k.1 k.2.1 k.2.2 = d then
            {p : Past A₀ Λ ι t × Shown Λ ι | ch t p.1 = k.1} ∩ {p | (p.2.1, p.2.2.1) = k.2.1} ∩
              {p | (stB Y ch B t p.1).1 = k.2.2} else ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro he
          refine ⟨(ch t p.1, (p.2.1, p.2.2.1), (stB Y ch B t p.1).1), ?_⟩
          simp [he]
        · rintro ⟨⟨m, lb, d0⟩, hk⟩
          split_ifs at hk with hk'
          · obtain ⟨⟨h1, h2⟩, h3⟩ := hk
            simp only [Set.mem_setOf_eq] at h1 h2 h3
            rw [h1, h2, h3]; exact hk'
          · exact hk.elim
      rw [e]
      refine MeasurableSet.iUnion fun k => ?_
      split_ifs
      · exact ((hmv _).inter (hb _)).inter (hd _)
      · exact MeasurableSet.empty
    · show Measurable fun p : Past A₀ Λ ι t × Shown Λ ι =>
        (upd Y B (ch t p.1) p.2 (stB Y ch B t p.1)).2
      simp only [upd_snd]
      refine Ad.Inter.meas_countable (S := fun p : Past A₀ Λ ι t × Shown Λ ι => (ch t p.1, (p.2.1, p.2.2.1)))
        (fun k => ?_) ((ih2.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (f := fun (k : Move β J V × (Label Λ × Bool)) (q : (ι → ℝ) × (ι → ℝ)) =>
          updY Y B k.1 k.2 q.1 q.2) fun k => measurable_updY B k.1 k.2
      have : {p : Past A₀ Λ ι t × Shown Λ ι | (ch t p.1, (p.2.1, p.2.2.1)) = k} =
          {p | ch t p.1 = k.1} ∩ {p | (p.2.1, p.2.2.1) = k.2} := by
        ext p; simp [Prod.ext_iff]
      rw [this]; exact (hmv _).inter (hb _)

variable (Y) in
theorem meas_state (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (B : β)
    (t : ℕ) {γ' : Type} [MeasurableSpace γ'] {f : St ι J (V × Λ) → γ'}
    (hf : ∀ d, Measurable fun y => f (d, y)) :
    Measurable fun h : Past A₀ Λ ι t => f (stB Y ch B t h) :=
  Ad.Inter.meas_countable (S := fun h => (stB Y ch B t h).1) (meas_stB Y ch hch B t).1
    (meas_stB Y ch hch B t).2 (f := fun d y => f (d, y)) hf

end Mldsa.LawG.Lb.Inter
