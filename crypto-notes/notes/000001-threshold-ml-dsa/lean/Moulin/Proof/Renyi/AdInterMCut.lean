import Moulin.Proof.Renyi.AdInterMBase
import Moulin.Proof.Renyi.AdInterSup
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.InterM

open Moulin.Proof.Renyi.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

noncomputable def Gam (Y : Layout ι J) (ch : ∀ t, Hs A₀ ι t → Move β J V) (Mf Λ : St ι J V → ℝ)
    (t : ℕ) (h : Hs A₀ ι t) : ℝ≥0∞ :=
  ∑ B, (if nused (stB Y ch B t h).1 = 0 then 0 else
    ENNReal.ofReal (Λ (stB Y ch B t h) * ∏ B' ∈ univ.erase B, Mf (stB Y ch B' t h)))

noncomputable def Pm (Y : Layout ι J) (ch : ∀ t, Hs A₀ ι t → Move β J V) (Mf : St ι J V → ℝ)
    (t : ℕ) (h : Hs A₀ ι t) : ℝ≥0∞ := ENNReal.ofReal (∏ B, Mf (stB Y ch B t h))

lemma meas_Gam {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t))
    {Mf Λ : St ι J V → ℝ} (hMm : ∀ d, Measurable fun y => Mf (d, y))
    (hΛm : ∀ d, Measurable fun y => Λ (d, y)) (t : ℕ) : Measurable (Gam Y ch Mf Λ t) := by
  refine Finset.measurable_sum _ fun B _ => ?_
  refine Measurable.ite ?_ measurable_const ((((meas_state Y ch hch B t hΛm)).mul
    (Finset.measurable_prod _ fun B' _ => meas_state Y ch hch B' t hMm)).ennreal_ofReal)
  exact (meas_state Y ch hch B t (f := fun s => nused s.1) (fun d => by
    show Measurable fun _ : ι → ℝ => nused d; exact measurable_const))
    (measurableSet_singleton 0)

lemma meas_Pm {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t))
    {Mf : St ι J V → ℝ} (hMm : ∀ d, Measurable fun y => Mf (d, y)) (t : ℕ) :
    Measurable (Pm Y ch Mf t) :=
  (Finset.measurable_prod _ fun B _ => meas_state Y ch hch B t hMm).ennreal_ofReal

lemma meas_ntouch {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t)) (t : ℕ) :
    Measurable (ntouch Y ch t) := by
  have e : ntouch Y ch t = fun h => ∑ B, (if nused (stB Y ch B t h).1 = 0 then 0 else 1) := by
    funext h
    rw [ntouch, card_filter]
    exact sum_congr rfl fun B _ => by by_cases hb : nused (stB Y ch B t h).1 = 0 <;> simp [hb]
  rw [e]
  refine Finset.measurable_sum _ fun B _ => ?_
  exact meas_state Y ch hch B t (f := fun s => if nused s.1 = 0 then (0 : ℕ) else 1)
    (fun d => by show Measurable fun _ : ι → ℝ => (if nused d = 0 then (0 : ℕ) else 1)
                 exact measurable_const)

section
variable {A : Acts Y V} (hg0 : ∀ j b, 0 ≤ A.g j b) (hg1 : ∀ j b, A.g j b ≤ 1)
  {ch : ∀ t, Hs A₀ ι t → Move β J V} (hch : ∀ t, Measurable (ch t)) (hLeg : Legal ch)
  {Mf : St ι J V → ℝ} (hM : Sup A Mf) (hM0 : ∀ s, 0 ≤ Mf s)

include hg0 hg1 hLeg hM hM0 in
lemma innerP (t : ℕ) (a : Hs A₀ ι t) :
    ∫⁻ o, Pm Y ch Mf (t + 1) ((a, o) : Hs A₀ ι t × Obs ι) ∂(K0 A ch hch t a) ≤ Pm Y ch Mf t a := by
  have hF : Measurable fun z : Hs A₀ ι t × Obs ι => Pm Y ch Mf (t + 1) z :=
    meas_Pm hch hM.meas (t + 1)
  have hK : K0 A ch hch t a = baseR A (ch t a) := rfl
  rcases hc : (ch t a : Option (β × J × V)) with _ | ⟨B0, j, b⟩
  · rw [hK, hc]
    have hd : Measurable fun o : Obs ι => Pm Y ch Mf (t + 1) ((a, o) : Hs A₀ ι t × Obs ι) :=
      hF.comp measurable_prodMk_left
    change ∫⁻ o, _ ∂(Measure.dirac (false, 0)) ≤ _
    rw [lintegral_dirac' _ hd]
    refine le_of_eq ?_
    have hs : ∀ B, stB Y ch B (t + 1) ((a, (false, 0)) : Hs A₀ ι t × Obs ι) = stB Y ch B t a :=
      fun B => by rw [stB_succ, hc, upd_none]
    simp only [Pm, hs]
  · have hfree := free_of_legal (Y := Y) hLeg hc
    set s0 := stB Y ch B0 t a
    have e : ∀ o : Obs ι, Pm Y ch Mf (t + 1) ((a, o) : Hs A₀ ι t × Obs ι) =
        ENNReal.ofReal (Mf (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o s0)) *
          ENNReal.ofReal (∏ B ∈ univ.erase B0, Mf (stB Y ch B t a)) := fun o => by
      simp only [Pm]
      change ENNReal.ofReal (∏ B : β, Mf ((fun B => upd Y B (ch t a) o (stB Y ch B t a)) B)) = _
      rw [upd_eq_update ch t a o B0 j b hc, prod_split (fun _ => Mf), ENNReal.ofReal_mul (hM0 _)]
    simp only [e]
    rw [hK, hc, lintegral_mul_const _ (measurable_upd s0 B0 j b hM.meas),
      lint_upd hg0 hg1 s0 B0 j b hM0 hM.meas (hM.int _ j b hfree)]
    simp only [Pm]
    rw [← Finset.mul_prod_erase _ _ (mem_univ B0), ENNReal.ofReal_mul (hM0 _)]
    have hle := hM.le s0 j b hfree
    rw [one_mul] at hle
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl

variable (hM1 : Mf (init ι J V) = 1) {Λ : St ι J V → ℝ} (hΛ : Sup A Λ) (hΛ0 : ∀ s, 0 ≤ Λ s)
  {eps : ℝ} (hΛi : Λ (init ι J V) ≤ eps)
include hg0 hg1 hLeg hM hM0 hM1 hΛ hΛ0 hΛi

lemma innerG (t : ℕ) (a : Hs A₀ ι t) :
    ∫⁻ o, Gam Y ch Mf Λ (t + 1) ((a, o) : Hs A₀ ι t × Obs ι) ∂(K0 A ch hch t a) ≤
      Gam Y ch Mf Λ t a + (fresh Y ch t a : ℝ≥0∞) * (ENNReal.ofReal eps * Pm Y ch Mf t a) := by
  have hmS := meas_Gam (Y := Y) hch hM.meas hΛ.meas (t + 1)
  have hK : K0 A ch hch t a = baseR A (ch t a) := rfl
  rcases hc : (ch t a : Option (β × J × V)) with _ | ⟨B0, j, b⟩
  · rw [hK, hc]
    change ∫⁻ o, _ ∂(Measure.dirac (false, 0)) ≤ _
    have hd : Measurable fun o : Obs ι => Gam Y ch Mf Λ (t + 1) ((a, o) : Hs A₀ ι t × Obs ι) :=
      hmS.comp measurable_prodMk_left
    rw [lintegral_dirac' _ hd]
    have hf : fresh Y ch t a = 0 := by simp [fresh, hc]
    rw [hf]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine le_of_eq ?_
    simp only [Gam]
    refine sum_congr rfl fun B _ => ?_
    have hs : ∀ B', stB Y ch B' (t + 1) ((a, (false, 0)) : Hs A₀ ι t × Obs ι) = stB Y ch B' t a :=
      fun B' => by rw [stB_succ, hc, upd_none]
    simp only [hs]
  · have hfree : (stB Y ch B0 t a).1 j = none := free_of_legal hLeg hc
    rw [hK, hc]
    have hmX : ∀ B, Measurable fun h : Hs A₀ ι (t + 1) =>
        (if nused (stB Y ch B (t + 1) h).1 = 0 then 0 else
          ENNReal.ofReal (Λ (stB Y ch B (t + 1) h) * ∏ B' ∈ univ.erase B,
            Mf (stB Y ch B' (t + 1) h))) := by
      intro B
      refine Measurable.ite ?_ measurable_const ((((meas_state Y ch hch B (t + 1) hΛ.meas)).mul
        (Finset.measurable_prod _ fun B' _ => meas_state Y ch hch B' (t + 1) hM.meas)).ennreal_ofReal)
      exact (meas_state Y ch hch B (t + 1) (f := fun s => nused s.1) (fun d => by
        show Measurable fun _ : ι → ℝ => nused d; exact measurable_const))
        (measurableSet_singleton 0)
    simp only [Gam]
    refine (lintegral_finsetSum _ fun B _ => ?_).trans_le ?_
    · exact (hmX B).comp measurable_prodMk_left
    have hstB : ∀ (B : β) (o : Obs ι), stB Y ch B (t + 1) (a, o) =
        Function.update (fun B => stB Y ch B t a) B0
          (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o (stB Y ch B0 t a)) B := fun B o => by
      change upd Y B (ch t a) o (stB Y ch B t a) = _
      rw [← upd_eq_update ch t a o B0 j b hc]
    have hnu : ∀ o : Obs ι,
        nused (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o (stB Y ch B0 t a)).1 ≠ 0 :=
      nused_upd_ne (Y := Y) ch hLeg hc
    have hEn : ∀ F : St ι J V → ℝ, (∀ s, 0 ≤ F s) → 0 ≤ Estep A F (stB Y ch B0 t a) j b :=
      fun F hF => add_nonneg (mul_nonneg (hg0 j b) (integral_nonneg fun z => hF _))
        (mul_nonneg (sub_nonneg.2 (hg1 j b)) (hF _))
    have each : ∀ B, ∫⁻ o, (if nused (stB Y ch B (t + 1) (a, o)).1 = 0 then 0 else
        ENNReal.ofReal (Λ (stB Y ch B (t + 1) (a, o)) *
          ∏ B' ∈ univ.erase B, Mf (stB Y ch B' (t + 1) (a, o))))
          ∂(baseR A (some (B0, j, b) : Option (β × J × V))) ≤
        (if nused (stB Y ch B t a).1 = 0 then 0 else
          ENNReal.ofReal (Λ (stB Y ch B t a) * ∏ B' ∈ univ.erase B, Mf (stB Y ch B' t a))) +
        (if B = B0 ∧ nused (stB Y ch B0 t a).1 = 0 then
          ENNReal.ofReal eps * ENNReal.ofReal (∏ B, Mf (stB Y ch B t a)) else 0) := by
      intro B
      simp only [hstB]
      by_cases hB : B = B0
      · subst hB
        simp only [Function.update_self, hnu, if_false]
        have e : ∀ o : Obs ι, ENNReal.ofReal
            (Λ (upd Y B (some (B, j, b) : Option (β × J × V)) o (stB Y ch B t a)) *
            ∏ B' ∈ univ.erase B, Mf (Function.update (fun B => stB Y ch B t a) B
              (upd Y B (some (B, j, b) : Option (β × J × V)) o (stB Y ch B t a)) B')) =
            ENNReal.ofReal (Λ (upd Y B (some (B, j, b) : Option (β × J × V)) o (stB Y ch B t a))) *
              ENNReal.ofReal (∏ B' ∈ univ.erase B, Mf (stB Y ch B' t a)) := fun o => by
          rw [ENNReal.ofReal_mul (hΛ0 _)]
          congr 2
          exact prod_congr rfl fun B' hB' => by rw [Function.update_of_ne (ne_of_mem_erase hB')]
        simp only [e]
        rw [lintegral_mul_const _ (measurable_upd (stB Y ch B t a) B j b hΛ.meas),
          lint_upd hg0 hg1 (stB Y ch B t a) B j b hΛ0 hΛ.meas (hΛ.int _ j b hfree),
          ← ENNReal.ofReal_mul (hEn Λ hΛ0)]
        have hE := hΛ.le (stB Y ch B t a) j b hfree
        rw [one_mul] at hE
        by_cases hu : nused (stB Y ch B t a).1 = 0
        · have hinit : stB Y ch B t a = init ι J V := stB_init ch B t a ((nused_eq_zero _).1 hu)
          simp only [hu, if_true, true_and, zero_add]
          have hprod : ∏ B', Mf (stB Y ch B' t a) = ∏ B' ∈ univ.erase B, Mf (stB Y ch B' t a) := by
            rw [← Finset.mul_prod_erase _ _ (mem_univ B), hinit, hM1, one_mul]
          rw [hprod, ← ENNReal.ofReal_mul ((hΛ0 _).trans hΛi)]
          refine ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => hM0 _))
          exact hE.trans (by rw [hinit]; exact hΛi)
        · simp only [hu, if_false, and_false, add_zero]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hE (prod_nonneg fun _ _ => hM0 _))
      · simp only [Function.update_of_ne hB]
        rw [if_neg (show ¬(B = B0 ∧ nused (stB Y ch B0 t a).1 = 0) from fun h => hB h.1), add_zero]
        by_cases hu : nused (stB Y ch B t a).1 = 0
        · simp [hu]
        · simp only [hu, if_false]
          have hmem : B0 ∈ univ.erase B := mem_erase.2 ⟨Ne.symm hB, mem_univ _⟩
          have e : ∀ o : Obs ι, ENNReal.ofReal (Λ (stB Y ch B t a) *
              ∏ B' ∈ univ.erase B, Mf (Function.update (fun B => stB Y ch B t a) B0
                (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o (stB Y ch B0 t a)) B')) =
              ENNReal.ofReal (Mf (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o
                (stB Y ch B0 t a))) *
                ENNReal.ofReal (Λ (stB Y ch B t a) *
                  ∏ B' ∈ (univ.erase B).erase B0, Mf (stB Y ch B' t a)) := fun o => by
            rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self,
              ← ENNReal.ofReal_mul (hM0 _)]
            congr 1
            rw [mul_left_comm]
            congr 2
            exact prod_congr rfl fun B' hB' => by
              rw [Function.update_of_ne (ne_of_mem_erase hB')]
          simp only [e]
          rw [lintegral_mul_const _ (measurable_upd (stB Y ch B0 t a) B0 j b hM.meas),
            lint_upd hg0 hg1 (stB Y ch B0 t a) B0 j b hM0 hM.meas (hM.int _ j b hfree),
            ← ENNReal.ofReal_mul (hEn Mf hM0)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hE := hM.le (stB Y ch B0 t a) j b hfree
          rw [one_mul] at hE
          have hp : 0 ≤ Λ (stB Y ch B t a) * ∏ B' ∈ (univ.erase B).erase B0, Mf (stB Y ch B' t a) :=
            mul_nonneg (hΛ0 _) (prod_nonneg fun _ _ => hM0 _)
          calc Estep A Mf (stB Y ch B0 t a) j b * (Λ (stB Y ch B t a) *
                ∏ B' ∈ (univ.erase B).erase B0, Mf (stB Y ch B' t a))
              ≤ Mf (stB Y ch B0 t a) * (Λ (stB Y ch B t a) *
                ∏ B' ∈ (univ.erase B).erase B0, Mf (stB Y ch B' t a)) :=
                mul_le_mul_of_nonneg_right hE hp
            _ = Λ (stB Y ch B t a) * ∏ B' ∈ univ.erase B, Mf (stB Y ch B' t a) := by
                rw [← Finset.mul_prod_erase _ _ hmem]; ring
    refine (Finset.sum_le_sum fun B _ => each B).trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    have hf : fresh Y ch t a = if nused (stB Y ch B0 t a).1 = 0 then 1 else 0 := by
      simp [fresh, hc]
    rw [hf]
    by_cases h0 : nused (stB Y ch B0 t a).1 = 0
    · rw [Finset.sum_eq_single B0 (fun B _ hB => if_neg (fun h => hB h.1))
        (fun h => absurd (mem_univ B0) h)]
      simp [h0, Pm]
    · simp [h0]

theorem sumTouchM (μ : Measure A₀) [IsProbabilityMeasure μ] (K : ℕ) :
    ∀ T, (∀ t ≤ T, ∀ h : Hs A₀ ι t, ntouch Y ch t h ≤ K) →
      ∫⁻ h, (Gam Y ch Mf Λ T h + ENNReal.ofReal eps * ((K - ntouch Y ch T h : ℕ) : ℝ≥0∞) *
        Pm Y ch Mf T h) ∂(Renyi.law μ (K0 A ch hch) T) ≤ ENNReal.ofReal eps * K
  | 0, _ => by
    have hG : ∀ h : Hs A₀ ι 0, Gam Y ch Mf Λ 0 h = 0 := fun h => by
      simp [Gam, stB, init, nused]
    have hn : ∀ h : Hs A₀ ι 0, ntouch Y ch 0 h = 0 := fun h => by
      simp [ntouch, stB, init, nused]
    have hP : ∀ h : Hs A₀ ι 0, Pm Y ch Mf 0 h = 1 := fun h => by
      simp [Pm, stB, hM1]
    simp only [hG, hn, hP, zero_add, Nat.sub_zero, mul_one]
    change ∫⁻ _h : A₀, _ ∂μ ≤ _
    rw [lintegral_const, measure_univ, mul_one]
  | T + 1, hK => by
    have := K0_finite hg0 hg1 ch hch
    have := Renyi.finite_law μ (K0 A ch hch) T
    have hmG := meas_Gam (Y := Y) hch hM.meas hΛ.meas
    have hmP := meas_Pm (Y := Y) hch hM.meas
    have hmn := meas_ntouch (Y := Y) hch
    have hmF : ∀ t, Measurable fun h : Hs A₀ ι t => Gam Y ch Mf Λ t h +
        ENNReal.ofReal eps * ((K - ntouch Y ch t h : ℕ) : ℝ≥0∞) * Pm Y ch Mf t h := fun t =>
      (hmG t).add ((measurable_const.mul ((measurable_of_countable
        (fun n : ℕ => ((K - n : ℕ) : ℝ≥0∞))).comp (hmn t))).mul (hmP t))
    change ∫⁻ z, (Gam Y ch Mf Λ (T + 1) z + ENNReal.ofReal eps *
        ((K - ntouch Y ch (T + 1) z : ℕ) : ℝ≥0∞) * Pm Y ch Mf (T + 1) z)
      ∂(Renyi.law μ (K0 A ch hch) T ⊗ₘ K0 A ch hch T) ≤ _
    rw [Measure.lintegral_compProd (hmF (T + 1))]
    have inner : ∀ a : Hs A₀ ι T, ∫⁻ o, (Gam Y ch Mf Λ (T + 1) (a, o) + ENNReal.ofReal eps *
        ((K - ntouch Y ch (T + 1) (a, o) : ℕ) : ℝ≥0∞) * Pm Y ch Mf (T + 1) (a, o))
        ∂(K0 A ch hch T a) ≤ Gam Y ch Mf Λ T a + ENNReal.ofReal eps *
          ((K - ntouch Y ch T a : ℕ) : ℝ≥0∞) * Pm Y ch Mf T a := by
      intro a
      have hn : ∀ o, ntouch Y ch (T + 1) ((a, o) : Hs A₀ ι T × Obs ι) =
          ntouch Y ch T a + fresh Y ch T a := fun o => ntouch_succ (Y := Y) ch hLeg T a o
      have hbud : ntouch Y ch T a + fresh Y ch T a ≤ K := by
        rw [← hn (false, 0)]; exact hK (T + 1) le_rfl _
      simp only [hn]
      have hG' : Measurable fun o : Obs ι => Gam Y ch Mf Λ (T + 1) ((a, o) : Hs A₀ ι T × Obs ι) :=
        (hmG (T + 1)).comp measurable_prodMk_left
      have hP' : Measurable fun o : Obs ι => Pm Y ch Mf (T + 1) ((a, o) : Hs A₀ ι T × Obs ι) :=
        (hmP (T + 1)).comp measurable_prodMk_left
      rw [lintegral_add_left hG', lintegral_const_mul _ hP']
      have g1 := innerG (Y := Y) hg0 hg1 hch hLeg hM hM0 hM1 hΛ hΛ0 hΛi T a
      have p1 := innerP (Y := Y) hg0 hg1 hch hLeg hM hM0 T a
      refine (add_le_add g1 (mul_le_mul' le_rfl p1)).trans (le_of_eq ?_)
      · have e : ((K - ntouch Y ch T a : ℕ) : ℝ≥0∞) =
              (fresh Y ch T a : ℝ≥0∞) + ((K - (ntouch Y ch T a + fresh Y ch T a) : ℕ) : ℝ≥0∞) := by
            rw [← Nat.cast_add]; congr 1; omega
        rw [e]; ring
    calc ∫⁻ a, ∫⁻ o, _ ∂(K0 A ch hch T a) ∂(Renyi.law μ (K0 A ch hch) T)
        ≤ ∫⁻ a, (Gam Y ch Mf Λ T a + ENNReal.ofReal eps *
          ((K - ntouch Y ch T a : ℕ) : ℝ≥0∞) * Pm Y ch Mf T a) ∂(Renyi.law μ (K0 A ch hch) T) :=
          lintegral_mono inner
      _ ≤ ENNReal.ofReal eps * K := sumTouchM μ K T fun t ht h => hK t (by omega) h

end

end Moulin.Proof.Renyi.Ad.InterM
