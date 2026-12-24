import Moulin.Proof.Renyi.AdInterProc
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

lemma measurable_accU (s : St ι J V) (j : J) (b : V) {Φ : St ι J V → ℝ}
    (hm : ∀ d, Measurable fun y => Φ (d, y)) : Measurable fun z => Φ (accU Y s j b z) := by
  have : Measurable fun z : ι → ℝ => merge (Y.I j) s.2 z := by
    refine Measurable.of_eval fun i => ?_
    simp only [merge]; split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  exact (hm _).comp this

lemma measurable_upd (s : St ι J V) (B : β) (j : J) (b : V) {Φ : St ι J V → ℝ}
    (hm : ∀ d, Measurable fun y => Φ (d, y)) :
    Measurable fun o : Obs ι => ENNReal.ofReal (Φ (upd Y B (some (B, j, b) : Option (β × J × V)) o s)) := by
  have e : (fun o : Obs ι => Φ (upd Y B (some (B, j, b) : Option (β × J × V)) o s)) =
      fun o => if o.1 then Φ (accU Y s j b o.2) else Φ (rejU s j b) := by
    funext o; rcases o with ⟨_ | _, z⟩ <;> simp [upd_self_acc, upd_self_rej]
  refine Measurable.ennreal_ofReal ?_
  rw [e]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((measurable_accU s j b hm).comp measurable_snd) measurable_const

theorem lint_upd {A : Acts Y V} (hg0 : ∀ j b, 0 ≤ A.g j b) (hg1 : ∀ j b, A.g j b ≤ 1)
    (s : St ι J V) (B : β) (j : J) (b : V) {Φ : St ι J V → ℝ} (h0 : ∀ s, 0 ≤ Φ s)
    (hm : ∀ d, Measurable fun y => Φ (d, y)) (hi : Integrable (fun z => Φ (accU Y s j b z)) (γ ι)) :
    ∫⁻ o, ENNReal.ofReal (Φ (upd Y B (some (B, j, b) : Option (β × J × V)) o s))
        ∂(baseR A (some (B, j, b) : Option (β × J × V))) = ENNReal.ofReal (Estep A Φ s j b) := by
  have hF := measurable_upd (Y := Y) s B j b hm
  simp only [baseR]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hF,
    lintegral_map hF (measurable_const.prodMk (measurable_mask' _))]
  simp only [upd_self_acc, upd_self_rej, accU, merge_mask, smul_eq_mul]
  have e2 : ∫⁻ z, ENNReal.ofReal (Φ (accU Y s j b z)) ∂(γ ι) =
      ENNReal.ofReal (∫ z, Φ (accU Y s j b z) ∂(γ ι)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z => h0 _)).symm
  simp only [accU] at e2
  rw [e2, Estep, ← ENNReal.ofReal_mul (hg0 j b), ← ENNReal.ofReal_mul (sub_nonneg.2 (hg1 j b)),
    ← ENNReal.ofReal_add (mul_nonneg (hg0 j b) (integral_nonneg fun z => h0 _))
      (mul_nonneg (sub_nonneg.2 (hg1 j b)) (h0 _))]
  rfl

lemma prod_split (Φ : β → St ι J V → ℝ) (B0 : β) (sB : β → St ι J V) (s' : St ι J V) :
    ∏ B, Φ B (Function.update sB B0 s' B) = Φ B0 s' * ∏ B ∈ univ.erase B0, Φ B (sB B) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ B0), Function.update_self]
  congr 1
  exact prod_congr rfl fun B hB => by rw [Function.update_of_ne (ne_of_mem_erase hB)]

lemma upd_eq_update (ch : ∀ t, Hs A₀ ι t → Move β J V) (t : ℕ) (a : Hs A₀ ι t) (o : Obs ι)
    (B0 : β) (j : J) (b : V) (hc : ch t a = (some (B0, j, b) : Option (β × J × V))) :
    (fun B => upd Y B (ch t a) o (stB Y ch B t a)) =
      Function.update (fun B => stB Y ch B t a) B0 (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o
        (stB Y ch B0 t a)) := by
  funext B
  by_cases hB : B = B0
  · subst hB; rw [Function.update_self, hc]
  · rw [Function.update_of_ne hB, hc, upd_other (Ne.symm hB)]

theorem supProd {A : Acts Y V} (hg0 : ∀ j b, 0 ≤ A.g j b) (hg1 : ∀ j b, A.g j b ≤ 1)
    (μ : Measure A₀) [IsProbabilityMeasure μ] {ch : ∀ t, Hs A₀ ι t → Move β J V}
    (hch : ∀ t, Measurable (ch t)) (Φ : β → St ι J V → ℝ) {c : ℝ} (hc : 1 ≤ c)
    (h0 : ∀ B s, 0 ≤ Φ B s) (hm : ∀ B d, Measurable fun y => Φ B (d, y))
    (hstep : ∀ t (h : Hs A₀ ι t) B j b, ch t h = (some (B, j, b) : Option (β × J × V)) →
      Integrable (fun z => Φ B (accU Y (stB Y ch B t h) j b z)) (γ ι) ∧
      Estep A (Φ B) (stB Y ch B t h) j b ≤ c * Φ B (stB Y ch B t h)) :
    ∀ T, ∫⁻ h, ENNReal.ofReal (∏ B, Φ B (stB Y ch B T h)) ∂(Renyi.law μ (K0 A ch hch) T) ≤
      ENNReal.ofReal c ^ T * ENNReal.ofReal (∏ B, Φ B (init ι J V))
  | 0 => by
    change ∫⁻ _h : A₀, ENNReal.ofReal (∏ B, Φ B (init ι J V)) ∂μ ≤ ENNReal.ofReal c ^ 0 * _
    rw [lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
  | T + 1 => by
    have := K0_finite hg0 hg1 ch hch
    have := Renyi.finite_law μ (K0 A ch hch) T
    have hmP : ∀ t, Measurable fun h : Hs A₀ ι t => ENNReal.ofReal (∏ B, Φ B (stB Y ch B t h)) :=
      fun t => (Finset.measurable_prod _ fun B _ => meas_state Y ch hch B t (hm B)).ennreal_ofReal
    have hF : Measurable fun z : Hs A₀ ι T × Obs ι =>
        ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) z)) := hmP (T + 1)
    change ∫⁻ z, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) z))
      ∂(Renyi.law μ (K0 A ch hch) T ⊗ₘ K0 A ch hch T) ≤ _
    rw [Measure.lintegral_compProd hF]
    have hc1 : 1 ≤ ENNReal.ofReal c := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc
    have inner : ∀ a : Hs A₀ ι T, ∫⁻ o, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o)))
        ∂(K0 A ch hch T a) ≤ ENNReal.ofReal c * ENNReal.ofReal (∏ B, Φ B (stB Y ch B T a)) := by
      intro a
      have hK : K0 A ch hch T a = baseR A (ch T a) := rfl
      rcases hc : (ch T a : Option (β × J × V)) with _ | ⟨B0, j, b⟩
      · rw [hK, hc]
        have hd : Measurable fun o : Obs ι => ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o))) :=
          hF.comp measurable_prodMk_left
        change ∫⁻ o, _ ∂(Measure.dirac (false, 0)) ≤ _
        rw [lintegral_dirac' _ hd]
        change ENNReal.ofReal (∏ B, Φ B (upd Y B (ch T a) (false, 0) (stB Y ch B T a))) ≤ _
        rw [hc]
        exact le_mul_of_one_le_left zero_le' hc1
      · obtain ⟨hi, hle⟩ := hstep T a B0 j b hc
        set s0 := stB Y ch B0 T a
        have e : ∀ o : Obs ι, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o))) =
            ENNReal.ofReal (Φ B0 (upd Y B0 (some (B0, j, b) : Option (β × J × V)) o s0)) *
              ENNReal.ofReal (∏ B ∈ univ.erase B0, Φ B (stB Y ch B T a)) := fun o => by
          change ENNReal.ofReal (∏ B, Φ B ((fun B => upd Y B (ch T a) o (stB Y ch B T a)) B)) = _
          rw [upd_eq_update ch T a o B0 j b hc, prod_split,
            ENNReal.ofReal_mul (h0 _ _)]
        simp only [e]
        rw [hK, hc, lintegral_mul_const _ (measurable_upd s0 B0 j b (hm B0)),
          lint_upd hg0 hg1 s0 B0 j b (h0 B0) (hm B0) hi, ← Finset.mul_prod_erase _ _ (mem_univ B0),
          ENNReal.ofReal_mul (h0 _ _), ← mul_assoc,
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ c by linarith)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl
    calc ∫⁻ a, ∫⁻ o, ENNReal.ofReal (∏ B, Φ B (stB Y ch B (T + 1) (a, o))) ∂(K0 A ch hch T a)
          ∂(Renyi.law μ (K0 A ch hch) T)
        ≤ ∫⁻ a, ENNReal.ofReal c * ENNReal.ofReal (∏ B, Φ B (stB Y ch B T a))
          ∂(Renyi.law μ (K0 A ch hch) T) := lintegral_mono inner
      _ = ENNReal.ofReal c * ∫⁻ a, ENNReal.ofReal (∏ B, Φ B (stB Y ch B T a))
          ∂(Renyi.law μ (K0 A ch hch) T) := lintegral_const_mul _ (hmP T)
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c ^ T * ENNReal.ofReal (∏ B, Φ B (init ι J V))) :=
          by gcongr; exact supProd hg0 hg1 μ hch Φ hc h0 hm hstep T
      _ = _ := by ring

lemma prod_sub_le {κ : Type} [DecidableEq κ] (s : Finset κ) (a b : κ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, b i ≤ a i) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (a i - b i) * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, sum_insert hk, erase_insert hk]
    have ha : ∀ i, 0 ≤ a i := fun i => (hb i).trans (hab i)
    have hsum : ∑ i ∈ s, (a i - b i) * ∏ j ∈ (insert k s).erase i, a j =
        a k * ∑ i ∈ s, (a i - b i) * ∏ j ∈ s.erase i, a j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [erase_insert_of_ne hik.symm, prod_insert (fun h => hk (mem_of_mem_erase h))]
      ring
    rw [hsum]
    have h1 : 0 ≤ ∏ i ∈ s, b i := prod_nonneg fun i _ => hb i
    have h2 : ∏ i ∈ s, b i ≤ ∏ i ∈ s, a i := prod_le_prod₀ (fun i _ => hb i) fun i _ => hab i
    have h3 : 0 ≤ ∑ i ∈ s, (a i - b i) * ∏ j ∈ s.erase i, a j :=
      sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (hab i)) (prod_nonneg fun j _ => ha j)
    nlinarith [hab k, hb k, ha k]

end Moulin.Proof.Renyi.Ad.Inter
