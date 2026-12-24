import Moulin.Model.Renyi.Adaptive
import Moulin.Proof.Renyi.BlockDens

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

noncomputable def baseR (A : Acts Y V) (m : Move β J V) : Measure (Obs ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (false, 0)
  | some m => ENNReal.ofReal (A.g m.2.1 m.2.2) • (γ ι).map (fun z => (true, mask (Y.I m.2.1) z)) +
      ENNReal.ofReal (1 - A.g m.2.1 m.2.2) • Measure.dirac (false, 0)

noncomputable def kd (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (m : Move β J V) (o : Obs ι) : ℝ :=
  match (m : Option (β × J × V)) with
  | none => 1
  | some m => if o.1 then A.p m.2.1 m.2.2 (x m.1) / A.g m.2.1 m.2.2 * nI ρ A m.2.1 m.2.2 o.2 (x m.1)
      else (1 - A.p m.2.1 m.2.2 (x m.1)) / (1 - A.g m.2.1 m.2.2)

lemma kd_none (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (o : Obs ι) :
    kd ρ A x (none : Option (β × J × V)) o = 1 := rfl

lemma kd_some (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (B : β) (j : J) (b : V) (o : Obs ι) :
    kd ρ A x (some (B, j, b) : Option (β × J × V)) o = if o.1 then
      A.p j b (x B) / A.g j b * nI ρ A j b o.2 (x B) else (1 - A.p j b (x B)) / (1 - A.g j b) := rfl

lemma nI_eq_k1 {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    nI ρ A j b y x = ∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((x + A.v j b) i) (y i) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  unfold nI
  refine prod_congr rfl fun i _ => ?_
  have h := k1_mul hφ ((x + A.v j b) i) (y i)
  have hp : 0 < n1 1 (y i) := by unfold n1; positivity
  have e : y i - A.v j b i - x i = y i - (x + A.v j b) i := by rw [Pi.add_apply]; ring
  rw [div_eq_iff hp.ne', e]
  unfold n1
  rw [← h]; ring

lemma nI_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    0 < nI ρ A j b y x := by
  rw [nI_eq_k1 hρ]
  exact prod_pos fun i _ => k1_pos (by linarith) _ _

lemma nI_congr (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) {y y' : ι → ℝ} (x : ι → ℝ)
    (h : ∀ i ∈ Y.I j, y i = y' i) : nI ρ A j b y x = nI ρ A j b y' x := by
  unfold nI; exact prod_congr rfl fun i hi => by rw [h i hi]

lemma nI_mask (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    nI ρ A j b (mask (Y.I j) y) x = nI ρ A j b y x :=
  nI_congr ρ A j b x fun i hi => by simp [mask, hi]

lemma nI_merge (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) (y z x : ι → ℝ) :
    nI ρ A j b (merge (Y.I j) y z) x = nI ρ A j b z x :=
  nI_congr ρ A j b x fun i hi => by simp [merge, hi]

lemma measurable_nI {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (x : ι → ℝ) :
    Measurable fun y => nI ρ A j b y x := by
  simp only [nI_eq_k1 hρ]
  exact Finset.measurable_prod _ fun i _ => (measurable_k1 _ _).comp (measurable_pi_apply i)

lemma merge_mask (T : Finset ι) (y z : ι → ℝ) : merge T y (mask T z) = merge T y z := by
  funext i; by_cases hi : i ∈ T <;> simp [merge, mask, hi]

lemma measurable_mask' (T : Finset ι) : Measurable (mask T) := measurable_mask T

theorem lint_respond {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V} (hg0 : ∀ j b, 0 < A.g j b)
    (hg1 : ∀ j b, A.g j b < 1) (hp0 : ∀ j b x, 0 ≤ A.p j b x) (hp1 : ∀ j b x, A.p j b x ≤ 1)
    (x : β → ι → ℝ) (m : Option (β × J × V)) {f : Obs ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ o, f o ∂(respond ρ A x m) = ∫⁻ o, f o * ENNReal.ofReal (kd ρ A x m o) ∂(baseR A m) := by
  rcases m with _ | ⟨B, j, b⟩
  · simp [respond, baseR, kd, lintegral_dirac' _ hf]
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have hg := hg0 j b
  have hg' := hg1 j b
  have hw : Measurable fun w : ι → ℝ => ((true, w) : Obs ι) := measurable_const.prodMk measurable_id
  have hmA : Measurable fun z : ι → ℝ => mask (Y.I j) (x B + A.v j b + √(1 - ρ ^ 2) • z) :=
    (measurable_mask' _).comp (by fun_prop)
  have hmk : Measurable fun y : ι → ℝ =>
      ENNReal.ofReal (∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((x B + A.v j b) i) (y i)) :=
    (measurable_prod_k1 _ _ _).ennreal_ofReal
  have hk : Measurable fun o : Obs ι =>
      f o * ENNReal.ofReal (kd ρ A x (some (B, j, b) : Option (β × J × V)) o) := by
    refine hf.mul (Measurable.ennreal_ofReal ?_)
    rw [show kd ρ A x (some (B, j, b) : Option (β × J × V)) = fun o : Obs ι => if o.1 then
      A.p j b (x B) / A.g j b * nI ρ A j b o.2 (x B) else (1 - A.p j b (x B)) / (1 - A.g j b) from
      funext fun o => kd_some ρ A x B j b o]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_const.mul ((measurable_nI hρ A j b (x B)).comp measurable_snd)) measurable_const
  have acc1 : ∫⁻ o, f o ∂((γ ι).map fun z =>
      ((true, mask (Y.I j) (x B + A.v j b + √(1 - ρ ^ 2) • z)) : Obs ι)) =
      ∫⁻ y, ENNReal.ofReal (∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((x B + A.v j b) i) (y i)) *
        f (true, mask (Y.I j) y) ∂(γ ι) := by
    rw [lintegral_map hf (measurable_const.prodMk hmA)]
    have e1 := lintegral_map (μ := γ ι) (hf.comp hw) hmA
    rw [map_mask hφ, lintegral_map (hf.comp hw) (measurable_mask' _)] at e1
    have e2 := lintegral_withDensity_eq_lintegral_mul (γ ι) hmk
      ((hf.comp hw).comp (measurable_mask' (Y.I j)))
    exact (e2.symm.trans e1).symm
  have acc2 : ∫⁻ o, f o * ENNReal.ofReal (kd ρ A x (some (B, j, b) : Option (β × J × V)) o)
      ∂((γ ι).map fun z => ((true, mask (Y.I j) z) : Obs ι)) =
      ENNReal.ofReal (A.p j b (x B) / A.g j b) *
        ∫⁻ y, ENNReal.ofReal (∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((x B + A.v j b) i) (y i)) *
          f (true, mask (Y.I j) y) ∂(γ ι) := by
    rw [lintegral_map hk (measurable_const.prodMk (measurable_mask' _))]
    refine (lintegral_congr fun y => ?_).trans (lintegral_const_mul _ ?_)
    · simp only [kd_some, if_true]
      rw [nI_mask, nI_eq_k1 hρ, ENNReal.ofReal_mul (div_nonneg (hp0 j b _) hg.le)]
      ring
    · exact hmk.mul (hf.comp (measurable_const.prodMk (measurable_mask' _)))
  simp only [respond, stepM, baseR]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hk,
    acc1, acc2]
  simp only [smul_eq_mul, kd_some, Bool.false_eq_true, if_false]
  congr 1
  · rw [← mul_assoc, ← ENNReal.ofReal_mul hg.le, mul_div_cancel₀ _ hg.ne']
  · rw [mul_comm (f _), ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
      mul_div_cancel₀ _ (by linarith : (1 : ℝ) - A.g j b ≠ 0)]

noncomputable def K0 (A : Acts Y V) (ch : ∀ t, Hs A₀ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (t : ℕ) : Kernel (Hs A₀ ι t) (Obs ι) :=
  stepK (baseR A) (ch t) (hch t)

lemma baseR_univ {A : Acts Y V} (hg0 : ∀ j b, 0 ≤ A.g j b) (hg1 : ∀ j b, A.g j b ≤ 1)
    (m : Move β J V) : baseR A m Set.univ = 1 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, b⟩
  · simp [baseR]
  · simp only [baseR, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _)]
    rw [Measure.map_apply (measurable_const.prodMk (measurable_mask' _)) MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (hg0 j b) (by linarith [hg1 j b])]; simp

lemma respond_univ {ρ : ℝ} {A : Acts Y V} (hp0 : ∀ j b x, 0 ≤ A.p j b x)
    (hp1 : ∀ j b x, A.p j b x ≤ 1) (x : β → ι → ℝ) (m : Move β J V) :
    respond ρ A x m Set.univ = 1 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, b⟩
  · simp [respond]
  · simp only [respond, stepM, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _)]
    have hG : Measurable fun z : ι → ℝ =>
        ((true, mask (Y.I j) (x B + A.v j b + √(1 - ρ ^ 2) • z)) : Obs ι) :=
      measurable_const.prodMk ((measurable_mask' (Y.I j)).comp
        (show Measurable fun z : ι → ℝ => x B + A.v j b + √(1 - ρ ^ 2) • z by fun_prop))
    have := (Measure.isProbabilityMeasure_map_iff (μ := γ ι) hG.aemeasurable).2 inferInstance
    rw [measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (hp0 j b _) (sub_nonneg.2 (hp1 j b (x B)))]; simp

def upd (Y : Layout ι J) (B : β) (m : Move β J V) (o : Obs ι) (s : St ι J V) : St ι J V :=
  match (m : Option (β × J × V)) with
  | none => s
  | some m => if m.1 = B then (if o.1 then accU Y s m.2.1 m.2.2 o.2 else rejU s m.2.1 m.2.2) else s

def stB (Y : Layout ι J) (ch : ∀ t, Hs A₀ ι t → Move β J V) (B : β) : ∀ t, Hs A₀ ι t → St ι J V
  | 0 => fun _ => init ι J V
  | t + 1 => fun h : Hs A₀ ι t × Obs ι => upd Y B (ch t h.1) h.2 (stB Y ch B t h.1)

lemma stB_succ (ch : ∀ t, Hs A₀ ι t → Move β J V) (B : β) (t : ℕ) (h : Hs A₀ ι t) (o : Obs ι) :
    stB Y ch B (t + 1) ((h, o) : Hs A₀ ι t × Obs ι) = upd Y B (ch t h) o (stB Y ch B t h) := rfl

lemma upd_other {B B' : β} (hB : B' ≠ B) (j : J) (b : V) (o : Obs ι) (s : St ι J V) :
    upd Y B (some (B', j, b) : Option (β × J × V)) o s = s := by simp [upd, hB]

lemma upd_self_acc (B : β) (j : J) (b : V) (z : ι → ℝ) (s : St ι J V) :
    upd Y B (some (B, j, b) : Option (β × J × V)) (true, z) s = accU Y s j b z := by simp [upd]

lemma upd_self_rej (B : β) (j : J) (b : V) (z : ι → ℝ) (s : St ι J V) :
    upd Y B (some (B, j, b) : Option (β × J × V)) (false, z) s = rejU s j b := by simp [upd]

lemma upd_none (B : β) (o : Obs ι) (s : St ι J V) :
    upd Y B (none : Option (β × J × V)) o s = s := rfl

lemma used_of_ne (ch : ∀ t, Hs A₀ ι t → Move β J V) (B : β) :
    ∀ t (h : Hs A₀ ι t) (j : J), (stB Y ch B t h).1 j ≠ none → (B, j) ∈ used ch t h
  | 0, h, j, hj => by simp [stB, init] at hj
  | t + 1, h, j, hj => by
    obtain ⟨h', o⟩ := h
    rw [stB_succ] at hj
    change (B, j) ∈ (match (ch t h' : Option (β × J × V)) with
      | none => used ch t h'
      | some m => insert (m.1, m.2.1) (used ch t h'))
    rcases hc : (ch t h' : Option (β × J × V)) with _ | ⟨B', j', b⟩
    · rw [hc] at hj; exact used_of_ne ch B t h' j hj
    · rw [hc] at hj
      simp only [mem_insert, Prod.mk.injEq]
      by_cases hB : B' = B
      · subst hB
        by_cases hjj : j = j'
        · exact Or.inl ⟨rfl, hjj⟩
        · right
          refine used_of_ne ch B' t h' j fun h0 => hj ?_
          rcases o with ⟨_ | _, z⟩
          · simp [upd, rejU, Function.update_of_ne hjj, h0]
          · simp [upd, accU, Function.update_of_ne hjj, h0]
      · right
        exact used_of_ne ch B t h' j (by rwa [upd_other hB] at hj)

lemma free_of_legal {ch : ∀ t, Hs A₀ ι t → Move β J V} (hL : Legal ch) {t : ℕ} {h : Hs A₀ ι t}
    {B : β} {j : J} {b : V} (hm : ch t h = (some (B, j, b) : Option (β × J × V))) :
    (stB Y ch B t h).1 j = none := by
  by_contra hc
  exact hL t h B j b hm (used_of_ne ch B t h j hc)

lemma stB_init (ch : ∀ t, Hs A₀ ι t → Move β J V) (B : β) :
    ∀ t (h : Hs A₀ ι t), (∀ j, (stB Y ch B t h).1 j = none) → stB Y ch B t h = init ι J V
  | 0, _, _ => rfl
  | t + 1, h, hj => by
    obtain ⟨h', o⟩ := h
    rw [stB_succ] at hj ⊢
    rcases hc : (ch t h' : Option (β × J × V)) with _ | ⟨B', j', b⟩
    · rw [hc] at hj; exact stB_init ch B t h' hj
    · rw [hc] at hj
      by_cases hB : B' = B
      · subst hB
        exfalso
        have := hj j'
        rcases o with ⟨_ | _, z⟩ <;> simp [upd, accU, rejU] at this
      · rw [upd_other hB] at hj ⊢; exact stB_init ch B t h' hj

lemma nused_eq_zero (d : Dst J V) : nused d = 0 ↔ ∀ j, d j = none := by
  unfold nused
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

lemma meas_countable {α D Z γ' : Type} [MeasurableSpace α] [Countable D] [MeasurableSpace Z]
    [MeasurableSpace γ'] {S : α → D} (hS : ∀ d, MeasurableSet {x | S x = d}) {Yf : α → Z}
    (hY : Measurable Yf) {f : D → Z → γ'} (hf : ∀ d, Measurable (f d)) :
    Measurable fun x => f (S x) (Yf x) := by
  intro T hT
  have e : (fun x => f (S x) (Yf x)) ⁻¹' T = ⋃ d, {x | S x = d} ∩ Yf ⁻¹' (f d ⁻¹' T) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨S x, rfl, h⟩, by rintro ⟨d, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun d => (hS d).inter (hY (hf d hT))

instance : Countable (Dst J V) := inferInstanceAs (Countable (J → Option (V × Bool)))

def updD (B : β) (m : Move β J V) (b : Bool) (d : Dst J V) : Dst J V :=
  match (m : Option (β × J × V)) with
  | none => d
  | some m => if m.1 = B then Function.update d m.2.1 (some (m.2.2, b)) else d

lemma upd_fst (B : β) (m : Move β J V) (o : Obs ι) (s : St ι J V) :
    (upd Y B m o s).1 = updD B m o.1 s.1 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B', j, b⟩
  · rfl
  · by_cases hB : B' = B
    · subst hB; rcases o with ⟨_ | _, z⟩ <;> simp [upd, updD, accU, rejU]
    · simp [upd, updD, hB]

def updY (Y : Layout ι J) (B : β) (m : Move β J V) (b : Bool) (y z : ι → ℝ) : ι → ℝ :=
  match (m : Option (β × J × V)) with
  | none => y
  | some m => if m.1 = B ∧ b = true then merge (Y.I m.2.1) y z else y

lemma upd_snd (B : β) (m : Move β J V) (o : Obs ι) (s : St ι J V) :
    (upd Y B m o s).2 = updY Y B m o.1 s.2 o.2 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B', j, b⟩
  · rfl
  · by_cases hB : B' = B
    · subst hB; rcases o with ⟨_ | _, z⟩ <;> simp [upd, updY, accU, rejU]
    · simp [upd, updY, hB]

lemma measurable_updY (B : β) (m : Move β J V) (b : Bool) :
    Measurable fun p : (ι → ℝ) × (ι → ℝ) => updY Y B m b p.1 p.2 := by
  rcases (m : Option (β × J × V)) with _ | ⟨B', j, a⟩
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
theorem meas_stB (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (B : β) :
    ∀ t, (∀ d, MeasurableSet {h : Hs A₀ ι t | (stB Y ch B t h).1 = d}) ∧
      Measurable fun h : Hs A₀ ι t => (stB Y ch B t h).2
  | 0 => ⟨fun d => by
      change MeasurableSet {_h : Hs A₀ ι 0 | (init ι J V).1 = d}; exact MeasurableSet.const _,
    measurable_const⟩
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := meas_stB ch hch B t
    have hmv : ∀ m : Move β J V, MeasurableSet {p : Hs A₀ ι t × Obs ι | ch t p.1 = m} := fun m =>
      measurable_fst (hch t (measurableSet_singleton m))
    have hb : ∀ b : Bool, MeasurableSet {p : Hs A₀ ι t × Obs ι | p.2.1 = b} := fun b =>
      (measurable_fst.comp measurable_snd) (measurableSet_singleton b)
    have hd : ∀ d : Dst J V, MeasurableSet {p : Hs A₀ ι t × Obs ι | (stB Y ch B t p.1).1 = d} :=
      fun d => measurable_fst (ih1 d)
    constructor
    · intro d
      classical
      show MeasurableSet {p : Hs A₀ ι t × Obs ι | (upd Y B (ch t p.1) p.2 (stB Y ch B t p.1)).1 = d}
      simp only [upd_fst]
      have e : {p : Hs A₀ ι t × Obs ι | updD B (ch t p.1) p.2.1 (stB Y ch B t p.1).1 = d} =
          ⋃ k : Move β J V × Bool × Dst J V, if updD B k.1 k.2.1 k.2.2 = d then
            {p : Hs A₀ ι t × Obs ι | ch t p.1 = k.1} ∩ {p | p.2.1 = k.2.1} ∩
              {p | (stB Y ch B t p.1).1 = k.2.2} else ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro he
          refine ⟨(ch t p.1, p.2.1, (stB Y ch B t p.1).1), ?_⟩
          simp [he]
        · rintro ⟨⟨m, b, d0⟩, hk⟩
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
    · show Measurable fun p : Hs A₀ ι t × Obs ι => (upd Y B (ch t p.1) p.2 (stB Y ch B t p.1)).2
      simp only [upd_snd]
      refine meas_countable (S := fun p : Hs A₀ ι t × Obs ι => (ch t p.1, p.2.1)) (fun k => ?_)
        ((ih2.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        (f := fun (k : Move β J V × Bool) (q : (ι → ℝ) × (ι → ℝ)) => updY Y B k.1 k.2 q.1 q.2)
        fun k => measurable_updY B k.1 k.2
      have : {p : Hs A₀ ι t × Obs ι | (ch t p.1, p.2.1) = k} =
          {p | ch t p.1 = k.1} ∩ {p | p.2.1 = k.2} := by
        ext p; simp [Prod.ext_iff]
      rw [this]; exact (hmv _).inter (hb _)

variable (Y) in
theorem meas_state (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (B : β)
    (t : ℕ) {γ' : Type} [MeasurableSpace γ'] {f : St ι J V → γ'}
    (hf : ∀ d, Measurable fun y => f (d, y)) : Measurable fun h : Hs A₀ ι t => f (stB Y ch B t h) :=
  meas_countable (S := fun h => (stB Y ch B t h).1) (meas_stB Y ch hch B t).1
    (meas_stB Y ch hch B t).2 (f := fun d y => f (d, y)) hf

end Moulin.Proof.Renyi.Ad.Inter
