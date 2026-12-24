import Moulin.Proof.Outcomes.Lab
import Moulin.Proof.Renyi.AdInterSup

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Outcomes.InterD

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

abbrev ObsL (D ι : Type) := Option D × Obs ι

abbrev HsL (A₀ D ι : Type) (t : ℕ) := Shared.Mldsa.Renyi.Hist A₀ (fun _ => ObsL D ι) t

def proj (o : ObsL D ι) : ObsD D ι := (if o.2.1 then o.1 else none, o.2.2)

lemma measurable_proj : Measurable (proj (D := D) (ι := ι)) := by
  refine measurable_from_prod_countable_right fun od => ?_
  refine measurable_from_prod_countable_right fun b => ?_
  show Measurable fun y : ι → ℝ => ((if b then od else none, y) : ObsD D ι)
  exact measurable_const.prodMk measurable_id

def projH : ∀ t, HsL A₀ D ι t → HsD A₀ D ι t
  | 0 => fun h => h
  | t + 1 => fun h : HsL A₀ D ι t × ObsL D ι => ((projH t h.1, proj h.2) : HsD A₀ D ι t × ObsD D ι)

lemma measurable_projH : ∀ t, Measurable (projH (A₀ := A₀) (D := D) (ι := ι) t)
  | 0 => measurable_id
  | t + 1 => by
    show Measurable fun h : HsL A₀ D ι t × ObsL D ι =>
      ((projH t h.1, proj h.2) : HsD A₀ D ι t × ObsD D ι)
    exact ((measurable_projH t).comp measurable_fst).prodMk (measurable_proj.comp measurable_snd)

def labm (m : Move β J V) (od : Option D) : Move β J (V × D) :=
  match (m : Option (β × J × V)), od with
  | some m, some d => (some (m.1, m.2.1, (m.2.2, d)) : Option (β × J × (V × D)))
  | _, _ => (none : Option (β × J × (V × D)))

lemma labm_some (B : β) (j : J) (a : V) (d : D) :
    labm (some (B, j, a) : Option (β × J × V)) (some d) =
      (some (B, j, (a, d)) : Option (β × J × (V × D))) := rfl

lemma labm_none (od : Option D) : labm (none : Option (β × J × V)) od =
    (none : Option (β × J × (V × D))) := by
  cases od <;> rfl

lemma labm_some_none (m : β × J × V) : labm (some m : Option (β × J × V)) (none : Option D) =
    (none : Option (β × J × (V × D))) := rfl

variable (Y) in
def stL (ch : ∀ t, HsD A₀ D ι t → Move β J V) (B : β) : ∀ t, HsL A₀ D ι t → St ι J (V × D)
  | 0 => fun _ => init ι J (V × D)
  | t + 1 => fun h : HsL A₀ D ι t × ObsL D ι =>
      upd Y B (labm (ch t (projH t h.1)) h.2.1) h.2.2 (stL ch B t h.1)

lemma stL_succ (ch : ∀ t, HsD A₀ D ι t → Move β J V) (B : β) (t : ℕ) (h : HsL A₀ D ι t)
    (o : ObsL D ι) : stL Y ch B (t + 1) ((h, o) : HsL A₀ D ι t × ObsL D ι) =
      upd Y B (labm (ch t (projH t h)) o.1) o.2 (stL Y ch B t h) := rfl

lemma used_of_neL (ch : ∀ t, HsD A₀ D ι t → Move β J V) (B : β) :
    ∀ t (h : HsL A₀ D ι t) (j : J), (stL Y ch B t h).1 j ≠ none → (B, j) ∈ usedD ch t (projH t h)
  | 0, h, j, hj => by simp [stL, init] at hj
  | t + 1, h, j, hj => by
    obtain ⟨h', o⟩ := h
    rw [stL_succ] at hj
    change (B, j) ∈ (match (ch t (projH t h') : Option (β × J × V)) with
      | none => usedD ch t (projH t h')
      | some m => insert (m.1, m.2.1) (usedD ch t (projH t h')))
    rcases hc : (ch t (projH t h') : Option (β × J × V)) with _ | ⟨B', j', b⟩
    · rw [hc, labm_none, upd_none] at hj; exact used_of_neL ch B t h' j hj
    · rw [hc] at hj
      simp only [mem_insert, Prod.mk.injEq]
      rcases hod : o.1 with _ | d
      · rw [hod, labm_some_none, upd_none] at hj
        exact Or.inr (used_of_neL ch B t h' j hj)
      · rw [hod, labm_some] at hj
        by_cases hB : B' = B
        · subst hB
          by_cases hjj : j = j'
          · exact Or.inl ⟨rfl, hjj⟩
          · right
            refine used_of_neL ch B' t h' j fun h0 => hj ?_
            rcases o with ⟨od, _ | _, z⟩
            · simp [upd, rejU, Function.update_of_ne hjj, h0]
            · simp [upd, accU, Function.update_of_ne hjj, h0]
        · right
          exact used_of_neL ch B t h' j (by rwa [upd_other hB] at hj)

lemma free_of_legalL {ch : ∀ t, HsD A₀ D ι t → Move β J V} (hL : LegalD ch) {t : ℕ}
    {h : HsL A₀ D ι t} {B : β} {j : J} {a : V}
    (hm : ch t (projH t h) = (some (B, j, a) : Option (β × J × V))) :
    (stL Y ch B t h).1 j = none := by
  by_contra hc
  exact hL t (projH t h) B j a hm (used_of_neL ch B t h j hc)

lemma stL_init (ch : ∀ t, HsD A₀ D ι t → Move β J V) (B : β) :
    ∀ t (h : HsL A₀ D ι t), (∀ j, (stL Y ch B t h).1 j = none) → stL Y ch B t h = init ι J (V × D)
  | 0, _, _ => rfl
  | t + 1, h, hj => by
    obtain ⟨h', o⟩ := h
    rw [stL_succ] at hj ⊢
    rcases hm : labm (ch t (projH t h')) o.1 with _ | ⟨B', j', b⟩
    · rw [hm] at hj
      exact stL_init ch B t h' hj
    · rw [hm] at hj
      by_cases hB : B' = B
      · subst hB
        exfalso
        have := hj j'
        rcases o with ⟨od, _ | _, z⟩ <;> simp [upd, accU, rejU] at this
      · rw [upd_other hB] at hj ⊢; exact stL_init ch B t h' hj

lemma sum_nusedL_le (ch : ∀ t, HsD A₀ D ι t → Move β J V) (t : ℕ) (h : HsL A₀ D ι t) :
    ∑ B, nused (stL Y ch B t h).1 ≤ (usedD ch t (projH t h)).card := by
  have e : ∑ B, nused (stL Y ch B t h).1 =
      ((univ : Finset (β × J)).filter fun p => ((stL Y ch p.1 t h).1 p.2).isSome).card := by
    rw [card_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun B _ => ?_
    rw [nused, card_filter]
  rw [e]
  refine card_le_card fun p hp => ?_
  rw [mem_filter] at hp
  exact used_of_neL (Y := Y) ch p.1 t h p.2 (Option.isSome_iff_ne_none.1 hp.2)

variable (Y) in
theorem meas_stL (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (B : β) :
    ∀ t, (∀ dd, MeasurableSet {h : HsL A₀ D ι t | (stL Y ch B t h).1 = dd}) ∧
      Measurable fun h : HsL A₀ D ι t => (stL Y ch B t h).2
  | 0 => ⟨fun dd => by
      change MeasurableSet {_h : HsL A₀ D ι 0 | (init ι J (V × D)).1 = dd}; exact MeasurableSet.const _,
    measurable_const⟩
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := meas_stL ch hch B t
    have hmv : ∀ m : Move β J V, MeasurableSet {p : HsL A₀ D ι t × ObsL D ι | ch t (projH t p.1) = m} :=
      fun m => measurable_fst (((hch t).comp (measurable_projH t)) (measurableSet_singleton m))
    have hl : ∀ od : Option D, MeasurableSet {p : HsL A₀ D ι t × ObsL D ι | p.2.1 = od} := fun od =>
      (measurable_fst.comp measurable_snd) (measurableSet_singleton od)
    have hb : ∀ b : Bool, MeasurableSet {p : HsL A₀ D ι t × ObsL D ι | p.2.2.1 = b} := fun b =>
      (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton b)
    have hd : ∀ dd : Dst J (V × D),
        MeasurableSet {p : HsL A₀ D ι t × ObsL D ι | (stL Y ch B t p.1).1 = dd} :=
      fun dd => measurable_fst (ih1 dd)
    constructor
    · intro dd
      classical
      show MeasurableSet {p : HsL A₀ D ι t × ObsL D ι |
        (upd Y B (labm (ch t (projH t p.1)) p.2.1) p.2.2 (stL Y ch B t p.1)).1 = dd}
      simp only [upd_fst]
      have e : {p : HsL A₀ D ι t × ObsL D ι |
          updD B (labm (ch t (projH t p.1)) p.2.1) p.2.2.1 (stL Y ch B t p.1).1 = dd} =
          ⋃ k : Move β J V × Option D × Bool × Dst J (V × D),
            if updD B (labm k.1 k.2.1) k.2.2.1 k.2.2.2 = dd then
              {p : HsL A₀ D ι t × ObsL D ι | ch t (projH t p.1) = k.1} ∩ {p | p.2.1 = k.2.1} ∩
                {p | p.2.2.1 = k.2.2.1} ∩ {p | (stL Y ch B t p.1).1 = k.2.2.2} else ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro he
          refine ⟨(ch t (projH t p.1), p.2.1, p.2.2.1, (stL Y ch B t p.1).1), ?_⟩
          simp [he]
        · rintro ⟨⟨m, od, b, d0⟩, hk⟩
          split_ifs at hk with hk'
          · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
            simp only [Set.mem_setOf_eq] at h1 h2 h3 h4
            rw [h1, h2, h3, h4]; exact hk'
          · exact hk.elim
      rw [e]
      refine MeasurableSet.iUnion fun k => ?_
      split_ifs
      · exact (((hmv _).inter (hl _)).inter (hb _)).inter (hd _)
      · exact MeasurableSet.empty
    · show Measurable fun p : HsL A₀ D ι t × ObsL D ι =>
        (upd Y B (labm (ch t (projH t p.1)) p.2.1) p.2.2 (stL Y ch B t p.1)).2
      simp only [upd_snd]
      refine meas_countable (S := fun p : HsL A₀ D ι t × ObsL D ι =>
          (labm (ch t (projH t p.1)) p.2.1, p.2.2.1)) (fun k => ?_)
        ((ih2.comp measurable_fst).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (f := fun (k : Move β J (V × D) × Bool) (q : (ι → ℝ) × (ι → ℝ)) => updY Y B k.1 k.2 q.1 q.2)
        fun k => measurable_updY B k.1 k.2
      classical
      have : {p : HsL A₀ D ι t × ObsL D ι | (labm (ch t (projH t p.1)) p.2.1, p.2.2.1) = k} =
          ⋃ q : Move β J V × Option D, if labm q.1 q.2 = k.1 then
            {p : HsL A₀ D ι t × ObsL D ι | ch t (projH t p.1) = q.1} ∩ {p | p.2.1 = q.2} ∩
              {p | p.2.2.1 = k.2} else ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(ch t (projH t p.1), p.2.1), by simp [h1, h2]⟩
        · rintro ⟨⟨m, od⟩, hq⟩
          split_ifs at hq with hq'
          · obtain ⟨⟨h1, h2⟩, h3⟩ := hq
            simp only [Set.mem_setOf_eq] at h1 h2 h3
            rw [h1, h2]; exact ⟨hq', h3⟩
          · exact hq.elim
      rw [this]
      refine MeasurableSet.iUnion fun q => ?_
      split_ifs
      · exact ((hmv _).inter (hl _)).inter (hb _)
      · exact MeasurableSet.empty

variable (Y) in
theorem meas_stateL (ch : ∀ t, HsD A₀ D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (B : β)
    (t : ℕ) {γ' : Type} [MeasurableSpace γ'] {f : St ι J (V × D) → γ'}
    (hf : ∀ d, Measurable fun y => f (d, y)) : Measurable fun h : HsL A₀ D ι t => f (stL Y ch B t h) :=
  meas_countable (S := fun h => (stL Y ch B t h).1) (meas_stL Y ch hch B t).1
    (meas_stL Y ch hch B t).2 (f := fun d y => f (d, y)) hf

noncomputable def baseL (A : ActsD Y V D) (ρ Smax cap : ℝ) (m : Move β J V) : Measure (ObsL D ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (none, (false, 0))
  | some m => ∑ d, ENNReal.ofReal (A.w m.2.1 m.2.2 d) •
      (baseR (A.lab ρ Smax cap) (some (m.1, m.2.1, (m.2.2, d)) : Move β J (V × D))).map
        (fun o => ((some d, o) : ObsL D ι))

lemma baseL_some (A : ActsD Y V D) (ρ Smax cap : ℝ) (B : β) (j : J) (a : V) :
    baseL A ρ Smax cap (some (B, j, a) : Move β J V) = ∑ d, ENNReal.ofReal (A.w j a d) •
      (baseR (A.lab ρ Smax cap) (some (B, j, (a, d)) : Move β J (V × D))).map
        (fun o => ((some d, o) : ObsL D ι)) := rfl

section Base

variable {A : ActsD Y V D} {ρ Smax cap : ℝ}

lemma baseL_univ (h0 : ∀ j a d, 0 ≤ A.g j a d) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (m : Move β J V) : baseL A ρ Smax cap m Set.univ = 1 := by
  rcases hm : (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · simp [baseL]
  · have hu : ∀ d, ((baseR (A.lab ρ Smax cap) (some (B, j, (a, d)) : Move β J (V × D))).map
        (fun o => ((some d, o) : ObsL D ι))) Set.univ = 1 := fun d => by
      rw [Measure.map_apply (by fun_prop : Measurable fun o : Obs ι => ((some d, o) : ObsL D ι))
        MeasurableSet.univ, Set.preimage_univ]
      exact baseR_univ (A := A.lab ρ Smax cap) (fun j b => sum_nonneg fun d _ => h0 j b.1 d)
        (fun j b => (hlt j b.1).le) _
    rw [baseL_some]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    simp only [hu, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => w_nonneg h0 j a d, sum_w hpos, ENNReal.ofReal_one]

lemma measurable_updL (s : St ι J (V × D)) (B : β) (m : Move β J V) {Φ : St ι J (V × D) → ℝ}
    (hm : ∀ dd, Measurable fun y => Φ (dd, y)) :
    Measurable fun o : ObsL D ι => ENNReal.ofReal (Φ (upd Y B (labm m o.1) o.2 s)) := by
  refine measurable_from_prod_countable_right fun od => ?_
  show Measurable fun y : Obs ι => ENNReal.ofReal (Φ (upd Y B (labm m od) y s))
  rcases hl : (labm m od : Option (β × J × (V × D))) with _ | ⟨B', j, b⟩
  · show Measurable fun _ : Obs ι => ENNReal.ofReal (Φ s)
    exact measurable_const
  · by_cases hB : B' = B
    · subst hB; exact measurable_upd s B' j b hm
    · have e : (fun y : Obs ι => ENNReal.ofReal (Φ (upd Y B (some (B', j, b) : Option (β × J × (V × D))) y s))) =
          fun _ => ENNReal.ofReal (Φ s) := funext fun y => by rw [upd_other hB]
      rw [e]; exact measurable_const

theorem lint_updL (h0 : ∀ j a d, 0 ≤ A.g j a d) (_hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (s : St ι J (V × D)) (B : β) (j : J) (a : V)
    {Φ : St ι J (V × D) → ℝ} (hΦ0 : ∀ s, 0 ≤ Φ s) (hm : ∀ dd, Measurable fun y => Φ (dd, y))
    (hi : ∀ d, Integrable (fun z => Φ (accU Y s j (a, d) z)) (γ ι)) :
    ∫⁻ o, ENNReal.ofReal (Φ (upd Y B (labm (some (B, j, a) : Move β J V) o.1) o.2 s))
        ∂(baseL A ρ Smax cap (some (B, j, a) : Move β J V)) =
      ENNReal.ofReal (A.EstepD ρ Smax cap Φ s j a) := by
  have hg0 : ∀ j b, 0 ≤ (A.lab ρ Smax cap).g j b := fun j b => sum_nonneg fun d _ => h0 j b.1 d
  have hg1 : ∀ j b, (A.lab ρ Smax cap).g j b ≤ 1 := fun j b => (hlt j b.1).le
  have hE0 : ∀ d, 0 ≤ Estep (A.lab ρ Smax cap) Φ s j (a, d) := fun d =>
    add_nonneg (mul_nonneg (hg0 j _) (integral_nonneg fun z => hΦ0 _))
      (mul_nonneg (sub_nonneg.2 (hg1 j _)) (hΦ0 _))
  rw [baseL_some, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  have e : ∀ d, ∫⁻ o, ENNReal.ofReal (Φ (upd Y B (labm (some (B, j, a) : Move β J V) o.1) o.2 s))
      ∂((baseR (A.lab ρ Smax cap) (some (B, j, (a, d)) : Move β J (V × D))).map
        (fun o => ((some d, o) : ObsL D ι))) =
      ENNReal.ofReal (Estep (A.lab ρ Smax cap) Φ s j (a, d)) := fun d => by
    refine (lintegral_map (measurable_updL s B _ hm)
      (by fun_prop : Measurable fun o : Obs ι => ((some d, o) : ObsL D ι))).trans ?_
    exact lint_upd hg0 hg1 s B j (a, d) hΦ0 hm (hi d)
  simp only [e]
  rw [ActsD.EstepD, ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (w_nonneg h0 j a d) (hE0 d)]
  refine sum_congr rfl fun d _ => ?_
  rw [ENNReal.ofReal_mul (w_nonneg h0 j a d)]

end Base

end Moulin.Proof.Outcomes.InterD
