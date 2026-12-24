import LowerBounds.Reject.AnyLaw.Statement
/-! # Transcripts are rectangles

Each message restricts only its sender, so the tuples that give a transcript form a product of sets, one for each party. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Plain
open MeasureTheory Function

variable {T : ℕ} {D U G Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [MeasurableSpace Ω]
  {P : Plain T D U G Ω Msg}

/-- Each message of the list is the one that its speaker sends after the earlier ones. -/
def Said (P : Plain T D U G Ω Msg) (d : D) (x : Fin T → (U × G) × Ω) : List Msg → Prop
  | [] => True
  | m :: tr => Said P d x tr ∧ ∃ j, P.next d tr = some j ∧ P.send j d tr (x j) = m

/-- Each message of the list has a speaker. -/
def Spoken (P : Plain T D U G Ω Msg) (d : D) : List Msg → Prop
  | [] => True
  | _ :: tr => Spoken P d tr ∧ P.next d tr ≠ none

/-- Party `j`, holding `s`, sends each of its messages in the list. -/
def Own (P : Plain T D U G Ω Msg) (j : Fin T) (d : D) (s : (U × G) × Ω) : List Msg → Prop
  | [] => True
  | m :: tr => Own P j d s tr ∧ (P.next d tr = some j → P.send j d tr s = m)

theorem run_none {d : D} {x : Fin T → (U × G) × Ω} {t : ℕ} (h : P.next d (P.run d x t) = none) :
    P.run d x (t + 1) = P.run d x t := by
  rw [run, h]

theorem run_some {d : D} {x : Fin T → (U × G) × Ω} {t : ℕ} {j : Fin T} (h : P.next d (P.run d x t) = some j) :
    P.run d x (t + 1) = P.send j d (P.run d x t) (x j) :: P.run d x t := by
  rw [run, h]

theorem said_run (d : D) (x : Fin T → (U × G) × Ω) (t : ℕ) : P.Said d x (P.run d x t) := by
  induction t with
  | zero => trivial
  | succ t ih =>
    rcases h : P.next d (P.run d x t) with _ | j
    · rwa [run_none h]
    · rw [run_some h]; exact ⟨ih, j, h, rfl⟩

theorem reach_iff {d : D} {x : Fin T → (U × G) × Ω} {tr : List Msg} : (∃ t, P.run d x t = tr) ↔ P.Said d x tr := by
  refine ⟨fun ⟨t, ht⟩ => ht ▸ said_run d x t, fun h => ?_⟩
  induction tr with
  | nil => exact ⟨0, rfl⟩
  | cons m tr ih =>
    obtain ⟨h1, j, h2, h3⟩ := h
    obtain ⟨t, rfl⟩ := ih h1
    exact ⟨t + 1, by rw [run_some h2, h3]⟩

theorem said_iff {d : D} {x : Fin T → (U × G) × Ω} {tr : List Msg} :
    P.Said d x tr ↔ P.Spoken d tr ∧ ∀ i, P.Own i d (x i) tr := by
  induction tr with
  | nil => exact ⟨fun _ => ⟨trivial, fun _ => trivial⟩, fun _ => trivial⟩
  | cons m tr ih =>
    constructor
    · rintro ⟨h1, j, h2, h3⟩
      refine ⟨⟨(ih.1 h1).1, by simp [h2]⟩, fun i => ⟨(ih.1 h1).2 i, fun hi => ?_⟩⟩
      obtain rfl : j = i := Option.some.inj (h2.symm.trans hi)
      exact h3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h2
      exact ⟨ih.2 ⟨h1, fun i => (h3 i).1⟩, j, hj, (h3 j).2 hj⟩

theorem run_add {d : D} {x : Fin T → (U × G) × Ω} {t : ℕ} (h : P.next d (P.run d x t) = none) (s : ℕ) :
    P.run d x (t + s) = P.run d x t := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← add_assoc, run_none (by rwa [ih]), ih]

theorem Passes.unique {d : D} {x : Fin T → (U × G) × Ω} {tr tr' : List Msg} (h : P.Passes d x tr)
    (h' : P.Passes d x tr') : tr = tr' := by
  obtain ⟨⟨t, rfl⟩, h1, -⟩ := h
  obtain ⟨⟨t', rfl⟩, h1', -⟩ := h'
  rw [← run_add h1 t', add_comm, run_add h1' t]

variable [AddCommGroup G]

theorem measurableSet_said (h : P.Ok) (tr : List Msg) :
    MeasurableSet {p : D × (Fin T → (U × G) × Ω) | P.Said p.1 p.2 tr} := by
  induction tr with
  | nil => exact MeasurableSet.univ
  | cons m tr ih =>
    have e : {p : D × (Fin T → (U × G) × Ω) | P.Said p.1 p.2 (m :: tr)} = {p | P.Said p.1 p.2 tr} ∩
        ⋃ j, Prod.fst ⁻¹' {d | P.next d tr = some j} ∩
          (fun p => (p.1, p.2 j)) ⁻¹' {p : D × (U × G) × Ω | P.send j p.1 tr p.2 = m} := by
      ext p; simp [Said]
    rw [e]
    exact ih.inter (MeasurableSet.iUnion fun j => (measurable_fst (h.2.2.1 tr _)).inter
      ((measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (h.2.2.2.2 j tr m)))

theorem measurableSet_passes (h : P.Ok) (tr : List Msg) :
    MeasurableSet {p : D × (Fin T → (U × G) × Ω) | P.Passes p.1 p.2 tr} := by
  simp only [Passes, reach_iff]
  exact (measurableSet_said h tr).inter ((measurable_fst (h.2.2.1 tr none)).inter (measurable_fst (h.2.2.2.1 tr)))

theorem measurableSet_own (h : P.Ok) (j : Fin T) (d : D) (tr : List Msg) : MeasurableSet {s | P.Own j d s tr} := by
  induction tr with
  | nil => exact MeasurableSet.univ
  | cons m tr ih =>
    refine ih.inter (?_ : MeasurableSet {s | P.next d tr = some j → P.send j d tr s = m})
    by_cases hj : P.next d tr = some j
    · simp only [hj, true_imp_iff]
      exact measurable_prodMk_left (h.2.2.2.2 j tr m)
    · simp [hj]

/-- At fixed data the tuples that give a transcript form a product of measurable sets, or no tuple gives it. -/
theorem exists_sides (h : P.Ok) (d : D) (tr : List Msg) :
    ∃ (a : Prop) (A : Fin T → Set ((U × G) × Ω)), (∀ i, MeasurableSet (A i)) ∧
      ∀ x, P.Passes d x tr ↔ a ∧ ∀ i, x i ∈ A i := by
  refine ⟨P.Spoken d tr ∧ P.next d tr = none ∧ P.verdict d tr, fun i => {s | P.Own i d s tr},
    fun i => measurableSet_own h i d tr, fun x => ?_⟩
  simp only [Passes, reach_iff, said_iff, Set.mem_ofPred_eq]
  tauto

end LowerBounds.Reject.AnyLaw.Plain
