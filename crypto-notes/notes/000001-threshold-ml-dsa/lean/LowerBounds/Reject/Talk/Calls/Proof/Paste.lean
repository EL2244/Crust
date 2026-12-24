import LowerBounds.Reject.Talk.Calls.Statement
import LowerBounds.Reject.Gauss.Proof.Local
/-! # Cut and paste for runs with calls -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- What the parties in `S` see of one entry. -/
def mask (S : Finset (Fin T)) (e : Option (Fin T) × Option Msg) : Option (Fin T) × Option Msg :=
  (e.1, if ∀ i ∈ e.1, i ∈ S then e.2 else none)

theorem see_cons (S : Finset (Fin T)) (e : Option (Fin T) × Option Msg) (l : Log T Msg) :
    see S (e :: l) = mask S e :: see S l := rfl

theorem mask_mask {S S' : Finset (Fin T)} (h : S ⊆ S') (e : Option (Fin T) × Option Msg) :
    mask S (mask S' e) = mask S e := by
  unfold mask
  by_cases h1 : ∀ i ∈ e.1, i ∈ S
  · simp only [if_pos h1, if_pos fun i hi => h (h1 i hi)]
  · simp only [if_neg h1]

theorem see_see {S S' : Finset (Fin T)} (h : S ⊆ S') (l : Log T Msg) : see S (see S' l) = see S l := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [see_cons, see_cons, see_cons, mask_mask h, ih]

theorem see_congr {S S' : Finset (Fin T)} (h : S ⊆ S') {l l' : Log T Msg} (e : see S' l = see S' l') :
    see S l = see S l' := by rw [← see_see h l, e, see_see h]

instance [Countable C] : Countable (Turn T C) :=
  Function.Surjective.countable (f := fun a : Fin T ⊕ C × Finset (Fin T) × Option (Fin T) =>
    match a with
    | .inl j => Turn.say j
    | .inr p => Turn.out p.1 p.2.1 p.2.2) fun
      | .say j => ⟨.inl j, rfl⟩
      | .out c S o => ⟨.inr (c, S, o), rfl⟩

namespace Calls
variable {P : Calls T R n J D Ω Msg C Γ}

theorem takes_see (S : Finset (Fin T)) {d : D} {l : Log T Msg} {c : C} {i : Fin T} :
    P.Takes d (see S l) c i ↔ P.Takes d l c i := by
  constructor
  · rintro ⟨l', A, o, h1, h2, h3⟩
    obtain ⟨l'', h4, rfl⟩ := List.suffix_map_iff.1 h1
    exact ⟨l'', A, o, h4, by rwa [← see_see (empty_subset S) l''], h3⟩
  · rintro ⟨l', A, o, h1, h2, h3⟩
    exact ⟨see S l', A, o, h1.map _, by rwa [see_see (empty_subset S)], h3⟩

/-- The entry that a turn adds to the log `l`. -/
def entry (P : Calls T R n J D Ω Msg C Γ) (d : D) (x : Fin T → Hold R n Ω) (γ : C → Γ) (l : Log T Msg) :
    Turn T C → Option (Fin T) × Option Msg
  | .say j => (none, some (P.send j d (see {j} l) (x j)))
  | .out c S o => (o, some (P.answer c S d (see S l) (S.restrict x) (γ c)))

/-- The run passes through the log. -/
def Reach (P : Calls T R n J D Ω Msg C Γ) (d : D) (x : Fin T → Hold R n Ω) (γ : C → Γ) : Log T Msg → Prop
  | [] => True
  | e :: l => Reach P d x γ l ∧ ∃ a, P.next d (see ∅ l) = some a ∧ P.entry d x γ l a = e

variable {d : D} {x : Fin T → Hold R n Ω} {γ : C → Γ}

theorem run_none {t : ℕ} (h : P.next d (see ∅ (P.run d x γ t)) = none) : P.run d x γ (t + 1) = P.run d x γ t := by
  rw [run, h]

theorem run_some {t : ℕ} {a : Turn T C} (h : P.next d (see ∅ (P.run d x γ t)) = some a) :
    P.run d x γ (t + 1) = P.entry d x γ (P.run d x γ t) a :: P.run d x γ t := by
  rw [run, h]; cases a <;> rfl

theorem reach_iff {l : Log T Msg} : (∃ t, P.run d x γ t = l) ↔ P.Reach d x γ l := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t with
    | zero => trivial
    | succ t ih =>
      cases h : P.next d (see ∅ (P.run d x γ t)) with
      | none => rwa [run_none h]
      | some a => rw [run_some h]; exact ⟨ih, a, h, rfl⟩
  · induction l with
    | nil => exact fun _ => ⟨0, rfl⟩
    | cons e l ih =>
      rintro ⟨h, a, ha, rfl⟩
      obtain ⟨t, rfl⟩ := ih h
      exact ⟨t + 1, run_some ha⟩

theorem run_stays {t : ℕ} (h : P.next d (see ∅ (P.run d x γ t)) = none) (s : ℕ) :
    P.run d x γ (t + s) = P.run d x γ t := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← add_assoc, run_none (by rwa [ih]), ih]

theorem Passes.unique {d : D} {x : Fin T → Hold R n Ω} {γ : C → Γ} {l l' : Log T Msg} {k k' : Fin J}
    (h : P.Passes d x γ l k) (h' : P.Passes d x γ l' k') : l = l' ∧ k = k' := by
  obtain ⟨⟨t, rfl⟩, h1, h2⟩ := h
  obtain ⟨⟨t', rfl⟩, h1', h2'⟩ := h'
  have e : P.run d x γ t = P.run d x γ t' := by rw [← run_stays h1 t', add_comm, run_stays h1' t]
  exact ⟨e, Option.some.inj (h2.symm.trans (e ▸ h2'))⟩

/-- The attempt passes with challenge `k`, and the parties in `S` see `v`. -/
def Shows (P : Calls T R n J D Ω Msg C Γ) (d : D) (S : Finset (Fin T)) (v : Log T Msg) (k : Fin J)
    (x : Fin T → Hold R n Ω) (γ : C → Γ) : Prop := ∃ l, P.Passes d x γ l k ∧ see S l = v

theorem measurableSet_entry (h : P.Ok) (l : Log T Msg) (a : Turn T C) (e : Option (Fin T) × Option Msg) :
    MeasurableSet {p : D × (Fin T → Hold R n Ω) × (C → Γ) | P.entry p.1 p.2.1 p.2.2 l a = e} := by
  obtain ⟨o, _ | m⟩ := e
  · cases a <;> simp [entry]
  cases a with
  | say j =>
    simp only [entry, Prod.mk.injEq, Option.some.injEq]
    refine MeasurableSet.inter (s₂ := {p : D × (Fin T → Hold R n Ω) × (C → Γ) | P.send j p.1 (see {j} l) (p.2.1 j) = m})
      (MeasurableSet.const _) ?_
    exact (show Measurable fun p : D × (Fin T → Hold R n Ω) × (C → Γ) => (p.1, p.2.1 j) by fun_prop) (h.2.2.2.2.1 j _ m)
  | out c S o' =>
    simp only [entry, Prod.mk.injEq, Option.some.injEq]
    refine MeasurableSet.inter (s₂ := {p : D × (Fin T → Hold R n Ω) × (C → Γ) |
      P.answer c S p.1 (see S l) (S.restrict p.2.1) (p.2.2 c) = m}) (MeasurableSet.const _) ?_
    exact (show Measurable fun p : D × (Fin T → Hold R n Ω) × (C → Γ) => (p.1, S.restrict p.2.1, p.2.2 c) from
      measurable_fst.prodMk (((Finset.measurable_restrict S).comp measurable_snd.fst).prodMk (by fun_prop)))
      (h.2.2.2.2.2 c S _ m)

theorem measurableSet_reach [Countable C] (h : P.Ok) (l : Log T Msg) :
    MeasurableSet {p : D × (Fin T → Hold R n Ω) × (C → Γ) | P.Reach p.1 p.2.1 p.2.2 l} := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons e l ih =>
    refine ih.inter (s₂ := {p | ∃ a, P.next p.1 (see ∅ l) = some a ∧ P.entry p.1 p.2.1 p.2.2 l a = e}) ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a => (measurable_fst (h.2.2.1 _ (some a))).inter (measurableSet_entry h l a e)

theorem measurableSet_shows [Countable Msg] [Countable C] (h : P.Ok) (S : Finset (Fin T)) (v : Log T Msg) (k : Fin J) :
    MeasurableSet {p : D × (Fin T → Hold R n Ω) × (C → Γ) | P.Shows p.1 S v k p.2.1 p.2.2} := by
  simp only [Shows, Passes, reach_iff]
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun l => MeasurableSet.inter ((measurableSet_reach h l).inter
    ((measurable_fst (h.2.2.1 _ none)).inter (measurable_fst (h.2.2.2.1 _ (some k))))) (MeasurableSet.const _)

theorem paste_reach {I : Finset (Fin T)} (hI : I.Nonempty) {own : C → Fin T} (ho : ∀ c, own c ∈ I)
    {xs : Fin T → Fin T → Hold R n Ω} {γs : Fin T → C → Γ} (hin : ∀ a ∈ I, x a = xs a a)
    (hout : ∀ a ∈ I, ∀ b ∉ I, xs a b = x b) (w : Log T Msg) (hown : ∀ c, ∀ i ∈ I, P.Takes d w c i → own c = i)
    (ls : Fin T → Log T Msg) (h : ∀ a ∈ I, P.Reach d (xs a) (γs a) (ls a) ∧ see Iᶜ (ls a) = w) :
    ∃ l, P.Reach d x (fun c => γs (own c) c) l ∧ ∀ a ∈ I, see (insert a Iᶜ) l = see (insert a Iᶜ) (ls a) := by
  induction w generalizing ls with
  | nil => exact ⟨[], trivial, fun a ha => by rw [List.map_eq_nil_iff.1 (h a ha).2]⟩
  | cons e w ih =>
    have hc : ∀ a ∈ I, ∃ e' l', ls a = e' :: l' := fun a ha => by
      cases h1 : ls a with
      | nil => have := (h a ha).2; rw [h1] at this; cases this
      | cons e' l' => exact ⟨e', l', rfl⟩
    choose! es ls' hls using hc
    have h' : ∀ a ∈ I, (P.Reach d (xs a) (γs a) (ls' a) ∧ see Iᶜ (ls' a) = w) ∧ mask Iᶜ (es a) = e ∧
        ∃ t, P.next d (see ∅ w) = some t ∧ P.entry d (xs a) (γs a) (ls' a) t = es a := fun a ha => by
      obtain ⟨h1, h2⟩ := h a ha
      rw [hls a ha] at h1 h2
      rw [see_cons] at h2
      obtain ⟨h3, t, h4, h5⟩ := h1
      obtain ⟨h6, h7⟩ := List.cons.inj h2
      exact ⟨⟨h3, h7⟩, h6, t, by rwa [← h7, see_see (empty_subset _)], h5⟩
    obtain ⟨l, hl, hs⟩ := ih (fun c i hi ⟨l', S, o, h1, h2⟩ => hown c i hi ⟨l', S, o, h1.trans (List.suffix_cons _ _), h2⟩)
      ls' fun a ha => (h' a ha).1
    obtain ⟨a₀, ha₀⟩ := hI
    obtain ⟨t, ht, -⟩ := (h' a₀ ha₀).2.2
    have he : ∀ a ∈ I, P.entry d (xs a) (γs a) (ls' a) t = es a := fun a ha => by
      obtain ⟨t', h1, h2⟩ := (h' a ha).2.2
      rwa [Option.some.inj (ht.symm.trans h1)]
    have hp : see ∅ l = see ∅ w := by
      rw [see_congr (empty_subset _) (hs a₀ ha₀), ← (h' a₀ ha₀).1.2, see_see (empty_subset _)]
    -- One member `a` of `I` has, with the parties outside `I`, all that this turn reads and the output it gives.
    have key : ∃ a ∈ I, P.entry d x (fun c => γs (own c) c) l t = es a ∧ ∀ b ∈ I, b ≠ a → e.1 ≠ some b := by
      have hx : ∀ a ∈ I, ∀ b ∈ insert a Iᶜ, x b = xs a b := fun a ha b hb => by
        rcases mem_insert.1 hb with rfl | hb
        · exact hin b ha
        · exact (hout a ha b (mem_compl.1 hb)).symm
      cases t with
      | say j =>
        obtain ⟨a, ha, hj⟩ : ∃ a ∈ I, j ∈ insert a Iᶜ := by
          by_cases hj : j ∈ I
          exacts [⟨j, hj, mem_insert_self _ _⟩, ⟨a₀, ha₀, mem_insert_of_mem (mem_compl.2 hj)⟩]
        refine ⟨a, ha, ?_, fun b _ _ => ?_⟩
        · rw [← he a ha, entry, entry, see_congr (singleton_subset_iff.2 hj) (hs a ha), hx a ha j hj]
        · rw [← (h' a ha).2.1, ← he a ha]; simp [mask, entry]
      | out c S o =>
        have tk : ∀ i ∈ I, i ∈ S ∨ o = some i → own c = i := fun i hi h1 =>
          hown c i hi ⟨w, S, o, List.suffix_cons _ _, ht, h1⟩
        have hS : S ⊆ insert (own c) Iᶜ := fun i hi => by
          by_cases h1 : i ∈ I
          exacts [mem_insert.2 (.inl (tk i h1 (.inl hi)).symm), mem_insert_of_mem (mem_compl.2 h1)]
        refine ⟨own c, ho c, ?_, fun b hb hne h1 => hne (tk b hb (.inr ?_)).symm⟩
        · rw [← he _ (ho c), entry, entry, see_congr hS (hs _ (ho c)),
            show S.restrict x = S.restrict (xs (own c)) from funext fun i => hx _ (ho c) i (hS i.2)]
        · rw [← (h' _ (ho c)).2.1, ← he _ (ho c)] at h1; exact h1
    obtain ⟨a, ha, h1, h2⟩ := key
    refine ⟨es a :: l, ⟨hl, t, by rwa [hp], h1⟩, fun b hb => ?_⟩
    rw [hls b hb, see_cons, see_cons, hs b hb]
    congr 1
    by_cases hab : b = a
    · rw [hab]
    have m : ∀ c ∈ I, mask (insert b Iᶜ) (es c) = e := fun c hc => by
      have h3 := (h' c hc).2.1
      have h4 : (es c).1 = e.1 := by rw [← h3]; rfl
      rw [← h3]; unfold mask
      congr 2
      refine propext (forall₂_congr fun i hi => ?_)
      have : i ≠ b := fun h5 => h2 b hb hab (by rw [← h4, ← h5]; exact hi)
      simp [this]
    rw [m a ha, m b hb]

/-- Take one run for each member of `I`, with the same holdings outside `I` and the same view `w` outside `I`. Let each
call belong to its one party in `I`. Then the mixture of the runs gives the view `w` too. -/
theorem paste {d : D} {I : Finset (Fin T)} (hI : I.Nonempty) {w : Log T Msg} {k : Fin J} {own : C → Fin T}
    (ho : ∀ c, own c ∈ I) (hown : ∀ c, ∀ i ∈ I, P.Takes d w c i → own c = i) {xs : Fin T → Fin T → Hold R n Ω}
    {γs : Fin T → C → Γ} {x : Fin T → Hold R n Ω} (hin : ∀ a ∈ I, x a = xs a a) (hout : ∀ a ∈ I, ∀ b ∉ I, xs a b = x b)
    (h : ∀ a ∈ I, P.Shows d Iᶜ w k (xs a) (γs a)) : P.Shows d Iᶜ w k x fun c => γs (own c) c := by
  choose! ls hls using h
  obtain ⟨l, hl, hs⟩ := paste_reach hI ho hin hout w hown ls fun a ha => ⟨reach_iff.1 (hls a ha).1.1, (hls a ha).2⟩
  obtain ⟨a, ha⟩ := hI
  have hp : see ∅ l = see ∅ (ls a) := see_congr (empty_subset _) (hs a ha)
  exact ⟨l, ⟨reach_iff.2 hl, hp ▸ (hls a ha).1.2.1, hp ▸ (hls a ha).1.2.2⟩,
    (see_congr (subset_insert _ _) (hs a ha)).trans (hls a ha).2⟩

end Calls
end LowerBounds.Reject.Talk
