import Refine.Stateless.Proof.RelayBase
/-! # The order of the listed attempts and nonces -/
noncomputable section
namespace Refine.Stateless.Code
open Common _root_.Stateless _root_.Stateless.Sessions Classical

/-- The list items lays out the attempts of the session S in order. -/
structure Lays (S : Session) (items : List Item) : Prop where
  sorted : items.Pairwise fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2
  lists : ∀ i, S.Lists i ↔ i ∈ items
  nonces : ∀ ν, (S.items ν).isSome ↔ ν ∈ items.map (·.1)
  last : ∀ ν, ∀ r ∈ S.items ν, 1024 ≤ r.2 ↔ (ν, 1023) ∈ items
theorem lays_of_valid {s : Listing} (h : s.Valid) : Lays s.model s.listed :=
  ⟨listed_sorted h, fun _ => lists_iff h, items_isSome h, items_last h⟩

section Order
variable {S : Session} {items : List Item} (Y : Lays S items) {O F : Item → Prop}
theorem upTo_unique {ν : Index} {a a' : Index} (h : UpTo S O (ν, a)) (ho : O (ν, a)) (h' : UpTo S O (ν, a'))
    (ho' : O (ν, a')) : a = a' := by
  rcases lt_trichotomy a a' with hl | hl | hl
  · exact absurd ho (h'.2 a hl h.1)
  · exact hl
  · exact absurd ho' (h.2 a' hl h'.1)
theorem exists_upTo {ν a : Index} (h : S.Lists (ν, a)) (ho : O (ν, a)) : ∃ a', UpTo S O (ν, a') ∧ O (ν, a') := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases hu : UpTo S O (ν, a)
    · exact ⟨a, hu, ho⟩
    · simp only [UpTo, h, true_and, not_forall, not_not] at hu
      obtain ⟨a', hl, h', ho'⟩ := hu
      exact ih a' hl h' ho'
include Y
theorem Lays.nodup : items.Nodup := Y.sorted.imp fun h e => by subst e; simp at h
/-- An attempt comes up to the first with O if no earlier one in the list on its nonce has O. -/
theorem Lays.upTo {pre l : List Item} {i : Item} (e : pre ++ i :: l = items) :
    UpTo S O i ↔ ∀ j ∈ pre, j.1 = i.1 → ¬ O j := by
  have hs := Y.sorted
  rw [← e, List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨-, ⟨hi, -⟩, hp⟩ := hs
  constructor
  · rintro ⟨-, h⟩ ⟨ν, a⟩ hj rfl
    have := hp _ hj i (List.mem_cons_self ..)
    exact h a (by simpa using this) ((Y.lists _).mpr (e ▸ List.mem_append_left _ hj))
  · refine fun h => ⟨(Y.lists _).mpr (e ▸ by simp), fun a ha hl => ?_⟩
    have hm := (Y.lists _).mp hl
    rw [← e, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm
    · exact h _ hm rfl
    · rw [← hm] at ha; exact absurd ha (lt_irrefl _)
    · have := hi _ hm; simp only [lt_self_iff_false, true_and, false_or] at this; exact absurd ha (not_lt.mpr this.le)
theorem Lays.noncesSorted : ((items.map (·.1)).dedup).Pairwise (· < ·) := by
  have h : (items.map (·.1)).Pairwise (· ≤ ·) := List.pairwise_map.mpr (Y.sorted.imp fun h => by
    rcases h with h | h
    · exact h.le
    · exact h.1.le)
  exact ((h.sublist (List.dedup_sublist _)).and (List.nodup_dedup _)).imp fun h => lt_of_le_of_ne h.1 h.2
omit Y in
/-- The listed nonce ν failed in this session. -/
def Failed (S : Session) (items : List Item) (O F : Item → Prop) (ν : Index) : Prop :=
  (∃ a, UpTo S O (ν, a) ∧ O (ν, a) ∧ F (ν, a)) ∨ ((∀ a, S.Lists (ν, a) → ¬ O (ν, a)) ∧ (ν, 1023) ∈ items)
theorem Lays.lower' {ν : Index} :
    LowerFailed S O F ν ↔ ∀ ν' ∈ (items.map (·.1)).dedup, ν' < ν → Failed S items O F ν' := by
  constructor
  · intro h ν' hm hl
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((Y.nonces ν').mpr (List.mem_dedup.mp hm))
    exact (h ν' hl r hr).imp id fun x => ⟨x.1, (Y.last ν' r hr).mp x.2⟩
  · intro h ν' hl r hr
    exact (h ν' (List.mem_dedup.mpr ((Y.nonces ν').mp (Option.isSome_iff_exists.mpr ⟨r, hr⟩))) hl).imp id
      fun x => ⟨x.1, (Y.last ν' r hr).mpr x.2⟩
theorem Lays.lower {pre l : List Index} {ν : Index} (e : pre ++ ν :: l = (items.map (·.1)).dedup) :
    LowerFailed S O F ν ↔ ∀ ν' ∈ pre, Failed S items O F ν' := by
  have hs := Y.noncesSorted
  rw [Y.lower', ← e]
  rw [← e, List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨-, ⟨hi, -⟩, hp⟩ := hs
  constructor
  · exact fun h ν' hm => h ν' (List.mem_append_left _ hm) (hp _ hm _ (List.mem_cons_self ..))
  · intro h ν' hm hl
    rw [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact h _ hm
    · exact absurd hl (lt_irrefl _)
    · exact absurd hl (not_lt.mpr (hi _ hm).le)
/-- On one nonce, a function that is none off one listed attempt gives its value there. -/
theorem Lays.findSome {β : Type} {ν a : Index} (h : (ν, a) ∈ items) (f : Item → Option β)
    (hf : ∀ a', a' ≠ a → f (ν, a') = none) : (items.filter (·.1 = ν)).findSome? f = f (ν, a) := by
  cases hv : f (ν, a) with
  | none =>
    refine List.findSome?_eq_none_iff.mpr fun x hx => ?_
    obtain ⟨ν', a'⟩ := x
    have : ν' = ν := by simpa using (List.mem_filter.mp hx).2
    subst this
    by_cases ha : a' = a
    · rw [ha, hv]
    · exact hf a' ha
  | some y =>
    cases hs : (items.filter (·.1 = ν)).findSome? f with
    | none => exact absurd (List.findSome?_eq_none_iff.mp hs (ν, a) (List.mem_filter.mpr ⟨h, by simp⟩)) (by simp [hv])
    | some z =>
      obtain ⟨⟨ν', a'⟩, hx, hz⟩ := List.exists_of_findSome?_eq_some hs
      have : ν' = ν := by simpa using (List.mem_filter.mp hx).2
      subst this
      by_cases ha : a' = a
      · rw [ha, hv] at hz; exact hz.symm
      · rw [hf a' ha] at hz; cases hz
end Order

/-- The values of a run and one session that passed. -/
structure Ctx where
  (a : Rho × Mat) (s : Pair) (J : Party) (n : Named) (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey)
  (p : Passed)
namespace Ctx
variable (C : Ctx)
abbrev t : Vec 6 Fq := image C.a.2 C.s
abbrev pk : PK := .of C.a (image C.a.2 C.s)
abbrev mu : Bytes := muAt C.a (image C.a.2 C.s) C.p.s
abbrev V : Values := truthAt C.a C.s C.key C.F C.κ (muAt C.a (image C.a.2 C.s) C.p.s)
abbrev S : Session := C.p.s.model
abbrev items : List Item := C.p.s.listed
abbrev L (W : Party) : Setting := settingAt C.a C.s C.J C.key C.F C.κ C.p W
abbrev L₁ : Setting := settingAt C.a C.s C.J C.key C.F C.κ C.p C.p.s.model.E₁
abbrev L₂ : Setting := settingAt C.a C.s C.J C.key C.F C.κ C.p C.p.s.model.E₂
abbrev Named : Prop := Truth C.s C.J C.n C.key C.F C.κ
abbrev Good (N : Notes) (b : Book) : Prop := Code.Good C.a C.s C.key C.F C.κ C.p N b
abbrev host := bookHost C.a C.s C.J C.key C.F C.κ
end Ctx

end Refine.Stateless.Code
