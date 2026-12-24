import AllLive.Proof.Box.Moves
/-! # What holds in every state of the staged games -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
variable {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party)

theorem sum_set {α : Type} (f : α → ℕ) {l : List α} {m : ℕ} {c : α} (h : l[m]? = some c) (c' : α) :
    ((l.set m c').map f).sum + f c = (l.map f).sum + f c' := by
  induction l generalizing m with
  | nil => cases h
  | cons a l ih =>
    cases m with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ m => have := ih (m := m) h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega
/-- The sessions that party `i` has bound. -/
def binds (l : List (Content r)) (i : r.Party) : ℕ := (l.map fun c => if (c.w i).isSome then 1 else 0).sum
theorem binds_eq (l : List (Content r)) (i : r.Party) : binds l i = l.countP fun c => (c.w i).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [binds, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢; omega
theorem binds_start (l : List (Content r)) (mu : Dig) (i : r.Party) : binds (l ++ [fresh mu]) i = binds l i := by simp [binds, fresh]
theorem binds_keep {l : List (Content r)} {m : ℕ} {c c' : Content r} (h : l[m]? = some c) (hw : c'.w = c.w) (j : r.Party) :
    binds (l.set m c') j = binds l j := by
  have := sum_set (fun c : Content r => if (c.w j).isSome then 1 else 0) h c'
  simp only [hw] at this; unfold binds; omega
theorem binds_bind {l : List (Content r)} {m : ℕ} {c c' : Content r} {i : r.Party} {w : Images r} (h : l[m]? = some c)
    (hw : c.w i = none) (hw' : c'.w = update c.w i (some w)) (j : r.Party) :
    binds (l.set m c') j = binds l j + if j = i then 1 else 0 := by
  have := sum_set (fun c : Content r => if (c.w j).isSome then 1 else 0) h c'
  unfold binds
  by_cases e : j = i
  · subst e; simp only [hw, hw', update_self, Option.isSome_none, Option.isSome_some, if_true, Bool.false_eq_true, if_false] at this ⊢; omega
  · simp only [hw', update_of_ne e, e, if_false] at this ⊢; omega

structure Fine (lost : Bool) (c : Content r) : Prop where
  w : ∀ j, (c.w j).isSome → j ∉ C ∧ lost = false
  flags : ∀ j, (c.flags j).isSome → (c.w j).isSome
  asked : ∀ j, ∀ want ∈ c.asked j, ∃ f ∈ c.flags j, Wanted f want
  plan : ∀ p ∈ c.plan, lost = false ∧ (∀ j ∉ C, (c.w j).isSome) ∧ AllPicked p ∧ ∀ j, ∀ f ∈ c.flags j, ∀ k, f k → (p k).bits j
  clean : c.plan = none → c.spoilt = false → ∀ j, c.flags j = none
structure Inv (d : Data r) (s : Inner.State r) : Prop where
  good : s.lost = false → Good s.A ∧ ∀ j, r.Passes (d.2 j)
  star : s.star = image s.A (∑ i ∈ S, d.2 i)
  rest : s.rest = ∑ i ∈ Cᶜ \ S, d.2 i
  fine : ∀ c ∈ s.contents, Fine C s.lost c
  few : ∀ j, binds s.contents j ≤ qs
variable {C qs S} {d : Data r} {s s' : Inner.State r} {c c' : Content r}
theorem Fine.no_plan {lost} (h : Fine C lost c) {i} (hi : i ∉ C) (hw : c.w i = none) : c.plan = none := by
  cases e : c.plan with
  | none => rfl
  | some p => have := (h.plan p e).2.1 i hi; rw [hw] at this; cases this
theorem Fine.change (h : Fine C s.lost c) (x : Change C qs s c c') : Fine C s.lost c' := by
  have bind (i w) (m : May C qs s c i) : (∀ j, (update c.w i (some w) j).isSome → j ∉ C ∧ s.lost = false) ∧
      ∀ j, (c.flags j).isSome → (update c.w i (some w) j).isSome := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> by_cases e : j = i
    · subst e; exact ⟨m.2.1, by simpa using m.1⟩
    · rw [update_of_ne e] at hj; exact h.w j hj
    · subst e; simp
    · rw [update_of_ne e]; exact h.flags j hj
  cases x with
  | bind i w m =>
    have n := h.no_plan m.2.1 m.2.2.1
    exact ⟨(bind i w m).1, (bind i w m).2, h.asked, fun p hp => by simp [joined, n] at hp, h.clean⟩
  | complete i w p m f a =>
    have n := h.clean (h.no_plan m.2.1 m.2.2.1) (by simpa [joined] using f.1)
    refine ⟨(bind i w m).1, (bind i w m).2, h.asked, fun p' hp => ?_, fun e => by cases e⟩
    cases hp
    exact ⟨by simpa using m.1, f.2, a, fun j f hf => by simp [joined, n] at hf⟩
  | flag i f hw hf hb =>
    refine ⟨h.w, fun j hj => ?_, fun j want hj => ?_, fun p hp => ?_, fun e e' => ?_⟩
    · by_cases e : j = i
      · exact e ▸ hw
      · simp only [flagged, update_of_ne e] at hj; exact h.flags j hj
    · obtain ⟨f', hf', w⟩ := h.asked j want hj
      have e : j ≠ i := fun e => by subst e; rw [hf] at hf'; cases hf'
      exact ⟨f', by simpa only [flagged, update_of_ne e] using hf', w⟩
    · obtain ⟨a, b, e, g⟩ := h.plan p hp
      refine ⟨a, b, e, fun j f' hf' => ?_⟩
      by_cases e : j = i
      · subst e; simp only [flagged, update_self] at hf'; cases hf'; exact hb p hp
      · simp only [flagged, update_of_ne e] at hf'; exact g j f' hf'
    · simp only [flagged] at e e'; simp [e] at e'
  | respond i want a =>
    refine ⟨h.w, h.flags, fun j want' hj => ?_, h.plan, h.clean⟩
    by_cases e : j = i
    · subst e; simp only [wanted, update_self] at hj; cases hj; exact a.2
    · simp only [wanted, update_of_ne e] at hj; exact h.asked j want' hj
theorem Change.binds {m} (hc : s.contents[m]? = some c) (x : Change C qs s c c') :
    (∀ j, binds (s.contents.set m c') j = binds s.contents j) ∨
    ∃ i, May C qs s c i ∧ ∀ j, binds (s.contents.set m c') j = binds s.contents j + if j = i then 1 else 0 := by
  cases x with
  | bind i w h => exact .inr ⟨i, h, binds_bind hc h.2.2.1 rfl⟩
  | complete i w p h => exact .inr ⟨i, h, binds_bind hc h.2.2.1 rfl⟩
  | flag => exact .inl (binds_keep hc rfl)
  | respond => exact .inl (binds_keep hc rfl)
theorem May.room {i} (h : May C qs s c i) : binds s.contents i < qs := by rw [binds_eq]; exact h.2.2.2
theorem Inv.move (h : Inv C qs S d s) (x : Move C qs s s') : Inv C qs S d s' := by
  cases x with
  | same => exact h
  | start mu =>
    refine ⟨h.good, h.star, h.rest, fun c hc => ?_, fun j => (binds_start _ mu j).trans_le (h.few j)⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h.fine c hc
    · rw [List.mem_singleton.1 hc]
      exact ⟨by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh], by simp [fresh]⟩
  | put m c c' set hc x =>
    refine ⟨h.good, h.star, h.rest, fun e he => ?_, fun j => ?_⟩
    · rcases List.mem_or_eq_of_mem_set he with he | rfl
      · exact h.fine e he
      · exact (h.fine c (List.mem_of_getElem? hc)).change x
    · rcases x.binds hc with e | ⟨i, m, e⟩
      · exact (e j).trans_le (h.few j)
      · refine (e j).trans_le ?_
        split_ifs with q
        · subst q; exact m.room
        · exact h.few j
theorem Move.binds_le (x : Move C qs s s') (j) : binds s.contents j ≤ binds s'.contents j := by
  cases x with
  | same => exact le_rfl
  | start mu => exact (binds_start _ mu j).ge
  | put m c c' set hc x => rcases x.binds hc with e | ⟨i, -, e⟩ <;> exact (e j).ge.trans' (by omega)
theorem inv_start {σ : PMF (Start r)} (h : Sound σ) {k} (hk : k ∈ σ.support) (g : Table) : Inv C qs S (g, k.x) (k.inner C S) :=
  ⟨fun e => h k hk (by simpa [Start.inner] using e), rfl, rfl, fun c hc => by simp [Start.inner] at hc, fun _ => Nat.zero_le _⟩
theorem staging_inv {l} (h : Inv C qs S d s) (x : Call r) :
    Paths (fun y => Inv C qs S y.2.1 y.2.2 ∧ y.2.1 = d ∧ Move C qs s y.2.2) (staging C qs l x (d, s)) := by
  have := (staging_moves (C := C) (qs := qs) (l := l) (d := d) (s := s) x).bind (f := pure)
    (P' := fun y => Inv C qs S y.2.1 y.2.2 ∧ y.2.1 = d ∧ Move C qs s y.2.2) fun y hy => ⟨hy.1 ▸ h.move hy.2, hy⟩
  rwa [bind_pure] at this
end AllLive.Proof.Steps
