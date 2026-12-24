import Refine.StatelessKeygen.Proof.Coord.Shape
import Refine.StatelessKeygen.Proof.Constants
/-! # Small changes of the coordinator, with what they leave alone -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP

theorem mem_set {α : Type} {P : α → Prop} {l : List α} {i : ℕ} {v : α} (h : ∀ x ∈ l, P x) (hv : P v) : ∀ x ∈ l.set i v, P x :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hv
theorem mem_get {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

/-- A loop over 0..n that appends to a new vector, in each turn, nothing or one value with the property P. -/
theorem keep_loop {T β : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) β)) (P : T → Prop)
    (fin : alloc.vec.Vec T → β) (n : Usize)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → o.val.length ≤ i.val →
      body (it, o) ⦃ r => r = cont (it', o) ∨ ∃ x o', P x ∧ o'.val = o.val ++ [x] ∧ r = cont (it', o') ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done (fin o) ⦄) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new T) ⦃ r => ∃ o, r = fin o ∧ o.val.length ≤ n.val ∧ ∀ x ∈ o.val, P x ⦄ := by
  refine index_loop body (fun k o => o.val.length ≤ k ∧ ∀ x ∈ o.val, P x) _ _ n _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' o hi e h1) ?_
    rintro r (rfl | ⟨x, o', px, eo, rfl⟩)
    · exact ⟨o, rfl, by omega, h2⟩
    · exact ⟨o', rfl, by simp [eo, h1], by simp only [eo, List.mem_append, List.mem_singleton]; rintro y (m | rfl); exacts [h2 y m, px]⟩
  · rintro it it' o e h
    exact spec_mono (hd it it' o e) fun r er => ⟨_, er, o, rfl, h⟩

@[step] theorem name_spec (c : Coordinator) (j : Usize) (hj : j.val < 4) : Coordinator.name c j ⦃ c' =>
    c' = { c with named := c'.named, moved := c'.moved } ∧ c'.named.val = c.named.val.set j.val true ⦄ := by
  unfold Coordinator.name
  by_cases h : c.moved <;> simp only [h, if_true, if_false, Bool.false_eq_true, bind_tc_ok] <;> step*

@[step] theorem reach_spec (c : Coordinator) (j : Usize) (level : U8) (hj : j.val < 4) : Coordinator.reach c j level ⦃ c' =>
    c' = { c with level := c'.level, best := c'.best, moved := c'.moved } ⦄ := by
  unfold Coordinator.reach
  step*

@[step] theorem cap_levels_spec (c : Coordinator) (level : U8) : Coordinator.cap_levels c level ⦃ c' =>
    c' = { c with level := c'.level, best := c'.best } ⦄ := by
  unfold Coordinator.cap_levels Coordinator.cap_levels_loop
  refine index_loop _ (fun _ x => x = { c with level := x.level, best := x.best }) _ _ _ c (by simp [parties]) rfl ?_ ?_
  · intro i it it' x hi e h
    rw [parties] at hi
    simp only [Coordinator.cap_levels_loop.body, e, bind_tc_ok]
    step*
  · intro it it' x e h
    simp only [Coordinator.cap_levels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem keep_refusal_spec (c : Coordinator) (j : Usize) (e : Abort) (h : c.refusals.val.length ≤ 256) :
    Coordinator.keep_refusal c j e ⦃ c' => c' = { c with refusals := c'.refusals } ∧ c'.refusals.val.length ≤ 256 ⦄ := by
  have big := usize_big
  have r : REFUSALS.val = 256 := by unfold REFUSALS; rfl
  unfold Coordinator.keep_refusal
  have : (if c.refusals.len ≥ REFUSALS then do
        let i1 ← REFUSALS / 2#usize
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Usize × Abort)) c.refusals { start := i1 }
        alloc.slice.Slice.to_vec (BuiltinClone (Usize × Abort)) s
      else ok c.refusals) ⦃ v => v.val.length < 256 ⦄ := by
    split
    · step as ⟨i, hi⟩
      step as ⟨s, hs, hl⟩
      step as ⟨v, hv⟩
      · exact fun _ _ => rfl
      have : v.val.length = s.val.length := by rw [hv]; rfl
      scalar_tac
    · simp only [spec_ok]; scalar_tac
  step with this as ⟨v, hv⟩
  step as ⟨v1, h1⟩
  simp [h1]; omega

@[step] theorem note_signers_spec (c : Coordinator) (s) : lists.Coordinator.note_signers c s ⦃ c' =>
    c' = { c with chosen := { c.chosen with holders := c'.chosen.holders } } ⦄ := by
  unfold lists.Coordinator.note_signers lists.Coordinator.note_signers_loop
  refine index_loop _ (fun _ x => x = { c with chosen := { c.chosen with holders := x.chosen.holders } }) _ _ _ c
    (by simp [parties]) rfl ?_ ?_
  · intro i it it' x hi e h
    rw [parties] at hi
    simp only [lists.Coordinator.note_signers_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true, bind_tc_ok] <;> step*
  · intro it it' x e h
    simp only [lists.Coordinator.note_signers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem note_holders_spec (c : Coordinator) (j : Usize) (s) (hj : j.val < 4) : lists.Coordinator.note_holders c j s ⦃ c' =>
    c' = { c with chosen := { c.chosen with holders := c'.chosen.holders } } ⦄ := by
  unfold lists.Coordinator.note_holders
  step*

@[step] theorem handed_spec (c : Coordinator) (j : Usize) (hj : j.val < 4) : lists.Coordinator.handed c j ⦃ c' =>
    c' = { c with
      moved := c'.moved, dealt := { c.dealt with fresh := c'.dealt.fresh, unseen := c'.dealt.unseen },
      chosen := { c.chosen with holders := c'.chosen.holders, missing := c'.chosen.missing },
      circuit := { c.circuit with check := { c.circuit.check with again := c'.circuit.check.again } } } ⦄ := by
  unfold lists.Coordinator.handed
  step as ⟨x1, b1, h1, h1'⟩
  step as ⟨x2, b2, h2, h2'⟩
  step as ⟨o, ho⟩
  by_cases hb : o.isNone = true <;> simp only [hb, if_true, if_false, Bool.false_eq_true, bind_tc_ok, bind_assoc_eq] <;> step*

/-- The key tags kept, at most n, each with its sizes. -/
def GivenUpTo (n : ℕ) (c : Coordinator) : Prop := c.ending.given.val.length ≤ n ∧ ∀ g ∈ c.ending.given.val, (toGiven g).Fits
@[step] theorem keep_given_spec {n : ℕ} (c : Coordinator) (g) (h : GivenUpTo n c) (hn : n < 2 ^ 32 - 1) (hg : (toGiven g).Fits) :
    ending.Coordinator.keep_given c g ⦃ c' =>
      c' = { c with ending := { c.ending with given := c'.ending.given } } ∧ GivenUpTo (n + 1) c' ⦄ := by
  have big := usize_big
  unfold ending.Coordinator.keep_given ending.Coordinator.keep_given_loop
  obtain ⟨h1, h2⟩ := h
  refine spec_bind (keep_loop _ (fun x => (toGiven x).Fits) (fun o => (g, o)) c.ending.given.len ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [ending.Coordinator.keep_given_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have px : (toGiven x).Fits := h2 x (hx ▸ List.getElem_mem _)
    simp only [given_copy, bind_tc_ok]
    step* <;> first | exact .inl rfl | exact .inr ⟨x, _, px, by assumption, rfl⟩
  · intro it it' o e
    simp [ending.Coordinator.keep_given_loop.body, e]
  · rintro _ ⟨o, rfl, ho, po⟩
    dsimp only
    step as ⟨v, hv⟩
    refine ⟨by simp [hv]; scalar_tac, ?_⟩
    simp only [hv, List.mem_append, List.mem_singleton]
    rintro y (m | rfl); exacts [po y m, hg]
@[step] theorem drop_given_spec {n : ℕ} (c : Coordinator) (j : Usize) (h : GivenUpTo n c) :
    ending.Coordinator.drop_given c j ⦃ c' =>
      c' = { c with ending := { c.ending with given := c'.ending.given } } ∧ GivenUpTo n c' ⦄ := by
  have big := usize_big
  unfold ending.Coordinator.drop_given ending.Coordinator.drop_given_loop
  obtain ⟨h1, h2⟩ := h
  refine spec_bind (keep_loop _ (fun x => (toGiven x).Fits) id c.ending.given.len ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [ending.Coordinator.drop_given_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have px : (toGiven x).Fits := h2 x (hx ▸ List.getElem_mem _)
    simp only [given_copy, bind_tc_ok]
    step* <;> first | exact .inl rfl | exact .inr ⟨x, _, px, by assumption, rfl⟩
  · intro it it' o e
    simp [ending.Coordinator.drop_given_loop.body, e]
  · rintro _ ⟨o, rfl, ho, po⟩
    exact (spec_ok _).2 ⟨rfl, by dsimp only [id]; scalar_tac, po⟩
theorem drop_given_by_spec {n : ℕ} (c : Coordinator) (j : Usize) (h : GivenUpTo n c) :
    ending.Coordinator.drop_given_by c j ⦃ c' =>
      c' = { c with ending := { c.ending with given := c'.ending.given } } ∧ GivenUpTo n c' ⦄ := by
  have big := usize_big
  unfold ending.Coordinator.drop_given_by ending.Coordinator.drop_given_by_loop
  obtain ⟨h1, h2⟩ := h
  refine spec_bind (keep_loop _ (fun x => (toGiven x).Fits) id c.ending.given.len ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [ending.Coordinator.drop_given_by_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have px : (toGiven x).Fits := h2 x (hx ▸ List.getElem_mem _)
    simp only [given_copy, bind_tc_ok]
    step* <;> first | exact .inl rfl | exact .inr ⟨x, _, px, by assumption, rfl⟩
  · intro it it' o e
    simp [ending.Coordinator.drop_given_by_loop.body, e]
  · rintro _ ⟨o, rfl, ho, po⟩
    exact (spec_ok _).2 ⟨rfl, by dsimp only [id]; scalar_tac, po⟩
/-- A change of the key tags alone keeps the shape. -/
theorem Shape.given {B B' : ℕ} {c c' : Coordinator} (h : Shape B c) (hB : B ≤ B')
    (e : c' = { c with ending := { c.ending with given := c'.ending.given } }) (g : GivenUpTo B' c') : Shape B' c' := by
  have h' := h.mono hB
  rw [e]
  exact { h' with ending := { h'.ending with given := g } }

end Refine.StatelessKeygen.Coord
