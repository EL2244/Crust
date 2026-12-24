import Adaptive.Records.Proof.Base
/-! # The relation between the table of the game on records and the simulator's state -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Net
open scoped ENNReal
variable {G I α S T : Type} {RG : G → Type} {N : Net G RG I α}

/-- Message i fits the slot and has the body b. -/
def At (σ : N.St) (k : N.Slot S) (i : ℕ) (b : N.Body k.hd) : Prop := (N.out σ)[i]? = some (k.src, k.dst, ⟨k.hd, b⟩)
theorem At.unique {σ : N.St} {k : N.Slot S} {i b b'} (h : At σ k i b) (h' : At σ k i b') : b' = b := by
  have := h'.symm.trans h
  simpa using this
theorem At.later {σ σ' : N.St} {k : N.Slot S} {i b} (l : N.Later σ σ') (h : At σ k i b) : At σ' k i b := by
  obtain ⟨t, e⟩ := l.1
  unfold At at *
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem at_iff_head {σ : N.St} {k : N.Slot S} {i} : (N.shown σ).heads[i]? = some (k.src, k.dst, k.hd) ↔ ∃ b, At σ k i b := by
  simp only [Net.shown, At, List.getElem?_map]
  rcases (N.out σ)[i]? with _ | ⟨a, b, h, x⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨x, rfl, rfl, rfl⟩
    · rintro ⟨y, rfl, rfl, e⟩; cases e; exact ⟨rfl, rfl, rfl⟩

structure Rel (σ : N.St) (s : N.Sim S T) (A U : Tab (Cell.Val (N := N) (S := S) (T := T))) : Prop where
  seen : s.seen = N.shown σ
  made : ∀ k, ∀ w ∈ s.wires k, ∃ b, At σ k w.1 b ∧ A (.tag k b) = some w.2.1 ∧ A (.pad k w.2.1) = some (w.2.2 - b)
  tags : ∀ k b, (∀ w ∈ s.wires k, ¬ At σ k w.1 b) → A (.tag k b) = U (.tag k b)
  pads : ∀ k t, (∀ w ∈ s.wires k, w.2.1 ≠ t) → A (.pad k t) = U (.pad k t)
  hid : ∀ z : N.Cell S T, ¬ z.slot.Bare (N.fell σ) → U z = none
variable {σ σ' : N.St} {s : N.Sim S T} {A U : Tab (Cell.Val (N := N) (S := S) (T := T))}
theorem Rel.later (h : Rel σ s A U) (l : N.Later σ σ') : Rel σ' { s with seen := N.shown σ' } A U where
  seen := rfl
  made k w m := let ⟨b, a, x⟩ := h.made k w m; ⟨b, a.later l, x⟩
  tags k b n := h.tags k b fun w m a => n w m (a.later l)
  pads := h.pads
  hid z n := h.hid z fun b => n (b.imp (l.2 _) (l.2 _))
theorem Rel.plain (h : Rel σ s A U) {k : N.Slot S} (bare : k.Bare (N.fell σ)) {i b} (a : At σ k i b) : s.plain k i = some b := by
  have e : s.seen.body i = some ⟨k.hd, b⟩ := by
    rw [h.seen]; unfold At at a; simp only [Net.shown, a, Option.bind_some]; exact if_pos bare
  exact pick_eq e fun b' e' => by simpa using e'.symm.trans e
theorem Rel.both (h : Rel σ s A U) {z : N.Cell S T} (bare : z.slot.Bare (N.fell σ)) (n : A z = none) (v : z.Val) :
    Rel σ s (update A z (some v)) (update U z (some v)) where
  seen := h.seen
  made k w m := by
    obtain ⟨b, a, x, y⟩ := h.made k w m
    refine ⟨b, a, ?_, ?_⟩
    · rw [update_of_ne (by rintro rfl; rw [n] at x; cases x), x]
    · rw [update_of_ne (by rintro rfl; rw [n] at y; cases y), y]
  tags k b x := by
    by_cases e : .tag k b = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, h.tags k b x]
  pads k t x := by
    by_cases e : .pad k t = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, h.pads k t x]
  hid y x := by rw [update_of_ne (by rintro rfl; exact x bare), h.hid y x]
/-- The tally that the simulator's state gives. -/
def tally (s : N.Sim S T) : N.Tally S := (fun k => (s.wires k).map Prod.fst, s.count)
theorem book_new {k : N.Slot S} {i} (n : ∀ w ∈ s.wires k, w.1 ≠ i) (w) :
    book (tally s) k i = tally ⟨s.seen, update s.wires k ((i, w) :: s.wires k), s.count + (s.wires k).length⟩ := by
  rw [book, if_neg (by simpa [tally] using fun a b m => n _ m rfl)]
  refine Prod.ext (funext fun k' => ?_) (by simp [tally])
  by_cases e : k' = k
  · subst e; simp [tally]
  · simp [tally, e]
/-- A second number for a record that is there. -/
theorem Rel.again (h : Rel σ s A U) {k : N.Slot S} {i b w} (a : At σ k i b) (m : w ∈ s.wires k) (a' : At σ k w.1 b) (c) :
    Rel σ ⟨s.seen, update s.wires k ((i, w.2) :: s.wires k), c⟩ A U where
  seen := h.seen
  made k' w' m' := by
    by_cases e : k' = k
    · subst e
      simp only [update_self, List.mem_cons] at m'
      rcases m' with rfl | m'
      · obtain ⟨b', x, y⟩ := h.made k' w m
        exact ⟨b', (a'.unique x).symm ▸ a, y⟩
      · exact h.made k' w' m'
    · exact h.made k' w' (by simpa only [update_of_ne e] using m')
  tags k' b' x := h.tags k' b' fun w' m' => x w' (by
    by_cases e : k' = k
    · subst e; simp [m']
    · simpa only [update_of_ne e] using m')
  pads k' t x := h.pads k' t fun w' m' => x w' (by
    by_cases e : k' = k
    · subst e; simp [m']
    · simpa only [update_of_ne e] using m')
  hid := h.hid
/-- A new record on a slot whose ends have not fallen. -/
theorem Rel.fresh (h : Rel σ s A U) {k : N.Slot S} {i b} (a : At σ k i b)
    (n : ∀ w ∈ s.wires k, ¬ At σ k w.1 b) {t : T} (nt : ∀ w ∈ s.wires k, w.2.1 ≠ t) (p : N.Body k.hd) (c) :
    Rel σ ⟨s.seen, update s.wires k ((i, t, b + p) :: s.wires k), c⟩
      (update (update A (.tag k b) (some t)) (.pad k t) (some p)) U where
  seen := h.seen
  made k' w m := by
    by_cases e : k' = k
    · subst e
      simp only [update_self, List.mem_cons] at m
      rcases m with rfl | m
      · exact ⟨b, a, by rw [update_of_ne (by simp), update_self], by rw [update_self]; simp⟩
      · obtain ⟨b', a', x, y⟩ := h.made k' w m
        refine ⟨b', a', ?_, ?_⟩
        · rw [update_of_ne (by simp), update_of_ne (by simpa using fun e : b' = b => n w m (e ▸ a')), x]
        · rw [update_of_ne (by simpa using nt w m), update_of_ne (by simp), y]
    · simp only [update_of_ne e] at m
      obtain ⟨b', a', x, y⟩ := h.made k' w m
      exact ⟨b', a', by rw [update_of_ne (by simp), update_of_ne (by simp [e]), x],
        by rw [update_of_ne (by simp [e]), update_of_ne (by simp), y]⟩
  tags k' b' x := by
    by_cases e : k' = k
    · subst e
      simp only [update_self, List.mem_cons, forall_eq_or_imp] at x
      rw [update_of_ne (by simp), update_of_ne (by simpa using fun e : b' = b => x.1 (e ▸ a)), h.tags _ _ x.2]
    · simp only [update_of_ne e] at x
      rw [update_of_ne (by simp), update_of_ne (by simp [e]), h.tags _ _ x]
  pads k' t' x := by
    by_cases e : k' = k
    · subst e
      simp only [update_self, List.mem_cons, forall_eq_or_imp] at x
      rw [update_of_ne (by simpa using x.1.symm), update_of_ne (by simp), h.pads _ _ x.2]
    · simp only [update_of_ne e] at x
      rw [update_of_ne (by simp [e]), update_of_ne (by simp), h.pads _ _ x]
  hid := h.hid
end Adaptive.Records
