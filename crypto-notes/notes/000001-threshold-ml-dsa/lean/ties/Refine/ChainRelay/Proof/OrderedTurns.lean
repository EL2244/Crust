import Refine.ChainRelay.Proof.OrderedRolls
/-! The turns of one tick: whom next picks, and what an answer does to the cycles. -/
namespace Refine.ChainRelay.Spec.Order
open Tally
variable {C : Conf} {s t : State} {now i q : ℕ}

/-- The running cycle of the kind of q. -/
def running (C : Conf) (s : State) (q : ℕ) : ℕ := if q < C.n then s.cycle else s.outer
/-- No peer is more than one cycle ahead of its kind. -/
def Near (C : Conf) (s : State) : Prop := ∀ q, (s.peer q).cycle ≤ plus (running C s q) 1
/-- An ask of q is due. -/
def Due (s : State) (now q : ℕ) : Prop := ∃ x ∈ s.waiting, x.peer = q ∧ x.ready ≤ now

theorem cycleOf_eq (q : ℕ) : cycleOf C s q = max (s.peer q).cycle (running C s q) := rfl
theorem Near.of (h : Near C s) (a : Stays s t) (b : Rolls s t) : Near C t := fun q => by
  have := h q
  have := b.1
  unfold running at *
  rw [a q, b.2]; split <;> simp_all only [if_true, if_false] <;> omega

theorem least_le {α β : Type} [LinearOrder β] (g : α → β) (r : α → α → Bool) (hr : ∀ a b, r a b ↔ g a < g b)
    (l : List α) {x : α} (h : least r l = some x) : ∀ y ∈ l, g x ≤ g y := by
  have : ∀ (l : List α) (b : Option α), l.foldl (fun best x => match best with
      | some y => if r x y then some x else some y
      | none => some x) b = some x → (∀ y ∈ l, g x ≤ g y) ∧ ∀ y ∈ b, g x ≤ g y := by
    intro l; induction l with
    | nil => exact fun b h => ⟨by simp, fun y hy => by cases h; cases hy; exact le_rfl⟩
    | cons z l ih =>
      intro b h
      obtain ⟨h1, h2⟩ := ih _ h
      cases b with
      | none => exact ⟨List.forall_mem_cons.2 ⟨h2 z rfl, h1⟩, by simp⟩
      | some y =>
        dsimp only at h2
        by_cases c : r z y
        · have e := h2 z (by simp [c])
          exact ⟨List.forall_mem_cons.2 ⟨e, h1⟩, fun w hw => by cases hw; exact e.trans ((hr _ _).1 c).le⟩
        · have e := h2 y (by simp [c])
          exact ⟨List.forall_mem_cons.2 ⟨e.trans (not_lt.1 fun d => c ((hr _ _).2 d)), h1⟩,
            fun w hw => by cases hw; exact e⟩
  exact (this l none h).1

theorem Due.oldest (h : Due s now q) : ∃ j < s.waiting.length, oldest s now j ∧ (s.ask j).peer = q := by
  have : ∃ j, j < s.waiting.length ∧ (s.ask j).ready ≤ now ∧ (s.ask j).peer = q := by
    obtain ⟨x, hx, a, b⟩ := h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, hj, ask_mem s hj ▸ b, ask_mem s hj ▸ a⟩
  classical
  obtain ⟨a, b, c⟩ := Nat.find_spec this
  refine ⟨_, a, decide_eq_true ⟨b, fun k hk d => ?_⟩, c⟩
  exact Nat.find_min this hk ⟨hk.trans a, d.1, d.2.trans c⟩

/-- The ask that is picked is of a validator if q is one, and of no later cycle if the two are of one kind. -/
theorem next_first (h : next C s now = some i) (d : Due s now q) : (q < C.n → (s.ask i).peer < C.n) ∧
    ((q < C.n ↔ (s.ask i).peer < C.n) → cycleOf C s (s.ask i).peer ≤ cycleOf C s q) := by
  obtain ⟨j, hj, old, rfl⟩ := d.oldest
  unfold next at h; split at h
  · cases h
  have := least_le (fun i => turn C s (s.ask i)) _ (fun _ _ => decide_eq_true_iff) _ h j
    (List.mem_filter.2 ⟨List.mem_range.2 hj, old⟩)
  have := not_lt.2 this
  simp only [turn, List.cons_lt_cons_iff] at this
  by_cases a : (s.ask j).peer < C.n <;> by_cases b : (s.ask i).peer < C.n <;> simp [a, b] at this ⊢ <;> omega
theorem next_oldest (h : next C s now = some i) : oldest s now i := by
  unfold next at h; split at h
  · cases h
  · exact (List.mem_filter.1 (least_mem _ _ h)).2

/-- The running cycles after an answer are those that drained leaves. -/
theorem answer_running (s : State) (i : ℕ) : ∃ u, u.waiting = s.waiting.eraseIdx i ∧
    (∀ q, running C u q = if (q < C.n ↔ (s.ask i).peer < C.n) then cycleOf C s (s.ask i).peer else running C s q) ∧
    (answer C s now i).cycle = (drained C u now).cycle ∧ (answer C s now i).outer = u.outer := by
  unfold answer
  extract_lets x c s₁ s₂
  refine ⟨if x.peer < C.n then { s₁ with cycle := c } else { s₁ with outer := c }, by split <;> rfl, fun q => ?_, ?_⟩
  · unfold running
    by_cases a : q < C.n <;> by_cases b : x.peer < C.n <;> simp [a, b, s₁, x, c]
  · have : s₂.outer = (if x.peer < C.n then { s₁ with cycle := c } else { s₁ with outer := c }).outer :=
      (Rolls.refl _).drained.2
    rw [← this]
    show _ = s₂.cycle ∧ _
    clear_value s₂
    cases keptFor s x with
    | none => exact ⟨rfl, rfl⟩
    | some k => dsimp only; split <;> exact ⟨rfl, rfl⟩
theorem answer_cycle (hp : (s.ask i).peer < s.peers.length) (q : ℕ) : ((answer C s now i).peer q).cycle =
    if q = (s.ask i).peer ∧ (bill C s now i).isSome then plus (cycleOf C s q) 1 else (s.peer q).cycle := by
  have := congrArg (·.2.2) ((answer_fields (C := C) (now := now) s i hp).2.2.2.2.2 q)
  refine Eq.trans this ?_
  by_cases c : q = (s.ask i).peer
  · subst c
    cases e : keptFor s (s.ask i) with
    | none => simp [purseAfter, bill, purse, e]
    | some k =>
      by_cases d : sends C s k (s.ask i).peer ((s.ask i).missing.count true) (s.ask i).toss <;>
        simp [purseAfter, bill, e, Option.filter, d]
  · simp [c, purse]

theorem running_le (s : State) (i q : ℕ) : plus (running C s q) 1 ≤ plus (running C (answer C s now i) q) 1 ∧
    (q = (s.ask i).peer → plus (cycleOf C s q) 1 ≤ plus (running C (answer C s now i) q) 1) := by
  obtain ⟨u, -, h, a, b⟩ := answer_running (C := C) (now := now) s i
  have up : plus (running C u q) 1 ≤ plus (running C (answer C s now i) q) 1 := by
    have := ((Rolls.refl u).drained (C := C) (now := now)).1
    unfold running; rw [a, b]; split; exacts [this, le_rfl]
  rw [h q] at up
  refine ⟨le_trans ?_ up, fun e => by simpa [e] using up⟩
  split
  · rename_i c
    have : running C s q = running C s (s.ask i).peer := by simp only [running, c]
    simp only [plus, cycleOf_eq, this]; omega
  · exact le_rfl
theorem Near.answer (h : Near C s) (hp : (s.ask i).peer < s.peers.length) : Near C (answer C s now i) := fun q => by
  obtain ⟨a, b⟩ := running_le (C := C) (now := now) s i q
  rw [answer_cycle hp]; split
  · rename_i c; exact b c.1
  · exact (h q).trans a
theorem Near.cycle_le (h : Near C s) (hp : (s.ask i).peer < s.peers.length) (q : ℕ) :
    (s.peer q).cycle ≤ ((Spec.answer C s now i).peer q).cycle := by
  have := h q
  rw [answer_cycle hp]; split
  · simp only [plus, cycleOf_eq] at *; omega
  · exact le_rfl

/-- A peer that waits through the turn of another keeps its due ask, and its cycle does not move on. -/
theorem waits (h : next C s now = some i) (hp : (s.ask i).peer < s.peers.length) (d : Due s now q)
    (ne : (s.ask i).peer ≠ q) : Due (answer C s now i) now q ∧ cycleOf C (answer C s now i) q ≤ cycleOf C s q := by
  obtain ⟨u, w, e, a, b⟩ := answer_running (C := C) (now := now) s i
  obtain ⟨f1, f2⟩ := next_first h d
  have left : ∃ x ∈ s.waiting.eraseIdx i, x.peer = q ∧ x.ready ≤ now := by
    obtain ⟨x, hx, c1, c2⟩ := d
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    refine ⟨_, List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, fun c => ne ?_, rfl⟩, c1, c2⟩
    rw [← c, ask_mem s hj, c1]
  refine ⟨by rw [Due, (answer_fields (C := C) (now := now) s i hp).2.1]; exact left, ?_⟩
  have same : running C (answer C s now i) q = running C u q := by
    unfold running; rw [a, b]; split
    · rename_i c
      obtain ⟨x, hx, c1, c2⟩ := left
      rw [drained, if_pos (List.any_eq_true.2 ⟨x, w ▸ hx, decide_eq_true ⟨c2, c1 ▸ c⟩⟩)]
    · rfl
  rw [cycleOf_eq, answer_cycle hp, if_neg fun c => ne c.1.symm, same, e q]
  split
  · rename_i c; exact max_le (le_max_left ..) (f2 c)
  · exact le_rfl

end Refine.ChainRelay.Spec.Order
