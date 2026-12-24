import KeyMoves.Proof.Courses
import KeyMoves.Proof.KeyPlan

/-! # Courses of the real world: stops before a marked call, first times, and moves that keep the keys -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {t δ : Pos T → Val T} {α β : Type} {A : Environment T α} {xs ys : List (Act T)} {x : Act T}

theorem exists_cover_at (G : Tab T β) (f : β → Pos T) : ∃ I, Covers I G ∧ ∀ t b, tabVal t G = some b → f b ∈ I := by
  suffices ∃ J, Asks J G ∧ ∀ t b, tabVal t G = some b → f b ∈ J from this.imp fun _ h => ⟨h.1.covers, h.2⟩
  induction G with
  | ret a => exact ⟨{f a}, trivial, fun _ _ e => by cases e; simp⟩
  | draw p k ih => exact ⟨∅, trivial, nofun⟩
  | ask z k ih =>
    choose J hJ using ih
    have sub (v) : J v ⊆ insert z (univ.biUnion J) := (subset_biUnion_of_mem J (mem_univ v)).trans (subset_insert ..)
    exact ⟨insert z (univ.biUnion J), ⟨mem_insert_self .., fun v => (hJ v).1.mono (sub v)⟩, fun t b e => sub _ ((hJ _).2 t b e)⟩
theorem exists_first {X : Type} {Q : X → List X → Prop} {l : List X} (h : ∃ x u, x :: u <:+ l ∧ Q x u) :
    ∃ x u, x :: u <:+ l ∧ Q x u ∧ ∀ x' u', x' :: u' <:+ u → ¬ Q x' u' := by
  induction l with
  | nil => obtain ⟨_, _, h, -⟩ := h; simp at h
  | cons a l ih =>
    by_cases e : ∃ x u, x :: u <:+ l ∧ Q x u
    · obtain ⟨x, u, h, r⟩ := ih e; exact ⟨x, u, h.trans (List.suffix_cons ..), r⟩
    · obtain ⟨x, u, h, r⟩ := h
      rcases List.suffix_cons_iff.1 h with h' | h'
      · cases h'; exact ⟨_, _, h, r, fun x' u' s q => e ⟨x', u', s, q⟩⟩
      · exact (e ⟨x, u, h', r⟩).elim
theorem mem_states {s} : s ∈ states D C k t xs ↔ ∃ ys, ys <:+ xs ∧ s = after D C k t ys := by
  induction xs with
  | nil => simp [states, after]
  | cons x xs ih => simp only [states, List.mem_cons, ih, List.suffix_cons_iff, or_and_right, exists_or, exists_eq_left]
theorem states_within (h : ys <:+ xs) : states D C k t ys <:+ states D C k t xs := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact List.suffix_rfl
  | cons a l ih => exact ih.trans (List.suffix_cons _ _)
theorem after_began {P : State T → Prop} (h0 : ¬ P {}) (hP : P (after D C k t xs)) : ∃ x ys o, x :: ys <:+ xs ∧ ¬ P (after D C k t ys) ∧
    P (after D C k t (x :: ys)) ∧ val t (step D C k x (after D C k t ys)) = some (o, after D C k t (x :: ys)) := by
  induction xs with
  | nil => exact (h0 hP).elim
  | cons x xs ih =>
    by_cases e : P (after D C k t xs)
    · obtain ⟨y, ys, o, a, b⟩ := ih e; exact ⟨y, ys, o, a.trans (List.suffix_cons ..), b⟩
    · rcases e' : val t (step D C k x (after D C k t xs)) with _ | ⟨o, s⟩
      · simp [after, e', e] at hP
      · exact ⟨x, xs, o, List.suffix_rfl, e, hP, by simp [after, e']⟩
theorem mem_history {σ : Type} {h : Act T → σ → Tab T (Reply T × σ)} {s₀ y} : y ∈ history h s₀ t xs ↔ ∃ ys, y.1 :: ys <:+ xs ∧ y.2 = stateAfter h s₀ t ys := by
  induction xs with
  | nil => simp [history]
  | cons x xs ih =>
    simp only [history, List.mem_cons, ih, List.suffix_cons_iff, or_and_right, exists_or, List.cons.injEq, Prod.ext_iff]
    exact or_congr_left ⟨fun ⟨a, b⟩ => ⟨xs, ⟨a, rfl⟩, b⟩, fun ⟨_, ⟨a, b⟩, c⟩ => ⟨a, b ▸ c⟩⟩
theorem at_suffix (h : x :: ys <:+ xs) {st tr} (e : states D C k t xs = st :: tr) : ∃ pre, At D C k t st tr (after D C k t ys) pre x := by
  have suf := states_within (D := D) (C := C) (k := k) (t := t) h
  obtain ⟨pre, hp⟩ := states_head D C k t ys
  refine ⟨pre, e ▸ states_on D C k t xs, ?_, fun o s' hs => ?_⟩
  · rw [← e, ← hp]; exact (List.suffix_cons _ _).trans suf
  · rw [← e]; exact suf.subset (by simp [states, after, hs])

/-- The record of a course that stops before the act `x`. -/
def stopped (D : Design T) (C : Picks T) (t : Pos T → Val T) (x : Act T) (ys : List (Act T)) :=
  (some x, stateAfter (keyed (real D C)) ({}, 0) t ys, history (keyed (real D C)) ({}, 0) t ys)
/-- An event at one of the marked calls, read on the course up to this call. -/
theorem stop_rare {m : Act T → Bool} {q : ℕ} (hq : Law.Calls m A q) {I} {e : ℝ} {E} (h : ∀ n < q, eager I (course D C (upTo m A n)) E ≤ e) :
    eager I (course D C A) (fun b t => ∃ x ys, x :: ys <:+ b.2.2.map (·.1) ∧ m x = true ∧ E (stopped D C t x ys) t) ≤ q * e := by
  refine le_trans (eager_mono fun t b eb ⟨x, ys, ⟨later, s⟩, hx, w⟩ => ⟨b, eb, ?_⟩) (eager_exists q (fun n _ t => ∃ b', tabVal t (course D C (upTo m A n)) = some b' ∧ E b' t)
    fun n hn => (eager_mono fun t b _ w => w).trans (h n hn))
  obtain ⟨a, s₁, l⟩ := b
  have c := noting_calls hq eb
  have e₂ := (noting_state real_keyed_hosts eb).2
  rw [← s] at c e₂
  rw [e₂] at eb
  exact ⟨_, by simp [hx] at c; omega, _, upTo_val real_keyed_hosts eb hx, w⟩
/-- A move of the table and of the secrets that keeps the keys gives the same course. -/
theorem course_shift {σ : Shift T} (hσ : σ.key = 0) {b} (e : tabVal t (course D C A) = some b)
    (h : ∀ y ∈ b.2.2, ∀ tr pre, statesOf b = b.2.1.1 :: tr → At D C b.2.1.2 t b.2.1.1 tr y.2.1 pre y.1 → Compat D C σ b.2.1.2 t δ y.2.1 y.1) :
    ∃ b', tabVal (t + δ) (course D C A) = some b' ∧ b'.1 = b.1 ∧ b'.2.1 = (b.2.1.1.shift σ, b.2.1.2) ∧ statesOf b' = (statesOf b).map (·.shift σ) ∧
      ∀ y' ∈ b'.2.2, ∃ y ∈ b.2.2, y'.1 = y.1 ∧ y'.2.1 = y.2.1.shift σ := by
  obtain ⟨xs, a, a₁, a₂, a₃⟩ := course_val e
  obtain ⟨tr, htr⟩ := states_head D C (keysAfter D C t xs) t xs
  have same : keysAfter D C (t + δ) xs = keysAfter D C t xs := by rw [keysAfter_eq, keysAfter_eq]
  have key {zs} (hz : zs <:+ xs) := real_shift (σ := σ) (δ := δ) (k := keysAfter D C t xs) (t := t) (xs := zs) fun x ys hy => by
    have hy := hy.trans hz
    obtain ⟨pre, H⟩ := at_suffix hy htr
    have := h (x, stateAfter (keyed (real D C)) ({}, 0) t ys) (by rw [a]; exact mem_history.2 ⟨ys, hy, rfl⟩) tr pre
    simp only [a₁, a₂, a₃, (keyed_real t ((List.suffix_cons ..).trans hy)).1] at this
    exact this htr H
  simp only [hσ, add_zero] at key
  have st {zs} (hz : zs <:+ xs) : (stateAfter (keyed (real D C)) ({}, 0) (t + δ) zs).1 = (stateAfter (keyed (real D C)) ({}, 0) t zs).1.shift σ := by
    obtain ⟨u, hu⟩ := states_head D C (keysAfter D C t xs) t zs
    obtain ⟨v, hv⟩ := states_head D C (keysAfter D C t xs) (t + δ) zs
    have := (key hz).1
    rw [hu, hv] at this
    rw [(keyed_real _ hz).1, (keyed_real _ hz).1, same]; exact (List.cons.inj this).1
  rw [a] at e
  refine ⟨_, follow real_keyed_hosts real_keyed_hosts e ?_, rfl, Prod.ext ?_ (same.trans a₁.symm), ?_, fun y' hy' => ?_⟩
  · rw [(keyed_real _ List.suffix_rfl).2, (keyed_real _ List.suffix_rfl).2, same]; exact (key List.suffix_rfl).2
  · rw [a]; exact st List.suffix_rfl
  · rw [a₃, statesOf_history _ _ List.suffix_rfl, same]; exact (key List.suffix_rfl).1
  · obtain ⟨ys, u, v⟩ := mem_history.1 hy'
    exact ⟨(y'.1, stateAfter (keyed (real D C)) ({}, 0) t ys), by rw [a]; exact mem_history.2 ⟨ys, u, rfl⟩, rfl, by rw [v]; exact st ((List.suffix_cons ..).trans u)⟩

end KeyMoves
