import Consensus.Bounds.Statement
/-! # Runs: what a set of parties does depends on its states and on the messages at hand alone -/
noncomputable section
namespace Consensus.Bounds
open Classical Finset

variable {P : Type} {C : Code P}

@[simp] theorem after_nil (w : World C) : w.after [] = w := rfl
@[simp] theorem after_cons (w : World C) (e : Event C) (es : List (Event C)) :
    w.after (e :: es) = (w.next e).after es := rfl
theorem after_append (w : World C) (a b : List (Event C)) : w.after (a ++ b) = (w.after a).after b := by
  simp [World.after]
theorem runs_append (w : World C) (a b : List (Event C)) : w.Runs (a ++ b) ↔ w.Runs a ∧ (w.after a).Runs b := by
  induction a generalizing w with
  | nil => simp [World.Runs]
  | cons e a ih => simp [World.Runs, ih, and_assoc]

theorem state_next_ne (w : World C) (e : Event C) {p : P} (h : p ≠ e.party) : (w.next e).state p = w.state p := by
  cases e <;> simp_all [World.next, World.move, Event.party]
theorem state_after (w : World C) (es : List (Event C)) {p : P} (h : ∀ e ∈ es, p ≠ e.party) :
    (w.after es).state p = w.state p := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    rw [after_cons, ih _ fun e' he => h e' (by simp [he]), state_next_ne _ _ (h e (by simp))]
theorem sent_next (w : World C) (e : Event C) : w.sent ⊆ (w.next e).sent := by
  cases e <;> simp [World.next, World.move]
theorem sent_after (w : World C) (es : List (Event C)) : w.sent ⊆ (w.after es).sent := by
  induction es generalizing w with
  | nil => exact subset_rfl
  | cons e es ih => exact (sent_next w e).trans (ih _)
theorem copies_move (w : World C) (q p : P) (r) : w.copies p ⊆ (w.move q r).copies p := by
  by_cases h : p = q
  · subst h
    intro s hs
    exact .inr (by simpa [World.move] using hs)
  · simp [World.copies, World.move, h]
theorem copies_next (w : World C) (e : Event C) {p : P} (h : e ≠ .erase p) : w.copies p ⊆ (w.next e).copies p := by
  cases e with
  | erase q =>
    have : p ≠ q := fun hp => h (hp ▸ rfl)
    simp [World.copies, World.next, this]
  | _ => exact copies_move _ _ _ _
theorem copies_after (w : World C) (es : List (Event C)) {p : P} (h : .erase p ∉ es) :
    w.copies p ⊆ (w.after es).copies p := by
  induction es generalizing w with
  | nil => exact subset_rfl
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at h
    exact (copies_next w e (Ne.symm h.1)).trans (ih _ h.2)

/-- The parties of A have equal states in both worlds, and the second holds all messages of the first. -/
def Covers (A : Finset P) (w w' : World C) : Prop := (∀ p ∈ A, w.state p = w'.state p) ∧ w.sent ⊆ w'.sent

theorem covers_move {A : Finset P} {w w' : World C} (h : Covers A w w') (p : P) (r) :
    Covers A (w.move p r) (w'.move p r) := by
  refine ⟨fun q hq => ?_, Set.union_subset_union_left _ h.2⟩
  by_cases e : q = p <;> simp [World.move, e, h.1 q hq]

/-- **Locality.** A run of A from the first world is a run from the second, with the same effect on A. -/
theorem covers_plain {A : Finset P} {es : List (Event C)} : ∀ {w w' : World C}, Covers A w w' → PlainOn A es →
    w.Runs es → w'.Runs es ∧ Covers A (w.after es) (w'.after es) := by
  induction es with
  | nil => intro w w' h _ _; exact ⟨trivial, h⟩
  | cons e es ih =>
    intro w w' h hp hr
    obtain ⟨h1, h2⟩ := hp e (by simp)
    have rest : PlainOn A es := fun e' he => hp e' (by simp [he])
    cases e with
    | input p i =>
      have : Covers A (w.next (.input p i)) (w'.next (.input p i)) := by
        simp only [World.next, ← h.1 p h2]; exact covers_move h _ _
      exact ⟨⟨trivial, (ih this rest hr.2).1⟩, (ih this rest hr.2).2⟩
    | deliver q p m =>
      have : Covers A (w.next (.deliver q p m)) (w'.next (.deliver q p m)) := by
        simp only [World.next, ← h.1 p h2]; exact covers_move h _ _
      exact ⟨⟨h.2 hr.1, (ih this rest hr.2).1⟩, (ih this rest hr.2).2⟩
    | _ => exact h1.elim

theorem sent_plain {w w' : World C} {e : Event C} (hp : e.Plain) (hs : w'.state e.party = w.state e.party) :
    (w'.next e).sent ⊆ w'.sent ∪ (w.next e).sent := by
  cases e with
  | input p i =>
    simp only [Event.party] at hs
    simp only [World.next, World.move, hs]
    exact Set.union_subset_union_right _ Set.subset_union_right
  | deliver q p m =>
    simp only [Event.party] at hs
    simp only [World.next, World.move, hs]
    exact Set.union_subset_union_right _ Set.subset_union_right
  | _ => exact hp.elim

/-- A run of A from the second world sends nothing beyond what it sends from the first. -/
theorem covers_only {A : Finset P} {es : List (Event C)} : ∀ {w w' : World C}, Covers A w w' → PlainOn A es →
    w.Runs es → (w'.after es).sent ⊆ w'.sent ∪ (w.after es).sent := by
  induction es with
  | nil => intro w w' _ _ _; exact Set.subset_union_left
  | cons e es ih =>
    intro w w' h hp hr
    obtain ⟨h1, h2⟩ := hp e (by simp)
    have one := (covers_plain (es := [e]) h (by simpa [PlainOn] using ⟨h1, h2⟩) ⟨hr.1, trivial⟩).2
    refine (ih one (fun e' he => hp e' (by simp [he])) hr.2).trans (Set.union_subset ?_ Set.subset_union_right)
    exact (sent_plain h1 (h.1 _ h2).symm).trans (Set.union_subset_union_right _ (sent_after _ es))

/-- A list of events that set the state of each listed party to a value fixed ahead. -/
theorem set_all (ev : P → Event C) (val : P → C.Memory × C.Disk) (ok : World C → P → Prop)
    (hparty : ∀ p, (ev p).party = p)
    (hnext : ∀ w p, ok w p → w.Enabled (ev p) ∧ w.next (ev p) = w.move p (val p, []))
    (hkeep : ∀ w p q, p ≠ q → ok w p → ok (w.move q (val q, [])) p) :
    ∀ (l : List P) (w : World C), l.Nodup → (∀ p ∈ l, ok w p) →
      w.Runs (l.map ev) ∧ (∀ p ∈ l, (w.after (l.map ev)).state p = val p) ∧ (w.after (l.map ev)).sent = w.sent := by
  intro l
  induction l with
  | nil => intro w _ _; simp [World.Runs]
  | cons q l ih =>
    intro w hn hok
    obtain ⟨hq, hl⟩ := List.nodup_cons.1 hn
    obtain ⟨he, hx⟩ := hnext w q (hok q (by simp))
    have := ih (w.move q (val q, [])) hl fun p hp =>
      hkeep w p q (fun e => hq (e ▸ hp)) (hok p (by simp [hp]))
    simp only [List.map_cons, World.Runs, after_cons, hx]
    refine ⟨⟨he, this.1⟩, fun p hp => ?_, by rw [this.2.2]; simp [World.move]⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [state_after]
      · simp [World.move]
      · intro e he'
        obtain ⟨x, hx', rfl⟩ := List.mem_map.1 he'
        rw [hparty]; exact fun e => hq (e ▸ hx')
    · exact this.2.1 p hp

theorem rewind_all (A : Finset P) (val : P → C.Memory × C.Disk) (w : World C) (h : ∀ p ∈ A, val p ∈ w.copies p) :
    let es := A.toList.map fun p => Event.rewind p (val p)
    w.Runs es ∧ (∀ p ∈ A, (w.after es).state p = val p) ∧ (w.after es).sent = w.sent := by
  simpa using set_all (fun p => Event.rewind p (val p)) val (fun w p => val p ∈ w.copies p) (fun _ => rfl)
    (fun _ _ h => ⟨h, rfl⟩) (fun w p q _ h => copies_move w q p _ h) A.toList w A.nodup_toList (by simpa using h)

theorem restore_all (A : Finset P) (val : P → C.Memory × C.Disk) (w : World C) (h : ∀ p ∈ A, val p ∈ w.copies p) :
    let es := A.toList.map fun p => Event.restore p (val p).2
    w.Runs es ∧ (∀ p ∈ A, (w.after es).state p = (C.boot p (val p).2, (val p).2)) ∧ (w.after es).sent = w.sent := by
  simpa using set_all (fun p => Event.restore p (val p).2) (fun p => (C.boot p (val p).2, (val p).2))
    (fun w p => val p ∈ w.copies p) (fun _ => rfl)
    (fun _ p h => ⟨⟨val p, h, rfl⟩, rfl⟩) (fun w p q _ h => copies_move w q p _ h) A.toList w A.nodup_toList
    (by simpa using h)

theorem restart_all (A : Finset P) (w : World C) :
    let es := A.toList.map (Event.restart (C := C))
    (∀ p ∈ A, (w.after es).state p = (C.boot p (w.state p).2, (w.state p).2)) ∧ (w.after es).sent = w.sent := by
  simpa using (set_all Event.restart (fun p => (C.boot p (w.state p).2, (w.state p).2))
    (fun w' p => w'.state p = w.state p) (fun _ => rfl)
    (fun w' p h => ⟨trivial, by simp [World.next, h]⟩) (fun w' p q hne h => by simp [World.move, hne, h])
    A.toList w A.nodup_toList (by simp)).2

theorem longRange_holds : LongRange := by
  intro P C w A fork history hp hr _ he
  obtain ⟨r1, r2, r3⟩ := rewind_all A w.state (w.after history) fun p hA =>
    copies_after w history (he p hA) (Set.mem_insert _ _)
  have cov : Covers A w ((w.after history).after (A.toList.map fun p => Event.rewind p (w.state p))) :=
    ⟨fun p hA => (r2 p hA).symm, r3 ▸ sent_after w history⟩
  obtain ⟨s1, s2⟩ := covers_plain cov hp hr
  exact ⟨(runs_append _ _ _).2 ⟨r1, s1⟩, by rw [after_append]; exact s2.2⟩

theorem longRangeForges_holds : LongRangeForges := by
  intro P C O L w A A' fork h b hown hp hf hr ⟨m, hm, hs⟩
  have cov : Covers (A ∪ A') w (stolen O w A) := by
    refine ⟨fun p hA => ?_, subset_rfl⟩
    by_cases h : p ∈ A
    · simp [stolen, h]
    · simpa [stolen, h] using hown p ((mem_union.1 hA).resolve_left h)
  obtain ⟨s1, s2⟩ := covers_plain cov hp hr
  exact ⟨fun e he => (hp e he).1, hf, s1, m, s2.2 hm, hs⟩

end Consensus.Bounds
