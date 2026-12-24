import Refine.ChainRelay.Proof.QueueLine
/-! What holds of the cycles and of the queue while one ask waits. -/
namespace Refine.ChainRelay.Spec.Order
open Tally
variable {C : Conf} {s t : State} {now e i r : ℕ} {x : Waiting} {done : List Turn}

/-- The ask x waits in s after the turns done, which began when the cycle of its kind stood at r. -/
structure Track (C : Conf) (x : Waiting) (r : ℕ) (done : List Turn) (s : State) : Prop where
  ahead : ∃ l₁ l₂, s.waiting = l₁ ++ l₂ ∧ x ∉ l₂ ∧
    l₁.countP (·.peer = x.peer) + done.countP (·.ask.peer = x.peer) ≤ C.waiting
  inside : x.peer < C.n → ∀ v ∈ done, v.ask.peer < C.n
  mine : cycleOf C s x.peer ≤ r + 1 + fills C done x.peer
  runs : plus r 1 ≤ plus (running C s x.peer) 1
  others : ∀ p, p ≠ x.peer → (p < C.n ↔ x.peer < C.n) →
    fills C done p = 0 ∨ min (r + fills C done p) top ≤ (s.peer p).cycle
def Waits (C : Conf) (x : Waiting) (r : ℕ) (done : List Turn) (s : State) : Prop := x ∈ s.waiting → Track C x r done s

theorem Track.start (near : Near C s) (h : s.waiting.countP (·.peer = x.peer) ≤ C.waiting) :
    Track C x (running C s x.peer) [] s := by
  refine ⟨⟨s.waiting, [], by simp, by simp, by simpa using h⟩, by simp, ?_, le_rfl, fun _ _ _ => .inl rfl⟩
  have := near x.peer
  simp only [cycleOf_eq, plus] at *; omega

theorem ahead_sub {l l₁ l₂ z : List Waiting} (h : l.Sublist (l₁ ++ l₂ ++ z)) (a : x ∉ l₂) (b : x ∉ z) :
    ∃ m₁ m₂, l = m₁ ++ m₂ ∧ x ∉ m₂ ∧ m₁.countP (·.peer = x.peer) ≤ l₁.countP (·.peer = x.peer) := by
  rw [List.append_assoc] at h
  obtain ⟨m₁, m₂, e, c, d⟩ := List.sublist_append_iff.1 h
  exact ⟨m₁, m₂, e, fun g => (List.mem_append.1 (d.subset g)).elim a b, c.countP_le⟩

/-- A step that answers nothing, adds no copy of x and leaves the cycle of its kind. -/
theorem Waits.move (h : Waits C x r done s) {z : List Waiting} (sub : t.waiting.Sublist (s.waiting ++ z)) (hz : x ∉ z)
    (stays : Stays s t) (same : x ∈ t.waiting → running C t x.peer = running C s x.peer) : Waits C x r done t := by
  intro hx
  obtain ⟨⟨l₁, l₂, e, a, b⟩, c, d, f, g⟩ := h ((List.mem_append.1 (sub.subset hx)).resolve_right hz)
  obtain ⟨m₁, m₂, e', a', b'⟩ := ahead_sub (e ▸ sub) a hz
  refine ⟨⟨m₁, m₂, e', a', by omega⟩, c, ?_, same hx ▸ f, fun p => stays p ▸ g p⟩
  rwa [cycleOf_eq, stays, same hx]

theorem fills_snoc (v : Turn) (p : ℕ) :
    fills C (done ++ [v]) p = fills C done p + if v.ask.peer = p ∧ (v.bill C).isSome then 1 else 0 := by
  simp only [fills, List.countP_append, List.countP_singleton, decide_eq_true_eq]

theorem running_left {q : ℕ} (left : ∃ y ∈ s.waiting.eraseIdx i, y.peer = q ∧ y.ready ≤ now) :
    running C (answer C s now i) q =
      if (q < C.n ↔ (s.ask i).peer < C.n) then cycleOf C s (s.ask i).peer else running C s q := by
  obtain ⟨u, w, e, a, b⟩ := answer_running (C := C) (now := now) s i
  rw [← e q]
  unfold running; rw [a, b]; split
  · rename_i c
    obtain ⟨y, hy, c1, c2⟩ := left
    rw [drained, if_pos (List.any_eq_true.2 ⟨y, w ▸ hy, decide_eq_true ⟨c2, c1 ▸ c⟩⟩)]
  · rfl

theorem Waits.turn (h : Waits C x r done s) (ok : Ok C s) (near : Near C s) (next : next C s now = some i)
    (due : x.ready ≤ now) : Waits C x r (done ++ [⟨e, now, s, i⟩]) (answer C s now i) := by
  intro hx
  have hp := asker_lt ok next
  have hi := (next_lt s next).1
  have ew := (answer_fields (C := C) (now := now) s i hp).2.1
  rw [ew] at hx
  have hx₀ := List.mem_of_mem_eraseIdx hx
  obtain ⟨⟨l₁, l₂, e₁, a, b⟩, c, d, f, g⟩ := h hx₀
  have first := next_first next (q := x.peer) ⟨x, hx₀, rfl, due⟩
  have ask : (⟨e, now, s, i⟩ : Turn).ask = s.ask i := rfl
  have bill : (⟨e, now, s, i⟩ : Turn).bill C = Spec.bill C s now i := rfl
  refine ⟨?_, fun n v hv => ?_, ?_, f.trans (running_le s i _).1, fun p ne kind => ?_⟩
  · rw [ew, List.countP_append, List.countP_singleton, ask]
    by_cases mine : (s.ask i).peer = x.peer
    · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem ((List.mem_append.1 (e₁ ▸ hx₀)).resolve_right a)
      have hj' : j < s.waiting.length := by rw [e₁, List.length_append]; omega
      have ej' : s.ask j = x := by rw [ask_mem s hj', ← ej]; simp [e₁, List.getElem_append_left hj]
      have le : i < l₁.length := by
        by_contra gt
        exact (of_decide_eq_true (next_oldest next)).2 j (by omega) ⟨ej' ▸ due, by rw [ej', mine]⟩
      have := countP_eraseIdx (fun w : Waiting => decide (w.peer = x.peer)) l₁ le
      have ei : l₁[i] = s.ask i := by rw [ask_mem s hi]; simp [e₁, List.getElem_append_left le]
      rw [ei] at this
      refine ⟨l₁.eraseIdx i, l₂, by rw [e₁, List.eraseIdx_append_of_lt_length le], a, ?_⟩
      simp only [mine, decide_true, if_true] at this ⊢; omega
    · obtain ⟨m₁, m₂, e', a', b'⟩ := ahead_sub (x := x) (l := s.waiting.eraseIdx i) (l₁ := l₁) (l₂ := l₂) (z := [])
        (by rw [List.append_nil, ← e₁]; exact List.eraseIdx_sublist ..) a (by simp)
      exact ⟨m₁, m₂, e', a', by simp only [mine, decide_false, Bool.false_eq_true, if_false]; omega⟩
  · rcases List.mem_append.1 hv with hv | hv
    · exact c n v hv
    · rw [List.mem_singleton.1 hv]; exact first.1 n
  · rw [fills_snoc, ask, bill]
    by_cases mine : (s.ask i).peer = x.peer
    · rw [cycleOf_eq, answer_cycle hp, running_left ⟨x, hx, rfl, due⟩, mine]
      have := cycleOf_eq (C := C) (s := s) x.peer
      simp only [true_and, if_true, plus]
      generalize top = T
      split <;> omega
    · exact (waits next hp ⟨x, hx₀, rfl, due⟩ mine).2.trans (by omega)
  · have up := near.cycle_le (now := now) hp p
    rw [fills_snoc, ask, bill]
    split
    · rename_i paid
      refine .inr ?_
      rw [answer_cycle hp, if_pos ⟨paid.1.symm, paid.2⟩, cycleOf_eq]
      have : running C s p = running C s x.peer := by simp only [running, kind]
      have h₁ := g p ne kind
      simp only [plus] at f ⊢
      generalize top = T at f h₁ ⊢
      omega
    · exact (g p ne kind).imp_right fun c => c.trans up

/-- What I says of the turns so far and the state is kept by each step at a time from T on, if the events meet Q. -/
structure Lasts (C : Conf) (I : List Turn → State → Prop) (T : ℕ) (Q : Event → Prop) : Prop where
  turn : ∀ {done s now e i}, I done s → Ok C s → Near C s → next C s now = some i → T ≤ now →
    I (done ++ [⟨e, now, s, i⟩]) (answer C s now i)
  search : ∀ {done s now}, I done s → I done (search C s now)
  step : ∀ {done s v}, I done s → (∀ now, v ≠ .tick now) → Q v → I done (step C s v)
  time : ∀ {now}, Q (.tick now) → T ≤ now
  taken : ∀ {done s}, I done s → I done { s with actions := [] }

/-- The turns of one tick from the state s on. -/
theorem Lasts.serve {I T Q} (K : Lasts C I T Q) (due : T ≤ now) : ∀ (k : ℕ) {s : State} {done : List Turn}, I done s →
    Ok C s → Near C s → I (done ++ turnsFrom C e now k s) ((serveOne C · now)^[k] s) ∧
    ∀ b u d, turnsFrom C e now k s = b ++ u :: d → I (done ++ b) u.state
  | 0, _, _, h, _, _ => ⟨by simpa [turnsFrom] using h, fun b _ _ c => by cases b <;> cases c⟩
  | k + 1, s, done, h, ok, near => by
    rw [turnsFrom, Function.iterate_succ_apply, serveOne]
    cases c : next C s now with
    | none => exact K.serve due k h ok near
    | some i =>
      obtain ⟨a, b⟩ := K.serve due k (K.turn (e := e) h ok near c due) (ok.answer i) (near.answer (asker_lt ok c))
      refine ⟨by simpa using a, fun l u d g => ?_⟩
      cases l with
      | nil => cases g; simpa using h
      | cons v l =>
        have g₂ := (List.cons.inj g).2
        obtain rfl : (⟨e, now, s, i⟩ : Turn) = v := (List.cons.inj g).1
        simpa using b l u d g₂

/-- A turn of a tick opens the rest of the tick. -/
theorem turns_from : ∀ (k : ℕ) {s : State} {a t rest}, Ok C s → turnsFrom C e now k s = a ++ t :: rest →
    ∃ j, t :: rest = turnsFrom C e now j t.state ∧ (serveOne C · now)^[k] s = (serveOne C · now)^[j] t.state ∧
      t.event = e ∧ t.state.waiting.Sublist s.waiting
  | 0, _, a, _, _, _, h => by cases a <;> cases h
  | k + 1, s, a, t, rest, ok, h => by
    have h₀ := h
    rw [turnsFrom, serveOne] at h
    rw [Function.iterate_succ_apply, serveOne]
    cases c : next C s now with
    | none => rw [c] at h; exact turns_from k ok h
    | some i =>
      rw [c] at h
      cases a with
      | nil =>
        obtain rfl : (⟨e, now, s, i⟩ : Turn) = t := (List.cons.inj h).1
        exact ⟨k + 1, h₀.symm, by rw [Function.iterate_succ_apply, serveOne, c], rfl, .refl _⟩
      | cons u a =>
        obtain ⟨j, g₁, g₂, g₃, g₄⟩ := turns_from k (ok.answer i) (List.cons.inj h).2
        refine ⟨j, g₁, g₂, g₃, g₄.trans ?_⟩
        rw [(answer_fields (C := C) (now := now) s i (asker_lt ok c)).2.1]; exact List.eraseIdx_sublist ..

theorem Waits.search (h : Waits C x r done s) : Waits C x r done (search C s now) := by
  have l := Line.search (C := C) (now := now) s
  refine h.move (z := []) (by simp [l.1]) (by simp) ((Stays.refl s).quiet (quiet_search s)) fun _ => ?_
  simp only [running, l.2.1, l.2.2.1]

theorem stays_step {v : Event} (h : ∀ now, v ≠ .tick now) : Stays s (step C s v) := by
  cases v with
  | tick now => exact absurd rfl (h now)
  | broadcast now m => exact stays_broadcast m
  | vote now p m => exact (Stays.refl s).quiet (quiet_vote s p m)
  | receive now p m => exact stays_receive p m
  | block now p b => exact (Stays.refl s).quiet (quiet_block s p b)
  | unplayed now p m => exact (Stays.refl s).quiet (quiet_unplayed s p m)
  | counts => exact fun _ => rfl

theorem Waits.step (h : Waits C x r done s) {v : Event} (hv : ∀ now, v ≠ .tick now) (later : v.after C x) :
    Waits C x r done (step C s v) := by
  have due : ∀ now ∈ v.time, x.ready ≤ now := fun now c => (later now c).1
  have once : ∀ {salt held}, v.brings C x.peer = some (.ask x.digest salt held) → ¬∃ now ∈ v.time, now ≤ x.ready :=
    fun c ⟨now, a, b⟩ => Nat.not_lt.2 b ((later now a).2 _ _ c)
  obtain ⟨l, ch, ⟨e₁, e₂, e₃⟩, still⟩ := step_change (C := C) (s := s) hv
  have sub : ∃ z, l.Sublist (s.waiting ++ z) ∧ x ∉ z := by
    cases ch with
    | none => exact ⟨[], by simp, by simp⟩
    | block _ => exact ⟨[], by simp, by simp⟩
    | cover _ => exact ⟨[], by simp, by simp⟩
    | @join y _ _ c d => exact ⟨[y], .refl _, fun g => by cases List.mem_singleton.1 g; exact once c d⟩
    | @swap y _ _ _ _ c d => exact ⟨[y], List.eraseIdx_sublist .., fun g => by cases List.mem_singleton.1 g; exact once c d⟩
  obtain ⟨z, a, b⟩ := sub
  refine h.move (e₁ ▸ a) b (stays_step hv) fun hx => ?_
  unfold running; split
  · rename_i n
    cases ht : v.time with
    | none => exact (still ht).2.1
    | some now =>
      refine e₃.resolve_right fun c => c (List.any_eq_true.2 ⟨x, e₁ ▸ hx, decide_eq_true ⟨?_, n⟩⟩)
      rw [ht]; exact due now ht
  · exact e₂.1

theorem waits_kept : Lasts C (Waits C x r) x.ready (·.after C x) :=
  ⟨Waits.turn, Waits.search, fun h => h.step, fun h => (h _ rfl).1, fun h => h.move (z := []) (by simp) (by simp) (fun _ => rfl) fun _ => rfl⟩

/-- If the first of the turns done sent a Fill, the pace holds the next answer back by the spans of all their Fills. -/
def Slowed (C : Conf) (rate : ℕ) (done : List Turn) (s : State) : Prop :=
  ∀ v ∈ done.head?, (v.bill C).isSome → after (v.now - slack) (spans C rate done) ≤ s.freeAt

theorem after_more {a b c d e : ℕ} (h : after a b ≤ c) : after a (b + d) ≤ after (max c e) d := by
  unfold after at *
  generalize 2 ^ 64 * 10 ^ 9 - 1 = T at *
  omega
theorem after_first {a c d : ℕ} : after a (0 + d) ≤ after (max c a) d := by
  unfold after
  generalize 2 ^ 64 * 10 ^ 9 - 1 = T
  omega
theorem at_rate (F : ℕ → ℕ) (z : ℕ) {rate : ℕ} {o : Option ℕ} :
    o = some rate → (match o with | some r => F r | none => z) = F rate := by rintro rfl; rfl
theorem at_bill (g : Bill → ℕ) (b : Bill) (z : ℕ) : ((some b).map g).getD z = g b := rfl

theorem answer_free {rate : ℕ} (h : C.rate = some rate) : (answer C s now i).freeAt =
    ((bill C s now i).map fun b => after (max s.freeAt (now - slack)) (b.span rate)).getD s.freeAt := by
  unfold answer bill
  extract_lets x c s₁ s₂
  have e : s₂.freeAt = s.freeAt := by
    obtain ⟨a, e⟩ := drained_eq (C := C) (now := now) (if x.peer < C.n then { s₁ with cycle := c } else { s₁ with outer := c })
    unfold s₂; rw [e]; split <;> rfl
  clear_value s₂
  cases keptFor s x with
  | none => exact e
  | some k =>
    dsimp only [Option.filter]
    split
    · exact (at_rate (fun r => after (max s.freeAt (now - slack))
        (min ((Message.fill x.digest (k.fill x.missing)).encode.length * 10 ^ 9) top / r)) _ h).trans
        (at_bill (fun b => after (max s.freeAt (now - slack)) (b.span rate)) ⟨now, x.peer, k.slot, x.digest,
          (Message.fill x.digest (k.fill x.missing)).encode, _, _, _, _, _⟩ _).symm
    · exact e

theorem at_none (F : ℕ → ℕ) (z : ℕ) {o : Option ℕ} : o = none → (match o with | some r => F r | none => z) = z := by
  rintro rfl; rfl
theorem answer_unpaced (h : C.rate = none) : (answer C s now i).freeAt = s.freeAt := by
  unfold answer
  extract_lets x c s₁ s₂
  have e : s₂.freeAt = s.freeAt := by
    obtain ⟨a, e⟩ := drained_eq (C := C) (now := now) (if x.peer < C.n then { s₁ with cycle := c } else { s₁ with outer := c })
    unfold s₂; rw [e]; split <;> rfl
  clear_value s₂
  cases keptFor s x with
  | none => exact e
  | some k =>
    dsimp only
    split
    · exact at_none (fun r => after (max s.freeAt (now - slack))
        (min ((Message.fill x.digest (k.fill x.missing)).encode.length * 10 ^ 9) top / r)) _ h
    · exact e
theorem after_le {a b c d : ℕ} (h : a ≤ b) : after (max a (b - c)) d ≤ after b d := by
  unfold after
  generalize 2 ^ 64 * 10 ^ 9 - 1 = T
  omega

/-- The pace ends when the spans of the Fills have passed. -/
theorem free_serve {T : ℕ} : ∀ (k : ℕ) {s : State}, s.freeAt ≤ T →
    (∀ t ∈ turnsFrom C e now k s, ∀ rate ∈ C.rate, ∀ b ∈ t.bill C, after t.now (b.span rate) ≤ T) →
    ((serveOne C · now)^[k] s).freeAt ≤ T
  | 0, _, h, _ => h
  | k + 1, s, h, g => by
    rw [turnsFrom, serveOne] at g
    rw [Function.iterate_succ_apply, serveOne]
    cases c : next C s now with
    | none => rw [c] at g; exact free_serve k h g
    | some i =>
      rw [c] at g
      refine free_serve k ?_ fun t ht => g t (List.mem_append_right _ ht)
      cases hr : C.rate with
      | none => exact (answer_unpaced hr).trans_le h
      | some rate =>
        rw [answer_free hr]
        cases hb : bill C s now i with
        | none => exact h
        | some b =>
          have free : s.freeAt ≤ now := Nat.not_lt.1 fun d => by rw [next, if_pos d] at c; cases c
          rw [at_bill]
          exact (after_le free).trans (g ⟨e, now, s, i⟩ (by simp) rate hr b hb)

theorem least_some {α : Type} (r : α → α → Bool) : ∀ {l : List α}, l ≠ [] → (least r l).isSome
  | x :: l, _ => foldl_keeps (P := fun o : Option α => o.isSome = true) (l := l) (fun b y _ h => by
      cases b with
      | none => rfl
      | some z => dsimp only; split <;> rfl) (some x) rfl
theorem next_some {q : ℕ} (d : Due s now q) (free : s.freeAt ≤ now) : (next C s now).isSome := by
  obtain ⟨j, hj, old, -⟩ := d.oldest
  rw [next, if_neg (Nat.not_lt.2 free)]
  exact least_some _ (List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hj, old⟩))

theorem slowed_kept {rate : ℕ} (hr : C.rate = some rate) : Lasts C (Slowed C rate) 0 fun _ => True := by
  refine ⟨fun {done s now e i} h _ _ _ _ v hv paid => ?_, fun h v hv paid => (h v hv paid).trans_eq (Line.search _).2.2.2.symm,
    fun {done s v} h hv _ w hw paid => ?_, fun _ => Nat.zero_le _, fun h => h⟩
  · have sum : spans C rate (done ++ [⟨e, now, s, i⟩]) =
        spans C rate done + ((bill C s now i).map (·.span rate)).getD 0 := by
      cases c : bill C s now i <;> simp [spans, List.filterMap_append, Turn.bill, c]
    rw [answer_free hr, sum]
    cases done with
    | nil =>
      cases hv
      obtain ⟨b, c⟩ := Option.isSome_iff_exists.1 paid
      rw [show bill C s now i = some b from c, at_bill, at_bill]
      exact after_first
    | cons u l =>
      have := h v hv paid
      cases bill C s now i with
      | none => exact this
      | some b => rw [at_bill, at_bill]; exact after_more this
  · obtain ⟨_, -, ⟨-, c, -⟩, -⟩ := step_change (C := C) (s := s) hv
    exact (h w hw paid).trans_eq c.2.symm

end Refine.ChainRelay.Spec.Order
