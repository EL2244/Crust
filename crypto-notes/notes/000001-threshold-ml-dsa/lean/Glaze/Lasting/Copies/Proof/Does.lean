import Glaze.Lasting.Copies.Proof.Basic

/-! # The moves of game L under all rules, case by case, with what the reduction asks in each case -/

namespace Glaze.Lasting.Copies

variable {Mem File : Type}

/-- A process without its memory. -/
abbrev Proc.strip (p : Proc Mem) : Proc Unit := ⟨p.h, p.place, p.phase, ()⟩

/-- The state with process `i` replaced. -/
abbrev State.put (s : State Mem File) (i : ℕ) (q : Proc Mem) : State Mem File := { s with procs := s.procs.set i q }

/-- What the reduction asks at the moment of a call, if the plain process has come to this place. -/
def deliver (σ : Shape) (shown : ℕ → List Shown) (h : Hist) (i : ℕ) : List Ask :=
  match h.calls.drop i with
  | y :: ys => if i = (shown h.count).length then
      (if i = 0 then [.start h.count h.task] else []) ++ .step y :: frees σ h ys (i + 1) else []
  | [] => []

/-- For each count that was opened, the last value of its entry and the first memory of its processes. -/
abbrev Ghost (Mem : Type) : Type := ℕ → Option (Hist × Mem)

/-- The cases of a move, with what the reduction asks and the record of counts after the move. -/
inductive Does (σ : Shape) (κ : Local Mem File) (shown : ℕ → List Shown) (s : State Mem File) (g : Ghost Mem) :
    State Mem File → Event → List Ask → Ghost Mem → Prop
  | nothing : Does σ κ shown s g s .quiet [] g
  | startPool (t r n S f) : t.pool = some (n, S) → s.files n = some f →
      Does σ κ shown s g ⟨{ s.log with count := s.log.count + 1, entries := ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries }, s.files,
        s.procs ++ [⟨⟨s.log.count + 1, t, r, []⟩, 0, .ready false, κ.load (s.log.count + 1) t (some f)⟩]⟩ .quiet []
        (Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, κ.load (s.log.count + 1) t (some f))))
  | startSetup (t r) : t.pool = none → s.log.setups < σ.cap → s.log.name = none →
      Does σ κ shown s g ⟨{ s.log with
          count := s.log.count + 1
          entries := ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries
          setups := s.log.setups + 1
          note := some (s.log.count + 1) }, s.files,
        s.procs ++ [⟨⟨s.log.count + 1, t, r, []⟩, 0, .ready false, κ.load s.log.setups t none⟩]⟩ .quiet
        [.start (s.log.count + 1) t, .step (0, ⟨s.log.count + 1, t, r, []⟩)]
        (Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, κ.load s.log.setups t none)))
  | take (i x p) : s.procs[i]? = some p → p.phase = .ready false → p.place = p.h.calls.length → p.h ∈ s.log.entries →
      Does σ κ shown s g ⟨{ s.log with entries := p.h.push x :: s.log.entries.filter (·.count ≠ p.h.count) }, s.files,
        s.procs.set i { p with h := p.h.push x }⟩ .quiet
        (frees σ (p.h.push x) ((p.h.push x).calls.drop p.place) p.place)
        (Function.update g p.h.count ((g p.h.count).map fun y => (p.h.push x, y.2)))
  | ends (i p) : s.procs[i]? = some p → Does σ κ shown s g (s.put i { p with phase := .ended }) .quiet [] g
  | finish (i p) : s.procs[i]? = some p →
      (p.phase = .cleared ∨ ∃ b, p.phase = .ready b ∧ p.place < p.h.calls.length ∧ σ.place p.h p.place = .free) →
      Does σ κ shown s g (s.put i ⟨p.h, p.place + 1, if (κ.answer p).1.goesOn then .ready false else .ended, (κ.answer p).2⟩)
        (.showed p.h p.place (κ.answer p).1) [] g
  | clear (i p b) : s.procs[i]? = some p → p.phase = .ready b → p.place < p.h.calls.length → σ.place p.h p.place = .other →
      s.log.admits rules p.h → Does σ κ shown s g (s.put i { p with phase := .cleared }) (.passed p.h p.place ∅)
        (if b then [] else deliver σ shown p.h p.place) g
  | read (i p b) : s.procs[i]? = some p → p.phase = .ready b → p.place < p.h.calls.length → σ.place p.h p.place = .digits →
      s.log.admits rules p.h → Does σ κ shown s g (s.put i { p with phase := .read s.log.name s.log.marks s.log.version }) .quiet [] g
  | file (i p b) : s.procs[i]? = some p → p.phase = .ready b → p.place < p.h.calls.length → σ.place p.h p.place = .store →
      Does σ κ shown s g { s.put i { p with phase := .filed } with
        files := Function.update s.files p.h.count (some (κ.file p.mem)) } .quiet [] g
  | write (i p) : s.procs[i]? = some p → p.phase = .read s.log.name s.log.marks s.log.version → p.h ∈ s.log.entries →
      Does σ κ shown s g { s.put i { p with phase := .cleared } with
        log := { s.log with marks := s.log.marks ∪ (κ.answer p).1.failed, version := s.log.version + 1 } }
        (.passed p.h p.place (κ.answer p).1.failed) (deliver σ shown p.h p.place) g
  | again (i p a b c) : s.procs[i]? = some p → p.phase = .read a b c →
      Does σ κ shown s g (s.put i { p with phase := .ready true }) .quiet [] g
  | name (i p) : s.procs[i]? = some p → p.phase = .filed → s.log.note = some p.h.count → s.log.name = none →
      Does σ κ shown s g { s.put i { p with phase := .ended } with log := { s.log with name := some p.h.count, note := none } } .quiet
        (deliver σ shown p.h p.place) g
  | copy (p) : p ∈ s.procs → Does σ κ shown s g { s with procs := s.procs ++ [p] } .quiet [] g
  | resume (h n S) : h.task.pool = some (n, S) → h ∈ s.log.entries → s.log.admits rules h →
      Does σ κ shown s g { s with procs := s.procs ++ [⟨h, 0, .ready false, κ.load h.count h.task (s.files n)⟩] } .quiet [] g
  | close (c) : Does σ κ shown s g { s with log := { s.log with entries := s.log.entries.filter (·.count ≠ c) } } .quiet [] g
  | drop : Does σ κ shown s g
      { s with log := { s.log with name := none, marks := ∅, version := s.log.version + 1, entries := [] } } .quiet [.drop] g

@[simp] theorem outside_log (s : State Mem File) : s.outside.log = s.log := rfl

theorem outside_procs (s : State Mem File) (i : ℕ) : s.outside.procs[i]? = (s.procs[i]?).map Proc.strip := by
  simp [State.outside]

@[simp] theorem outside_starts (σ : Shape) (s : State Mem File) (t : Task) : s.outside.starts σ t = s.starts σ t := by
  unfold State.starts
  cases t.pool
  · rfl
  · simp [State.outside]

theorem asks_step (σ : Shape) (shown : ℕ → List Shown) (s : State Mem File) {i : ℕ} {p : Proc Mem} (hp : s.procs[i]? = some p) :
    asks σ rules s.outside shown (.step i) =
      if s.log.passes rules p.h p.phase ∧ (p.phase = .ready false → σ.place p.h p.place = .other) ∧ p.phase ≠ .ready true
      then deliver σ shown p.h p.place else [] := by
  simp only [asks, moment, outside_procs, hp, Option.map_some, Option.elim, outside_log, deliver]
  cases p.h.calls.drop p.place with
  | nil => simp
  | cons y ys => by_cases e : p.place = (shown p.h.count).length <;> simp only [e, true_and, false_and, if_true, if_false, ite_self, decide_eq_true_eq]

theorem does_step (σ : Shape) (κ : Local Mem File) (shown : ℕ → List Shown) (s : State Mem File) (g : Ghost Mem) {i : ℕ}
    {p : Proc Mem} (hp : s.procs[i]? = some p) :
    Does σ κ shown s g (advance σ rules κ s i p).1 (advance σ rules κ s i p).2 (asks σ rules s.outside shown (.step i)) g := by
  rw [asks_step σ shown s hp]
  unfold advance
  cases e : p.phase with
  | ended => simpa [Log.passes] using Does.nothing
  | cleared => simpa [Log.passes] using Does.finish i p hp (.inl e)
  | filed =>
    by_cases ok : s.log.passes rules p.h .filed
    · have ok' := ok
      simp only [Log.passes, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok'
      simpa [ok] using Does.name i p hp e ok'.1 ok'.2
    · simpa [ok] using Does.ends i p hp
  | read a b c =>
    by_cases ok : s.log.passes rules p.h (.read a b c)
    · have ok' := ok
      simp only [Log.passes, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok'
      obtain ⟨⟨rfl, rfl, rfl⟩, hm⟩ := ok'
      simpa [ok] using Does.write i p hp e hm
    · simpa [ok] using Does.again i p a b c hp e
  | ready b =>
    by_cases hl : p.h.calls.length ≤ p.place
    · have : deliver σ shown p.h p.place = [] := by simp [deliver, List.drop_eq_nil_of_le hl]
      simpa [hl, this] using Does.nothing
    · have hl' := not_le.1 hl
      simp only [hl, if_false]
      cases k : σ.place p.h p.place with
      | free => cases b <;> simpa using Does.finish i p hp (.inr ⟨_, e, hl', k⟩)
      | store => cases b <;> simpa using Does.file i p _ hp e hl' k
      | other =>
        by_cases ok : s.log.passes rules p.h (.ready b)
        · have ok' := ok
          simp only [Log.passes, Bool.and_eq_true] at ok'
          cases b <;> simpa [ok] using Does.clear (shown := shown) i p _ hp e hl' k ok'.1
        · simpa [ok] using Does.ends i p hp
      | digits =>
        by_cases ok : s.log.passes rules p.h (.ready b)
        · have ok' := ok
          simp only [Log.passes, Bool.and_eq_true] at ok'
          cases b <;> simpa [ok] using Does.read i p _ hp e hl' k ok'.1
        · simpa [ok] using Does.ends i p hp

theorem does (σ : Shape) (κ : Local Mem File) (shown : ℕ → List Shown) (s : State Mem File) (g : Ghost Mem) (m : Move) :
    ∃ g', Does σ κ shown s g (move σ rules κ s m).1 (move σ rules κ s m).2 (asks σ rules s.outside shown m) g' := by
  cases m with
  | start t r =>
    simp only [move, asks, outside_starts, outside_log]
    by_cases h : s.starts σ t
    · have h' := h
      unfold State.starts at h'
      cases e : t.pool with
      | none =>
        simp only [e, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at h'
        exact ⟨_, by simpa [h] using Does.startSetup (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g) t r e h'.1 h'.2⟩
      | some y =>
        obtain ⟨n, S⟩ := y
        simp only [e, Option.elim] at h'
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h'
        exact ⟨_, by simpa [h, hf] using Does.startPool (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g) t r n S f e hf⟩
    · exact ⟨_, by simpa [h] using Does.nothing (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g)⟩
  | take i x =>
    simp only [move, asks, outside_procs, outside_log]
    cases hp : s.procs[i]? with
    | none => exact ⟨_, by simpa using Does.nothing (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g)⟩
    | some p =>
      have e : p.strip.idle = p.idle := rfl
      simp only [Option.map_some, Option.elim, e]
      by_cases hi : p.idle
      · by_cases hm : p.h ∈ s.log.entries
        · have hi' := hi
          simp only [Proc.idle, Bool.and_eq_true, decide_eq_true_eq] at hi'
          exact ⟨_, by simpa [hi, hm] using Does.take (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g) i x p hp hi'.1 hi'.2 hm⟩
        · exact ⟨_, by simpa [hi, hm] using Does.ends (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g) i p hp⟩
      · exact ⟨_, by simpa [hi] using Does.nothing (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g)⟩
  | step i =>
    cases hp : s.procs[i]? with
    | none => exact ⟨_, by simpa [move, asks, outside_procs, hp] using Does.nothing (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g)⟩
    | some p => exact ⟨g, by simpa only [move, hp, Option.elim] using does_step σ κ shown s g hp⟩
  | copy i =>
    cases hp : s.procs[i]? with
    | none => exact ⟨_, by simpa [move, asks, hp] using Does.nothing (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g)⟩
    | some p => exact ⟨_, by simpa [move, asks, hp] using Does.copy (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g) p (List.mem_of_getElem? hp)⟩
  | resume h =>
    simp only [move, asks]
    cases e : h.task.pool with
    | none => exact ⟨_, by simpa using Does.nothing (σ := σ) (κ := κ) (shown := shown) (s := s) (g := g)⟩
    | some y =>
      obtain ⟨n, S⟩ := y
      dsimp only
      split_ifs with ok
      · simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
        exact ⟨g, Does.resume h n S e ok.1.2 ok.2⟩
      · exact ⟨g, Does.nothing⟩
  | close c => exact ⟨g, Does.close c⟩
  | drop => exact ⟨g, Does.drop⟩

/-- The next move of the process reads the result of its call. -/
def Uses (σ : Shape) (l : Log) (p : Proc Mem) : Prop :=
  p.phase = .cleared ∨ (∃ b, p.phase = .ready b ∧ p.place < p.h.calls.length ∧ σ.place p.h p.place = .free) ∨
    (p.phase = .read l.name l.marks l.version ∧ p.h ∈ l.entries)

theorem outside_put (s : State Mem File) (i : ℕ) (q : Proc Mem) : (s.put i q).outside = s.outside.put i q.strip := by
  simp [State.outside, List.map_set]

/-- A move commutes with the passage to the outside, if the repeated result is the true one where it is read. -/
theorem move_outside (σ : Shape) (κ : Local Mem File) (shown : ℕ → List Shown) (s : State Mem File) (m : Move)
    (H : ∀ i p, m = .step i → s.procs[i]? = some p → Uses σ s.log p → (shown p.h.count).getD p.place default = (κ.answer p).1) :
    move σ rules (repeats shown) s.outside m = ((move σ rules κ s m).1.outside, (move σ rules κ s m).2) := by
  cases m with
  | start t r =>
    simp only [move, outside_starts, outside_log]
    split_ifs
    · cases t.pool <;> simp [State.outside]
    · rfl
  | take i x =>
    simp only [move, outside_procs, outside_log]
    cases hp : s.procs[i]? with
    | none => rfl
    | some p =>
      have e : p.strip.idle = p.idle := rfl
      simp only [Option.map_some, e]
      by_cases hi : p.idle <;> by_cases hm : p.h ∈ s.log.entries <;> simp [hi, hm, State.outside, List.map_set]
  | step i =>
    simp only [move, outside_procs]
    cases hp : s.procs[i]? with
    | none => rfl
    | some p =>
      have H' := H i p rfl hp
      simp only [Option.map_some, Option.elim, advance, outside_log, repeats]
      cases e : p.phase with
      | ended => rfl
      | cleared => have := H' (.inl e); simp only [this]; simp [State.outside, List.map_set]
      | filed => simp [State.outside, List.map_set]
      | read a b c =>
        by_cases ok : s.log.passes rules p.h (.read a b c)
        · have ok' := ok
          simp only [Log.passes, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok'
          obtain ⟨⟨rfl, rfl, rfl⟩, hm⟩ := ok'
          have := H' (.inr (.inr ⟨e, hm⟩))
          simp only [this]
          simp [ok, State.outside, List.map_set]
        · simp [ok, State.outside, List.map_set]
      | ready b =>
        by_cases hl : p.h.calls.length ≤ p.place
        · simp [hl]
        · simp only [hl, if_false]
          cases k : σ.place p.h p.place with
          | free => have := H' (.inr (.inl ⟨b, e, not_le.1 hl, k⟩)); simp only [this]; simp [State.outside, List.map_set]
          | other => by_cases ok : s.log.passes rules p.h (.ready b) <;> simp [ok, State.outside, List.map_set]
          | digits => by_cases ok : s.log.passes rules p.h (.ready b) <;> simp [ok, State.outside, List.map_set]
          | store =>
            simp only [State.outside, List.map_set, Prod.mk.injEq, State.mk.injEq, true_and, and_true]
            funext n
            by_cases hn : n = p.h.count <;> simp [hn]
  | copy i => cases hp : s.procs[i]? <;> simp [move, hp, State.outside]
  | resume h =>
    simp only [move, outside_log]
    cases h.task.pool with
    | none => rfl
    | some y =>
      by_cases h1 : σ.resume <;> by_cases h2 : h ∈ s.log.entries <;> by_cases h3 : s.log.admits rules h <;>
        simp [h1, h2, h3, State.outside]
  | close c => rfl
  | drop => rfl

end Glaze.Lasting.Copies
