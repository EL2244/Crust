import Cost.Proof.Logic
/-! # Lists held cell by cell, and counters

walk visits each cell once. All rules on whole lists come from it, and cost the bound on the length times the steps for
one cell. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k k' m m' m'' n : ℕ} {r r' r'' : Rep α}

/-! ## The relation many -/
theorem many_nil : many r k [] w ↔ w = num 0 := by
  cases w <;> simp [many, rounds]
theorem many_cons {x : α} {l : List α} : many r (k + 1) (x :: l) w ↔ ∃ u t, w = pair u t ∧ r x u ∧ many r k l t := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨_, _, h5, h3, by simpa using h1, ?_, h4⟩
    rw [h5] at h2; simpa [rounds] using h2
  · rintro ⟨u, t, rfl, h1, h2, h3, h4⟩
    exact ⟨by simpa using h2, by simp [rounds, h3], h1, h4, rfl⟩
theorem many_mono (h : ∀ x w, r x w → r' x w) : ∀ {l : List α} {k k' : ℕ} {w}, many r k l w → l.length ≤ k' → many r' k' l w
  | [], _, _, _, g, _ => many_nil.2 (many_nil.1 g)
  | _ :: _, 0, _, _, g, _ => absurd g.1 (by simp)
  | _ :: _, _, 0, _, _, e => absurd e (by simp)
  | _ :: _, _ + 1, _ + 1, _, g, e => let ⟨u, t, e', g1, g2⟩ := many_cons.1 g
    many_cons.2 ⟨u, t, e', h _ _ g1, many_mono h g2 (by simpa using e)⟩
theorem many.le {l : List α} (h : many r k l w) (e : l.length ≤ k') : many r k' l w := many_mono (fun _ _ => id) h e
theorem many.cons {x : α} {l : List α} {u t : Val} (h : r x u) (h' : many r k l t) : many r (k + 1) (x :: l) (pair u t) :=
  many_cons.2 ⟨u, t, rfl, h, h'⟩
theorem many.split {x : α} {l : List α} (h : many r k (x :: l) w) : ∃ u t, w = pair u t ∧ r x u ∧ many r k l t :=
  let ⟨u, t, e, g, g'⟩ := many_cons.1 (h.le (k' := k + 1) (Nat.le_succ_of_le h.1))
  ⟨u, t, e, g, g'.le (Nat.le_of_succ_le h.1)⟩
instance [h : Sub r r'] : Sub (many r k) (many r' k) := ⟨fun _ _ g => many_mono h.out g g.1⟩
instance [j : Join r r' r''] : Join (many r k) (many r' k') (many r'' (max k k')) :=
  ⟨fun _ _ g => many_mono j.left g (g.1.trans (le_max_left ..)), fun _ _ g => many_mono j.right g (g.1.trans (le_max_right ..))⟩
theorem many_of_code [Data α] : ∀ (l : List α), (code l).size ≤ b → many (sized b) b l (code l) ∧ l.length < (code l).size
  | [], _ => ⟨many_nil.2 rfl, Nat.one_pos⟩
  | x :: l, h => by
    change (code x).size + (code l).size + 1 ≤ b at h
    obtain ⟨g, g'⟩ := many_of_code l (show (code l).size ≤ b by omega)
    refine ⟨(many.cons (r := sized b) ⟨rfl, by omega⟩ g).le (by simp; omega), ?_⟩
    change _ < (code x).size + (code l).size + 1; simp; omega
theorem code_of_many [Data α] : ∀ {l : List α} {w}, many (sized b) k l w → w = code l ∧ w.size ≤ l.length * (b + 1) + 1
  | [], _, h => by rw [many_nil.1 h]; exact ⟨rfl, by simp [Val.size]⟩
  | x :: l, _, h => by
    obtain ⟨u, t, rfl, ⟨rfl, g⟩, g'⟩ := h.split; obtain ⟨rfl, e⟩ := code_of_many g'
    exact ⟨rfl, by simp only [Val.size, List.length_cons, Nat.succ_mul]; omega⟩
/-- A list's own code holds it cell by cell, and back. -/
instance (priority := 450) {_ : Data α} {l : List α} [h : Ev E v l (sized b) c m] : Ev E v l (many (sized b) b) c m :=
  h.as fun _ ⟨e, g⟩ => e ▸ (many_of_code l (e ▸ g)).1
theorem Ev.coded [Data α] {l : List α} (h : Ev E v l (many (sized b) k) c m) : Ev E v l (sized (k * (b + 1) + 1)) c m :=
  h.as fun _ g => ⟨(code_of_many g).1, (code_of_many g).2.trans (by have := Nat.mul_le_mul_right (b + 1) g.1; omega)⟩
instance (priority := 850) evNil : Ev E v ([] : List α) (many r k) (.num 0) 1 := ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩
instance (priority := 900) : Ev E v ([] : List α) (many never 0) (.num 0) 1 := evNil
instance : Sub (many never 0) (many r k) := ⟨fun _ _ g => many_mono (fun _ _ e => e.elim) g (g.1.trans (Nat.zero_le _))⟩
instance (priority := 900) {x : α} {l : List α} [h : Ev E v x r c m] [h' : Ev E v l (many r' k) c' m'] [j : Join r r' r''] :
    Ev E v (x :: l) (many r'' (k + 1)) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => e ▸ many.cons (j.left _ _ g) (many_mono j.right g' g'.1)
instance (priority := 950) {x : α} [h : Ev E v x r c m] : Ev E v [x] (many r 1) (.pair c (.num 0)) (m + 1 + 1) :=
  (h.two (evNil (r := r) (k := 0))).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ many.cons g g'

/-! ## The walk -/
/-- One cell, on the state (v, rest, s). c reads ((v, s), cell). -/
abbrev cell (c : Code) : Code := .pair (.num 1) (.pair .fst (.pair (.comp .snd (.comp .fst .snd))
  (.comp c (.pair (.pair .fst (.comp .snd .snd)) (.comp .fst (.comp .fst .snd))))))
/-- Walks the list that c gives, from the state that c' gives. -/
abbrev walk (c c' c'' : Code) : Code :=
  .comp (.comp .snd .snd) (.comp (.loop (cell c'')) (.comp (.pair (.comp .fst .snd) .id) (.pair .id (.pair c c'))))
theorem again_cell {l : List α} (I : List α → Val → Prop) (step : ∀ d x t, l = d ++ x :: t → ∀ u s, r x u → I d s →
      Ev E (pair (pair v s) u) () (fun _ => I (d ++ [x])) c m) : ∀ (t d : List α) u s, l = d ++ t → many r k t u → I d s →
    ∃ s' j, again (run E (cell c)) t.length (pair v (pair u s)) = pure (pair v (pair (num 0) s'), j) ∧ I l s' ∧
      j ≤ t.length * (m + k.size + 23) + 1
  | [], d, u, s, e, h, g => ⟨s, 1, by rw [many_nil.1 h]; rfl, by simpa [e] using g, by simp⟩
  | x :: t, d, _, s, e, h, g => by
    obtain ⟨u, u', rfl, h1, h2⟩ := h.split
    obtain ⟨s₁, j₁, g1, g2, g3⟩ := (step d x t e u s h1 g).out
    obtain ⟨s', j, g4, g5, g6⟩ := again_cell I step t (d ++ [x]) u' s₁ (by simp [e]) h2 g2
    have e1 : run E (cell c) (pair v (pair (pair u u') s)) = pure (pair (num 1) (pair v (pair u' s₁)), Nat.size 1 + 22 + j₁) := by
      simp only [run]
      show ((((run E c (pair (pair v s) u)).bind _).bind _).bind _).bind _ = _
      rw [g1]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
    refine ⟨s', Nat.size 1 + 22 + j₁ + j + (t.length + 1).size, ?_, g5, ?_⟩
    · rw [List.length_cons, again, e1]; show (if num 1 = num 0 then _ else again _ _ (pair v (pair u' s₁))).bind _ = _
      rw [if_neg (by simp), g4]; rfl
    · have := Nat.size_le_size h.1
      simp only [List.length_cons, Nat.size_one, Nat.succ_mul] at *; omega
/-- The rule for walks. I d holds the state after the first cells d. -/
theorem Ev.walk {l : List α} {x : β} {e : γ} {s₀ : Rep β} {s₁ : Rep γ} (I : List α → Val → Prop) (h : Ev E v l (many r k) c m)
    (h' : Ev E v x s₀ c' m') (start : ∀ s, s₀ x s → I [] s) (step : ∀ d y t, l = d ++ y :: t → ∀ u s, r y u → I d s →
      Ev E (pair (pair v s) u) () (fun _ => I (d ++ [y])) c'' m'') (stop : ∀ s, I l s → s₁ e s) :
    Ev E v e s₁ (Cost.walk c c' c'') (m + m' + k * (m'' + k.size + 23) + 16) := by
  obtain ⟨u, j, h1, h2, h3⟩ := h.out; obtain ⟨s, j', h4, h5, h6⟩ := h'.out
  obtain ⟨s', i, g1, g2, g3⟩ := again_cell I step l [] u s rfl h2 (start s h5)
  have := Nat.mul_le_mul_right (m'' + k.size + 23) h2.1
  refine ⟨s', 1 + (j + j' + 1) + 1 + (3 + 1 + 1) + 1 + i + 1 + 3 + 1, ?_, stop s' g2, by omega⟩
  simp only [run, h1, h4]
  show ((again (run E (cell c'')) u.rounds (pair v (pair u s))).bind _).bind _ = _
  rw [h2.2.1, g1]; rfl
/-- Code on (v, cell), read from ((v, s), cell). -/
abbrev atCell (c : Code) : Code := .comp c (.pair (.comp .fst .fst) .snd)
theorem Ev.atCell {e : β} {s : Rep β} {t u : Val} (h : Ev E (pair v u) e s c m) : Ev E (pair (pair v t) u) e s (atCell c) (5 + m + 1) :=
  Ev.comp (e := ()) (r := fun _ x => x = pair v u) ⟨_, 5, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h
/-- The state s, read from ((v, s), cell). -/
theorem Ev.soFar {e : β} {s : Rep β} {t u : Val} (h : s e t) : Ev E (pair (pair v t) u) e s (.comp .snd .fst) 3 :=
  ⟨_, _, rfl, h, le_rfl⟩
end Cost
