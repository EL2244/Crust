import Cost.Proof.Shape
/-! # Rules on whole lists -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k k' m m' m'' n : ℕ} {r r' r'' : Rep α} {l l' : List α}

theorem done_lt {d t : List α} {y : α} (e : l = d ++ y :: t) (h : l.length ≤ k) : d.length < k := by
  subst e; simp at h; omega
theorem Ev.long (h : Ev E v l (many r k) c m) : l.length ≤ k := let ⟨_, _, _, g, _⟩ := h.out; g.1

/-! ## Length, reverse, append and map -/
instance (priority := 900) [h : Ev E v l (many r k) c m] : Ev E v l.length (upto k)
    (walk c (.num 0) (ap .add (.comp .snd .fst) (.num 1))) (m + 1 + k * (k.size + 9 + k.size + 23) + 16) :=
  h.walk (x := ()) (s₀ := fun _ s => s = num 0) (fun d s => s = num d.length) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ => id)
    (fun d y t e u s _ g => by
      have := Nat.size_le_size (done_lt e h.long).le
      exact ⟨num (d.length + 1), 3 + (Nat.size 1 + 1) + 1 + (d.length.size + Nat.size 1 + 1) + 1, by subst g; rfl, by simp,
        by simp only [Nat.size_one]; omega⟩) fun _ g => ⟨g, h.long⟩
theorem Ev.revAppend (h : Ev E v l (many r k) c m) (h' : Ev E v l' (many r k') c' m') :
    Ev E v (l.reverse ++ l') (many r (k + k')) (Cost.walk c c' (.pair .snd (.comp .snd .fst))) (m + m' + k * (5 + k.size + 23) + 16) :=
  h.walk (fun d => many r (d.length + k') (d.reverse ++ l')) h' (fun _ g => by simpa using g)
    (fun d y t e u s g g' => ⟨pair u s, _, rfl, by simpa [Nat.add_right_comm] using many.cons g g', le_rfl⟩)
    fun _ g => g.le (by have := h.long; have := h'.long; simp; omega)
instance [h : Ev E v l (many r k) c m] : Ev E v l.reverse (many r k) (walk c (.num 0) (.pair .snd (.comp .snd .fst)))
    (m + 1 + k * (5 + k.size + 23) + 16) := by simpa using h.revAppend (evNil (k := 0))
instance (priority := 900) [h : Ev E v l (many r k) c m] [h' : Ev E v l' (many r' k') c' m'] [j : Join r r' r''] :
    Ev E v (l ++ l') (many r'' (k + k'))
      (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) c' (.pair .snd (.comp .snd .fst)))
      (m + 1 + k * (5 + k.size + 23) + 16 + m' + k * (5 + k.size + 23) + 16) := by
  have h1 : Ev E v l.reverse (many r'' k) _ _ := (inferInstance : Ev E v l.reverse _ _ _).as fun _ g => many_mono j.left g g.1
  simpa using h1.revAppend (h'.as fun _ g => many_mono j.right g g.1)
/-- The results on the cells, last first. -/
theorem Ev.revMap {f : α → β} {s : Rep β} (h : Ev E v l (many r k) c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) s c' m') :
    Ev E v (l.map f).reverse (many s k) (Cost.walk c (.num 0) (.pair (Cost.atCell c') (.comp .snd .fst)))
      (m + 1 + k * (5 + m' + 1 + 3 + 1 + k.size + 23) + 16) :=
  h.walk (fun d => many s d.length (d.map f).reverse) (evNil (r := s) (k := 0)) (fun _ => id)
    (fun d y t e u x g g' => ((h' ⟨y, u, g⟩).atCell.two (Ev.soFar (e := ()) (s := fun _ t => t = x) rfl)).as
      fun _ ⟨_, _, e, g1, g2⟩ => by subst e; subst g2; simpa using many.cons g1 g')
    fun _ g => g.le (by simpa using h.long)
instance {f : α → β} {s : Held r → Rep β} {s'} [h : Ev E v l (many r k) c m] [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (s z) c' m']
    [e : Const s s'] : Ev E v (l.map f) (many s' k)
      (walk (walk c (.num 0) (.pair (atCell c') (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst)))
      (m + 1 + k * (5 + m' + 1 + 3 + 1 + k.size + 23) + 16 + 1 + k * (5 + k.size + 23) + 16) := by
  obtain rfl := e.out
  have := h.revMap h'
  simpa using (inferInstance : Ev E v (l.map f).reverse.reverse _ _ _)

/-! ## Folds -/
/-- foldl, where s holds the value so far. z holds that value and the cell. -/
theorem Ev.foldl {f : β → α → β} {x : β} (s : Rep β) (h : Ev E v l (many r k) c m) (h' : Ev E v x s c' m')
    (h'' : ∀ z : Held (both s r), Ev E (pair v z.w) (f z.a.1 z.a.2) s c'' m'') :
    Ev E v (l.foldl f x) s (Cost.walk c c' (.comp c'' (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))))
      (m + m' + k * (9 + m'' + 1 + k.size + 23) + 16) :=
  h.walk (fun d => s (d.foldl f x)) h' (fun _ => id) (fun d y _ _ u t g g' =>
    Ev.comp (e := ()) (r := fun _ w => w = pair v (pair t u)) ⟨_, 9, rfl, rfl, le_rfl⟩ fun _ e =>
      e ▸ (h'' ⟨(d.foldl f x, y), pair t u, g', g⟩).as fun _ g => by simpa using g) fun _ => id
instance {f : β → α → β} {x : β} {s : Rep β} {s₁ : Held (both s r) → Rep β} {s₂} [h : Ev E v l (many r k) c m] [h' : Ev E v x s c' m']
    [h'' : ∀ z : Held (both s r), Ev E (pair v z.w) (f z.a.1 z.a.2) (s₁ z) c'' m''] [e : Const s₁ s₂] [j : Sub s₂ s] :
    Ev E v (l.foldl f x) s (walk c c' (.comp c'' (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))))
      (m + m' + k * (9 + m'' + 1 + k.size + 23) + 16) := by
  obtain rfl := e.out; exact h.foldl s h' fun z => (h'' z).as fun _ => j.out _ _
instance {p : α → Bool} [h : Ev E v l (many r k) c m] [h' : ∀ z : Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m'] :
    Ev E v (l.countP p) (upto k) (walk c (.num 0) (ap .add (.comp .snd .fst) (atCell c')))
      (m + 1 + k * (3 + (5 + m' + 1) + 1 + (k.size + 2) + 1 + k.size + 23) + 16) :=
  h.walk (x := ()) (s₀ := fun _ s => s = num 0) (fun d s => s = num (d.countP p)) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ => id)
    (fun d y t e u s g g' => (Ev.soFar (e := ()) (s := fun _ t => t = num (d.countP p)) g').op .add (h' ⟨y, u, g⟩).atCell
      fun _ _ g1 g2 => by
        have := Nat.size_le_size (List.countP_le_length.trans (done_lt e h.long).le : d.countP p ≤ k)
        rw [g1, g2.1]
        cases e' : p y <;> simp [Op.run, code, Val.nat, e'] <;> omega)
    fun _ g => ⟨g, List.countP_le_length.trans h.long⟩
instance {d : PLift (BEq α)} {x : α} {s} [h : Ev E v (l.countP fun y => @BEq.beq α d.down y x) s c m] :
    Ev E v (@List.count α d.down x l) s c m := h
instance (priority := 1050) {p : α → Prop} [h : Ev E v l (many r k) c m]
    [h' : ∀ z : Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m'] :
    Ev E v (∀ x ∈ l, p x) (sized 2) (walk c (.num 1) (.ite (.comp .snd .fst) (atCell c') (.num 0)))
      (m + 2 + k * (3 + max (5 + m' + 1) 1 + 1 + k.size + 23) + 16) :=
  h.walk (fun d => sized 2 (∀ x ∈ d, p x)) (ev_true trivial) (fun _ g => by simpa using g)
    (fun d y _ _ u s g g' => Ev.as (r := sized 2) (e := ∀ x ∈ d ++ [y], p x) ((Ev.soFar g').branch (fun _ => test_zero)
      (fun hp => (h' ⟨y, u, g⟩).atCell.test (by simp [or_imp, forall_and]; exact fun _ => hp))
      fun hp => ev_false fun e => hp fun x hx => e x (by simp [hx])) fun _ => id) fun _ => id
instance (priority := 1050) {p : α → Prop} [h : Ev E v (¬ ∀ x ∈ l, ¬ p x) (sized b) c m] : Ev E v (∃ x ∈ l, p x) (sized 2) c m := h.test (by simp)
instance {x : α} [h : Ev E v (∃ y ∈ l, y = x) (sized b) c m] : Ev E v (x ∈ l) (sized 2) c m := h.test (by simp)
instance [h : Ev E v (∀ x ∈ l, x ∈ l') (sized b) c m] : Ev E v (l ⊆ l') (sized 2) c m := h.test Iff.rfl
/-- Each cell is tested against the cells before it, so the cost is the square of the length. -/
instance {p : α → α → Prop} [h : Ev E v l (many r k) c m]
    [h' : ∀ z : Held (both (many r k) r), Ev E (pair v z.w) (∀ y ∈ z.a.1, p y z.a.2) (sized b) c' m'] :
    Ev E v (l.Pairwise p) (sized 2) (.comp .fst (walk c (.pair (.num 1) (.num 0))
      (.pair (.ite (.comp .fst (.comp .snd .fst)) (.comp c' (.pair (.comp .fst .fst) (.pair (.comp .snd (.comp .snd .fst)) .snd)))
        (.num 0)) (.pair .snd (.comp .snd (.comp .snd .fst))))))
      (m + 4 + k * (5 + max (11 + m' + 1) 1 + 1 + 7 + 1 + k.size + 23) + 16 + 1 + 1) :=
  Ev.comp (m' := 1) (e := ()) (r := fun _ s => sized 2 (l.Pairwise p) s.fst)
    (h.walk (x := ()) (s₀ := fun _ s => s = pair (num 1) (num 0))
      (fun d s => sized 2 (d.Pairwise p) s.fst ∧ many r d.length d.reverse s.snd) ⟨_, _, rfl, rfl, by decide⟩
      (fun _ e => e ▸ ⟨⟨by simp [code, fst], by decide⟩, many_nil.2 rfl⟩) (fun d y t e u s g g' => by
        have h1 : Ev E (pair (pair v s) u) (d.Pairwise p) (sized 2) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, g'.1, le_rfl⟩
        have h2 : Ev E (pair (pair v s) u) (∀ x ∈ d.reverse, p x y) (sized b)
            (.comp c' (.pair (.comp .fst .fst) (.pair (.comp .snd (.comp .snd .fst)) .snd))) (11 + m' + 1) :=
          Ev.comp (e := ()) (r := fun _ w => w = pair v (pair s.snd u)) ⟨_, 11, rfl, rfl, le_rfl⟩ fun _ e' =>
            e' ▸ h' ⟨(d.reverse, y), pair s.snd u, g'.2.le (by simpa using (done_lt e h.long).le), g⟩
        have h3 : Ev E (pair (pair v s) u) ((d ++ [y]).Pairwise p) (sized 2) _ _ := h1.branch (fun _ => test_zero)
          (fun hp => h2.test (by simp [List.pairwise_append, hp])) fun hp => ev_false fun g => hp (List.pairwise_append.1 g).1
        have h4 : Ev E (pair (pair v s) u) () (fun _ w => w = pair u s.snd) (.pair .snd (.comp .snd (.comp .snd .fst))) 7 :=
          ⟨_, _, rfl, rfl, le_rfl⟩
        exact (h3.two h4).as fun _ ⟨_, _, e1, g1, g2⟩ => by subst e1; subst g2; exact ⟨g1, by simpa [snd] using many.cons g g'.2⟩)
      fun _ g => g.1) fun _ g => ⟨_, _, rfl, g, le_rfl⟩
instance [h : Ev E v (l.Pairwise fun x y => ¬ x = y) (sized b) c m] : Ev E v l.Nodup (sized b) c m := h
instance {p : α → Bool} [h : Ev E v (∀ x ∈ l, p x = true) (sized b) c m] : Ev E v (l.all p) (sized 2) c m := h.bool (by simp)
instance {p : α → Bool} [h : Ev E v (∃ x ∈ l, p x = true) (sized b) c m] : Ev E v (l.any p) (sized 2) c m := h.bool (by simp)
end Cost
