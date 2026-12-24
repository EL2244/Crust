import Cost.Proof.Judge
/-! # Tables on trees, constants, and the size of code

A key's path begins no other key's path, so a write at one key keeps the cells of all other keys. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
variable {α β : Type}

theorem bits_inj {m n : ℕ} (h : m.bits = n.bits) : m = n := by
  have key : ∀ n : ℕ, n.bits.foldr Nat.bit 0 = n := fun n => by
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b n hn ih => rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]
  rw [← key m, h, key]
theorem marks_inj : ∀ {x y l l' : List Bool}, x.flatMap (fun b => [true, b]) ++ false :: l =
    y.flatMap (fun b => [true, b]) ++ false :: l' → x = y ∧ l = l'
  | [], [], _, _, h => by simpa using h
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: x, b :: y, _, _, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨e, e'⟩ := marks_inj h.2; exact ⟨by rw [h.1, e], e'⟩
theorem path_inj : ∀ {a b : Val} {l l' : List Bool}, a.path ++ l = b.path ++ l' → a = b ∧ l = l'
  | num m, num n, _, _, h => by
    simp only [path, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨e, e'⟩ := marks_inj h; exact ⟨by rw [bits_inj e], e'⟩
  | num _, pair _ _, _, _, h => by simp [path] at h
  | pair _ _, num _, _, _, h => by simp [path] at h
  | pair a b, pair c d, _, _, h => by
    simp only [path, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨e, h⟩ := path_inj h; obtain ⟨e', h⟩ := path_inj h; exact ⟨by rw [e, e'], h⟩
theorem get_put_self (x : Val) : ∀ (p : List Bool) (t : Val), (t.put p x).get p = x
  | [], _ => rfl
  | b :: p, t => by cases b <;> simp [put, Val.get, fst, snd, get_put_self x p]
theorem get_put_apart (x : Val) : ∀ (p q : List Bool) (t : Val), ¬ p <+: q → ¬ q <+: p → (t.put p x).get q = t.get q
  | [], _, _, h, _ => absurd List.nil_prefix h
  | _ :: _, [], _, _, h => absurd List.nil_prefix h
  | b :: p, c :: q, t, h, h' => by
    cases b <;> cases c <;> simp only [put, Val.get, fst, snd, Bool.false_eq_true, if_false, if_true]
    all_goals first | rfl | exact get_put_apart x p q _ (by simpa using h) (by simpa using h')
/-- A write at the key a is read at a, and keeps all other cells. -/
theorem get_put (t a b x : Val) : (t.put a.path x).get b.path = if b = a then x else t.get b.path := by
  split_ifs with e
  · rw [e, get_put_self]
  · refine get_put_apart x _ _ t (fun ⟨l, h⟩ => e ?_) fun ⟨l, h⟩ => e ?_
    · exact (path_inj (h.trans (List.append_nil _).symm)).1.symm
    · exact (path_inj (h.trans (List.append_nil _).symm)).1
theorem get_zero : ∀ p : List Bool, (num 0).get p = num 0
  | [] => rfl
  | b :: p => by cases b <;> simpa [Val.get, fst, snd] using get_zero p

/-- Under the turns b, each part that is not 0 lies on the path of a key whose cell is not 0, or inside that cell. -/
def Lean (b : List Bool) (T : Val) : Prop :=
  ∀ q, b <+: q → T.get q ≠ num 0 → ∃ k : Val, T.get k.path ≠ num 0 ∧ (q <+: k.path ∨ k.path <+: q)
theorem Lean.put {b : List Bool} {T x : Val} (h : Lean b T) (k : Val) (hx : x ≠ num 0) : Lean b (T.put k.path x) := by
  intro q hb hq
  by_cases c : q <+: k.path ∨ k.path <+: q
  · exact ⟨k, by rwa [get_put_self], c⟩
  rw [not_or] at c
  rw [get_put_apart x _ _ T c.2 c.1] at hq
  obtain ⟨k', h1, h2⟩ := h q hb hq
  refine ⟨k', ?_, h2⟩
  rw [get_put]; split_ifs; exacts [hx, h1]
/-- The place that holds a second table, where no key leads. -/
def nook (t : Val) : Val := pair (num 0) (pair (pair t (num 0)) (num 0))
/-- The table is empty off the codes of α. It is lean, or its codes are pairs and its left part holds a lean table. -/
structure Off (α : Type) [Data α] (w : Val) : Prop where
  (zero : ∀ k : Val, ¬ Codes α k → w.get k.path = num 0) (right : Lean [true] w)
  (short : (∀ x : α, ∃ p q, code x = pair p q) → ∀ k : Val, w.get k.path ≠ num 0 → k.size ≤ 8192)
  (left : Lean [] w ∨ Nonempty α ∧ (∀ x : α, ∃ p q, code x = pair p q) ∧ ∃ t, w.fst = nook t ∧ Lean [] t)
instance [Data α] {w : Val} : CoeFun (Off α w) fun _ => ∀ k : Val, ¬ Codes α k → w.get k.path = num 0 := ⟨Off.zero⟩
theorem Off.blank [Data α] : Off α (num 0) :=
  ⟨fun _ _ => get_zero _, fun q _ h => absurd (get_zero q) h, fun _ _ h => absurd (get_zero _) h, .inl fun q _ h => absurd (get_zero q) h⟩
theorem Off.put [Data α] {w x : Val} (h : Off α w) (a : α) (hx : x ≠ num 0)
    (ha : (∀ x : α, ∃ p q, code x = pair p q) → (code a).size ≤ 8192 := by exact fun c => by obtain ⟨_, _, e⟩ := c _; cases e) : Off α (w.put (code a).path x) :=
  ⟨fun k hk => by rw [get_put, if_neg fun e => hk ⟨a, e.symm⟩]; exact h k hk, h.right.put _ hx,
    fun c k u => by rw [get_put] at u; split_ifs at u with e; exacts [e ▸ ha c, h.short c k u], h.left.imp (·.put _ hx)
    fun ⟨n, e, t, u⟩ => ⟨n, e, t, by obtain ⟨p, q, c⟩ := e a; rw [c]; exact u⟩⟩

/-! ## The size of code -/
instance : Sized .id 1 := ⟨le_rfl⟩
instance : Sized .fst 1 := ⟨le_rfl⟩
instance : Sized .snd 1 := ⟨le_rfl⟩
instance : Sized .ask 1 := ⟨le_rfl⟩
instance {o} : Sized (.op o) 1 := ⟨le_rfl⟩
instance {n} : Sized (.num n) (n.size + 1) := ⟨le_rfl⟩
instance {n} : Sized (.draw n) (n.size + 1) := ⟨le_rfl⟩
instance {n} : Sized (.keep n) (n.size + 1) := ⟨le_rfl⟩
instance {n} : Sized (.box n) (n.size + 1) := ⟨le_rfl⟩
variable {f g e : Code} {a b c : ℕ}
instance [h : Sized f a] [h' : Sized g b] : Sized (.pair f g) (a + b + 1) := ⟨by have := h.out; have := h'.out; simp [Code.size]; omega⟩
instance [h : Sized f a] [h' : Sized g b] : Sized (.comp f g) (a + b + 1) := ⟨by have := h.out; have := h'.out; simp [Code.size]; omega⟩
instance [h : Sized f a] [h' : Sized g b] : Sized (.serve f g) (a + b + 1) := ⟨by have := h.out; have := h'.out; simp [Code.size]; omega⟩
instance [h : Sized f a] : Sized (.loop f) (a + 1) := ⟨by have := h.out; simp [Code.size]; omega⟩
instance [h : Sized f a] [h' : Sized g b] [h'' : Sized e c] : Sized (.ite f g e) (a + b + c + 1) :=
  ⟨by have := h.out; have := h'.out; have := h''.out; simp [Code.size]; omega⟩

/-! ## Constants -/
/-- The code that writes a given value. Its text and its run both cost the size of the value. -/
def quote : Val → Code | num n => .num n | pair a b => .pair (quote a) (quote b)
theorem size_quote : ∀ w : Val, (quote w).size = w.size
  | num _ => rfl
  | pair a b => by simp [quote, Code.size, Val.size, size_quote a, size_quote b]
theorem run_quote (E : Library) (v : Val) : ∀ w : Val, run E (quote w) v = pure (w, w.size)
  | num _ => rfl
  | pair a b => by simp only [quote, run, run_quote E v a, run_quote E v b]; rfl
instance {w} : Sized (quote w) w.size := ⟨(size_quote w).le⟩
end Cost
