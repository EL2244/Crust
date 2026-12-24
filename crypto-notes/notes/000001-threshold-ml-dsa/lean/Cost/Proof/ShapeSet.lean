import Cost.Proof.LogicOption
/-! # Sets held as tables of bits

A test of membership or an insertion costs the bits of the key, whatever the size of the set. A list that is only added
to and tested is held as the set of its members. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β σ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

/-- The table has the bit 1 at the members of s. -/
def asSet [Data α] [Membership α σ] : Rep σ := fun s w => ∀ x : α, w.get (code x).path = code (x ∈ s)
section
variable {_ : Data α} {_ : Membership α σ} {s s' : σ} {x : α}
theorem asSet_zero (h : ∀ x : α, x ∉ s) : asSet s (num 0) := fun x => by simp [get_zero, code, h x]
theorem asSet_put [i : Inj α] (h : asSet s w) (e : ∀ y : α, y ∈ s' ↔ y = x ∨ y ∈ s) : asSet s' (w.put (code x).path (num 1)) :=
  fun y => by
    rw [get_put, h y]
    by_cases g : y = x
    · simp [code, g, e]
    · simp [code, g, e, i.out.eq_iff]
theorem Ev.insert [Inj α] (h : Ev E v s asSet c m) (h' : Ev E v x (sized b) c' m') (e : ∀ y : α, y ∈ s' ↔ y = x ∨ y ∈ s) :
    Ev E v s' asSet (ap .put c (.pair c' (.num 1))) (m + (m' + 2 + 1) + 1 + 2 * b + 1) :=
  h.op .put (h'.two (ev_true (E := E) trivial)) fun _ _ t ⟨_, _, g, p, p'⟩ => by
    obtain ⟨rfl, p⟩ := p; obtain ⟨rfl, -⟩ := p'; subst g
    exact ⟨by simpa [Op.run, fst, snd, code] using asSet_put t e, Nat.mul_le_mul_left 2 p⟩
instance (priority := 1100) evMem [h : Ev E v s asSet c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (x ∈ s) (sized 2) (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ t ⟨e, p⟩ => by
  subst e; exact ⟨⟨t x, by simp only [Op.run]; rw [t x]; exact Small.out _⟩, Nat.mul_le_mul_left 2 p⟩
end

/-! ## Lists and finite sets -/
section
variable {_ : Data α} {x : α} {l l' : List α} {s : Finset α}
instance (priority := 800) : Ev E v ([] : List α) asSet (.num 0) 1 := ⟨_, _, rfl, asSet_zero (by simp), le_rfl⟩
instance : Ev E v (∅ : Finset α) asSet (.num 0) 1 := ⟨_, _, rfl, asSet_zero (by simp), le_rfl⟩
variable [Inj α]
instance (priority := 850) [h : Ev E v l asSet c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (x :: l) asSet (ap .put c (.pair c' (.num 1))) (m + (m' + 2 + 1) + 1 + 2 * b + 1) := h.insert h' (by simp)
instance {d : ∀ a b : α, PLift (Decidable (a = b))} [h : Ev E v s asSet c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (@insert _ _ (@Finset.instInsert α fun a b => (d a b).down) x s) asSet (ap .put c (.pair c' (.num 1))) (m + (m' + 2 + 1) + 1 + 2 * b + 1) := h.insert h' (by simp)
/-- The cell of a walk goes into the set that the state holds. -/
theorem cell_insert {d : List α} {t u : Val} (p : sized b x u) (g : asSet (d ++ l) t) : Ev E (pair (pair v t) u) (d ++ [x] ++ l) asSet
    (ap .put (.comp .snd .fst) (.pair .snd (.num 1))) (3 + (1 + 2 + 1) + 1 + 2 * b + 1) :=
  (Ev.soFar g).insert (ev_snd p) (by simp; tauto)
/-- The members of a list that is held cell by cell join a set. -/
instance (priority := 850) [h : Ev E v l' (many (sized b) k) c m] [h' : Ev E v l asSet c' m'] : Ev E v (l' ++ l) asSet
    (walk c c' (ap .put (.comp .snd .fst) (.pair .snd (.num 1)))) (m + m' + k * (3 + (1 + 2 + 1) + 1 + 2 * b + 1 + k.size + 23) + 16) :=
  h.walk (fun d => asSet (d ++ l)) h' (fun _ => id) (fun _ _ _ _ _ _ p g => (cell_insert p g).as fun _ => id) fun _ => id
/-- The set of the members of a list that is held cell by cell. -/
theorem Ev.members (h : Ev E v l (many (sized b) k) c m) : Ev E v l asSet
    (Cost.walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (.num 1)))) (m + 1 + k * (2 * b + 9 + k.size + 23) + 16) :=
  have h' : Ev E v ([] : List α) asSet (.num 0) 1 := ⟨_, _, rfl, asSet_zero (by simp), le_rfl⟩
  ((inferInstance : Ev E v (l ++ []) asSet _ _).as fun _ t => by simpa using t).le (by rw [show 3 + (1 + 2 + 1) + 1 + 2 * b + 1 = 2 * b + 9 by omega])
/-- The state of the test holds its verdict so far and the members so far. -/
abbrev fresh : Code := .pair (.ite (ap .get (.comp .snd (.comp .snd .fst)) .snd) (.num 0) (.comp .fst (.comp .snd .fst)))
  (ap .put (.comp .snd (.comp .snd .fst)) (.pair .snd (.num 1)))
/-- Nodup in steps that grow with the length, and not with its square. -/
theorem Ev.nodup (h : Ev E v l (many (sized b) k) c m) : Ev E v l.Nodup (sized 2)
    (.comp .fst (Cost.walk c (.pair (.num 1) (.num 0)) fresh)) (m + 4 + k * (4 * b + 26 + k.size + 23) + 16 + 1 + 1) := by
  refine Ev.comp (m' := 1) (e := ()) (r := fun _ t => sized 2 l.Nodup t.fst) (h.walk (x := ()) (s₀ := fun _ t => t = pair (num 1) (num 0))
    (fun d t => sized 2 d.Nodup t.fst ∧ asSet d t.snd) ⟨_, _, rfl, rfl, by simp⟩
    (fun _ e => by subst e; exact ⟨⟨by simp [code, fst], by decide⟩, asSet_zero (by simp)⟩) (fun d y _ _ u t p g => ?_) fun _ g => g.1)
    fun _ g => ⟨_, _, rfl, g, le_rfl⟩
  have h1 : Ev E (pair (pair v t) u) d asSet (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, g.2, le_rfl⟩
  have h2 : Ev E (pair (pair v t) u) d.Nodup (sized 2) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, g.1, le_rfl⟩
  have h3 := (evMem (h := h1) (h' := ev_snd p)).branch (e := (d ++ [y]).Nodup) (r := sized 2) (fun _ => test_zero)
    (fun e => ev_false fun n => by simp [List.nodup_append] at n; exact n.2 y e rfl)
    fun e => h2.test (by simp [List.nodup_append]; exact fun _ a ha g => e (g ▸ ha))
  exact ((h3.two (h1.insert (s' := d ++ [y]) (ev_snd p) (by simp; tauto))).as fun _ ⟨_, _, e, q, q'⟩ => e ▸ ⟨q, q'⟩).le (by omega)
end

/-! ## A set of numbers that is fixed before the code -/
theorem length_path : ∀ u : Val, u.path.length ≤ 2 * u.size
  | num n => by simp [path, Val.size, List.length_flatMap, Nat.size_eq_bits_len]; omega
  | pair x y => by have := length_path x; have := length_path y; simp [path, Val.size]; omega
theorem size_put (x : Val) : ∀ (p : List Bool) (t : Val), (t.put p x).size ≤ t.size + 2 * p.length + x.size
  | [], _ => by simp [put]
  | d :: p, t => by
    have := size_put x p t.fst; have := size_put x p t.snd
    cases d <;> cases t <;> simp [put, Val.size, fst, snd] at * <;> omega
def setValue : List ℕ → Val | [] => num 0 | x :: l => (setValue l).put (num x).path (num 1)
theorem setValue_spec {N : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, x ≤ N) → asSet l (setValue l) ∧ (setValue l).size ≤ l.length * (4 * wd N + 2) + 1
  | [], _ => ⟨asSet_zero (by simp), by simp [setValue, Val.size]⟩
  | x :: l, h => by
    obtain ⟨g, g'⟩ := setValue_spec l fun y e => h y (by simp [e])
    have := size_put (num 1) (num x).path (setValue l); have := length_path (num x)
    have := Nat.size_le_size (h x (by simp))
    exact ⟨asSet_put g (by simp), by simp only [setValue, Val.size, wd_eq, Nat.size_one, List.length_cons, Nat.succ_mul] at *; omega⟩
/-- The value is fixed before the code. -/
class Settled (x : α) : Prop where
/-- The members of C up to N, as a constant. -/
def settledCode (C : Finset ℕ) (N : ℕ) : Code := quote (setValue ((List.range (N + 1)).filter (· ∈ C)))
theorem settled_spec (C : Finset ℕ) (N : ℕ) : let l := (List.range (N + 1)).filter (· ∈ C)
    asSet l (setValue l) ∧ (setValue l).size ≤ (N + 1) * (4 * wd N + 2) + 1 := by
  obtain ⟨g, g'⟩ := setValue_spec (N := N) ((List.range (N + 1)).filter (· ∈ C)) fun x e => by simp at e; omega
  exact ⟨g, g'.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (by simp))))⟩
instance {C : Finset ℕ} {N : ℕ} : Sized (settledCode C N) ((N + 1) * (4 * wd N + 2) + 1) := ⟨(size_quote _).trans_le (settled_spec C N).2⟩
instance {C : Finset ℕ} {N : ℕ} [Settled C] [h : Up E v n N c m] : Ev E v (n ∈ C) (sized 2) (ap .get (settledCode C N) c)
    ((N + 1) * (4 * wd N + 2) + 1 + m + 1 + 2 * wd N + 1) :=
  (evMem (h := ⟨_, _, run_quote E v _, (settled_spec C N).1, (settled_spec C N).2⟩) (h' := h.ev.as fun _ => upto_sized)).test
    (by simpa using fun _ => Nat.lt_succ_of_le h.ev.most)

/-! ## A value held in two ways -/
def twoWays (r r' : Rep α) : Rep α := fun x w => r x w.fst ∧ r' x w.snd
instance (priority := 380) {_ : Data α} {l : List α} {r} [h : Ev E v l (many r k) c m] [h' : Ev E v l asSet c' m'] :
    Ev E v l (twoWays (many r k) asSet) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
/-- One step d leads from what r holds to what r' holds. -/
class View (r r' : Rep α) (d : outParam Code) : Prop where out : ∀ E x w, r x w → Ev E w x r' d 1
instance {r r' : Rep α} : View (twoWays r r') r .fst := ⟨fun _ _ _ t => ⟨_, _, rfl, t.1, le_rfl⟩⟩
instance {r r' : Rep α} : View (twoWays r r') r' .snd := ⟨fun _ _ _ t => ⟨_, _, rfl, t.2, le_rfl⟩⟩
/-- One value that both relations hold. -/
def also (r r' : Rep α) : Rep α := fun x w => r x w ∧ r' x w
instance {r r' : Rep α} : View (also r r') r .id := ⟨fun _ _ _ t => ⟨_, _, rfl, t.1, le_rfl⟩⟩
instance {r r' : Rep α} : View (also r r') r' .id := ⟨fun _ _ _ t => ⟨_, _, rfl, t.2, le_rfl⟩⟩
theorem Ev.view {x : α} {r r' : Rep α} (h : Ev E v x r c m) [i : View r r' c'] : Ev E v x r' (.comp c' c) (m + 1 + 1) :=
  h.comp (i.out E x)
instance (priority := 440) {x : α} {r r' : Rep α} [h : Var v x r c m] [View r r' c'] : Ev E v x r' (.comp c' c) (m + 1 + 1) :=
  (h.out E).view
instance (priority := 840) {x : α × β} {r₁ r₂ r' : Rep α} {s} [h : Ev E v x (both (twoWays r₁ r₂) s) c m] [View (twoWays r₁ r₂) r' c'] :
    Ev E v x.1 r' (.comp c' (.comp .fst c)) (m + 1 + 1 + 1 + 1) := Ev.view inferInstance
instance (priority := 840) {x : β × α} {r₁ r₂ r' : Rep α} {s} [h : Ev E v x (both s (twoWays r₁ r₂)) c m] [View (twoWays r₁ r₂) r' c'] :
    Ev E v x.2 r' (.comp c' (.comp .snd c)) (m + 1 + 1 + 1 + 1) := Ev.view inferInstance
instance (priority := 840) {x : α × β} {r₁ r₂ r' : Rep α} {s} [h : Ev E v x (both (also r₁ r₂) s) c m] [View (also r₁ r₂) r' c'] :
    Ev E v x.1 r' (.comp c' (.comp .fst c)) (m + 1 + 1 + 1 + 1) := Ev.view inferInstance
instance (priority := 840) {x : β × α} {r₁ r₂ r' : Rep α} {s} [h : Ev E v x (both s (also r₁ r₂)) c m] [View (also r₁ r₂) r' c'] :
    Ev E v x.2 r' (.comp c' (.comp .snd c)) (m + 1 + 1 + 1 + 1) := Ev.view inferInstance
instance {r₁ r₂ r₃ r₄ : Rep α} [h : Sub r₁ r₂] [h' : Sub r₃ r₄] : Sub (also r₁ r₃) (also r₂ r₄) :=
  ⟨fun _ _ t => ⟨h.out _ _ t.1, h'.out _ _ t.2⟩⟩
instance {r₁ r₂ r₃ r₄ : Rep α} [h : Sub r₁ r₂] [h' : Sub r₃ r₄] : Sub (twoWays r₁ r₃) (twoWays r₂ r₄) :=
  ⟨fun _ _ t => ⟨h.out _ _ t.1, h'.out _ _ t.2⟩⟩
end Cost
