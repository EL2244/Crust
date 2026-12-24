import Cost.Proof.ShapeSet
/-! # Tables whose cells depend on the key, empty values, and tables with a default -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β ι : Type} {δ : ι → Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

/-- A weaker relation joins a stronger one. -/
instance (priority := 300) {r r' : Rep α} [h : Sub r' r] : Join r r' r := ⟨fun _ _ => id, h.out⟩
instance (priority := 290) {r r' : Rep α} [h : Sub r r'] : Join r r' r' := ⟨h.out, fun _ _ => id⟩

/-! ## Tables with a type for each key -/
def tables [Data ι] (r : (i : ι) → Rep (δ i)) : Rep ((i : ι) → δ i) := fun f w => ∀ i, r i (f i) (w.get (code i).path)
/-- r at the key i. -/
class At (r : (i : ι) → Rep (δ i)) (i : ι) (r' : outParam (Rep (δ i))) : Prop where out : r i = r'
instance {r : (i : ι) → Rep (δ i)} {i : ι} : At r i (r i) := ⟨rfl⟩
section
variable {_ : Data ι} {f : (i : ι) → δ i} {i : ι} {r : (i : ι) → Rep (δ i)} {r' r'' : Rep (δ i)}
instance (priority := 395) evRead [Source v f] [h : Ev E v f (tables r) c m] [h' : Ev E v i (sized b) c' m'] [t : At r i r'] :
    Ev E v (f i) r' (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ p p' =>
  ⟨t.out ▸ p'.1 ▸ p i, Nat.mul_le_mul_left 2 p'.2⟩
instance (priority := 900) evWrite [j : Inj ι] {d : ∀ a b : ι, PLift (Decidable (a = b))} {y : δ i} [h : Ev E v f (tables r) c m]
    [h' : Ev E v i (sized b) c' m'] [t : At r i r'] [h'' : Ev E v y r'' c'' m''] [s : Sub r'' r'] :
    Ev E v (@Function.update ι δ (fun a b => (d a b).down) f i y) (tables r) (ap .put c (.pair c' c'')) (m + (m' + m'' + 1) + 1 + 2 * b + 1) :=
  h.op .put (h'.two h'') fun g _ p ⟨u, u', e, q, q'⟩ => by
    subst e; refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 q.2⟩
    show r z _ ((g.put u.path u').get _)
    rw [q.1, get_put]
    by_cases e : z = i
    · subst e; rw [if_pos rfl, @Function.update_self _ _ (_), t.out]; exact s.out _ _ q'
    · rw [if_neg fun e' => e (j.out e'), @Function.update_of_ne _ _ (_) _ _ e]; exact p z
instance {s : (i : ι) → Rep (δ i)} [h : ∀ i, Sub (r i) (s i)] : Sub (tables r) (tables s) := ⟨fun _ _ p i => (h i).out _ _ (p i)⟩
end

/-! ## Values that the number 0 holds -/
class Blank (r : Rep α) (x : α) : Prop where out : r x (num 0)
instance {r : Rep α} : Blank (maybe r) none := ⟨rfl⟩
instance {r : Rep α} : Blank (many r k) [] := ⟨many_nil.2 rfl⟩
instance : Blank (upto n) 0 := ⟨rfl, Nat.zero_le n⟩
instance {x : α} : Blank any x := ⟨trivial⟩
instance {_ : Data α} : Blank (asSet : Rep (List α)) [] := ⟨asSet_zero (by simp)⟩
instance {_ : Data α} : Blank (asSet : Rep (Finset α)) ∅ := ⟨asSet_zero (by simp)⟩
instance {r r' : Rep α} {x : α} [h : Blank r x] [h' : Blank r' x] : Blank (twoWays r r') x := ⟨h.out, h'.out⟩
instance {r : Rep α} {r' : Rep β} {x y} [h : Blank r x] [h' : Blank r' y] : Blank (both r r') (x, y) := ⟨h.out, h'.out⟩
instance {_ : Data α} {r : Rep β} {f : α → β} [h : ∀ x, Blank r (f x)] : Blank (table r) f := ⟨fun x => (get_zero _).symm ▸ (h x).out⟩
instance {_ : Data ι} {r : (i : ι) → Rep (δ i)} {f} [h : ∀ i, Blank (r i) (f i)] : Blank (tables r) f :=
  ⟨fun i => (get_zero _).symm ▸ (h i).out⟩
/-- An empty state costs one step. -/
theorem Ev.blank {r : Rep α} {x : α} [h : Blank r x] : Ev E v x r (.num 0) 1 := ⟨_, _, rfl, h.out, le_rfl⟩

/-! ## Tables with a default -/
/-- An empty cell holds d, and a written cell holds its value under a tag. -/
def withDefault (d : α) (r : Rep α) : Rep α := fun x w => ∃ o, maybe r o w ∧ x = o.getD d
instance {d : α} {r : Rep α} : Blank (withDefault d r) d := ⟨none, rfl, rfl⟩
instance {d : α} {r r' : Rep α} [h : Sub r r'] : Sub (withDefault d r) (withDefault d r') :=
  ⟨fun _ _ ⟨o, p, e⟩ => ⟨o, Sub.out _ _ p, e⟩⟩
section
variable {_ : Data α} {f : α → β} {x : α} {d y : β} {r r₁ r' : Rep β}
instance (priority := 410) [Source v f] [h : Ev E v f (table (withDefault d r)) c m] [h' : Ev E v x (sized b) c' m'] [h'' : Ev E v d r₁ c'' m'']
    [j : Join r r₁ r'] : Ev E v (f x) r' (onSome (ap .get c c') c'' .snd) (m + m' + 1 + 2 * b + 1 + max m'' 1 + 11) := by
  obtain ⟨u, i, h1, ⟨o, h2, e⟩, h3⟩ := (h.op (z := f x) (r'' := withDefault d r) .get h' fun _ _ p p' =>
    ⟨p'.1 ▸ p x, Nat.mul_le_mul_left 2 p'.2⟩).out
  exact e ▸ Ev.caseOption (·.getD d) ⟨u, i, h1, h2, h3⟩ (h''.as (j.right _)) fun z => ev_snd (j.left _ _ z.ok)
instance (priority := 1100) [i : Inj α] {q : ∀ a b : α, PLift (Decidable (a = b))} [h : Ev E v f (table (withDefault d r)) c m] [h' : Ev E v x (sized b) c' m']
    [h'' : Ev E v y r₁ c'' m''] [j : Join r r₁ r'] : Ev E v (@Function.update α (fun _ => β) (fun a b => (q a b).down) f x y) (table (withDefault d r'))
      (ap .put c (.pair c' (.pair (.num 1) c''))) (m + (m' + (m'' + 3) + 1) + 1 + 2 * b + 1) :=
  have g : Ev E v y (withDefault d r') (.pair (.num 1) c'') (m'' + 3) :=
    (h''.tag 1 fun _ p => ⟨some y, ⟨rfl, j.right _ _ p⟩, rfl⟩).le (by simp; omega)
  have := j.sub.1
  have g' : Ev E v f (table (withDefault d r')) c m := h.as (Sub.out _)
  h.op .put (h'.two g) fun t _ p ⟨u, u', e, q, q'⟩ => by
    subst e; refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 q.2⟩
    show withDefault d r' _ ((t.put u.path u').get _)
    rw [q.1, get_put]
    by_cases e : z = x
    · subst e; rw [if_pos rfl, @Function.update_self _ _ (_)]; exact q'
    · rw [if_neg fun e' => e (i.out e'), @Function.update_of_ne _ _ (_) _ _ e]; exact Sub.out _ _ (p z)
end
end Cost
