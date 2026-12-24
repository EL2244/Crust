import Lang.Sem
/-! A static bound on the number of oracle queries of a statement. -/
namespace Threshold.Lang
universe u

/-- Bounds on the lengths of the arrays. -/
abbrev Sizes := List (Option Nat)
def Slice.bound (Γ : Sizes) (x : Slice) : Option Nat := match x.len with | .lit n => some n | _ => Γ.getD x.a none
def Head.sizes (h : Head) (ps : Sizes) : Sizes := ps ++ h.locals.map fun l => some (l.size.getD 0)
def times (lo hi : Expr) : Nat → Option Nat
  | 0 => some 0
  | k + 1 => match lo, hi with
    | .lit l, .lit h => some ((h - l) * (k + 1))
    | _, .lit h => some (h * (k + 1))
    | _, _ => none

def cost : Sizes → Stmt → Option Nat
  | Γ, .seq a b => (cost Γ a).bind fun x => (cost Γ b).map (x + ·)
  | Γ, .ite _ a b => (cost Γ a).bind fun x => (cost Γ b).map (max x)
  | Γ, .for _ lo hi body => (cost Γ body).bind (times lo hi)
  | Γ, .call h body _ _ _ arrs => cost (h.sizes (arrs.map (·.bound Γ))) body
  | Γ, .xof _ dst _ => (dst.bound Γ).map fun n => (n + 63) / 64
  | _, _ => some 0

def Proc.cost (p : Proc) : Option Nat := Lang.cost (p.head.sizes (p.head.params.map fun _ => none)) p.body

/-- Computations with a cost and a property of their results. -/
structure Graded (m : Type → Type u) [Monad m] where
  G : ∀ {α : Type}, Nat → m α → (α → Prop) → Prop
  pure : ∀ {α : Type} {a : α} {P : α → Prop}, P a → G 0 (pure a) P
  bind : ∀ {α β : Type} {a b : Nat} {x : m α} {f : α → m β} {P : α → Prop} {Q : β → Prop},
    G a x P → (∀ v, P v → G b (f v) Q) → G (a + b) (x >>= f) Q
  mono : ∀ {α : Type} {a b : Nat} {x : m α} {P Q : α → Prop}, G a x P → a ≤ b → (∀ v, P v → Q v) → G b x Q

/-- The arrays of s keep to the bounds. -/
def Sized (Γ : Sizes) (s : St) : Prop := ∀ a n, Γ.getD a none = some n → (s.arr a).size ≤ n

theorem size_splice' (a : Array Nat) (o : Nat) (b : Array Nat) : (splice a o b).size = a.size := by
  unfold splice
  generalize List.range b.size = l
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih]; simp [wr]

theorem size_arr_change (s : St) (a b : Nat) (f : Array Nat → Array Nat) (hf : ∀ x, (f x).size = x.size) :
    ((s.change a f).arr b).size = (s.arr b).size := by
  simp only [St.change, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  cases s.arrs[b]? <;> split <;> simp [hf]

theorem Sized.change {Γ : Sizes} {s : St} (h : Sized Γ s) (a : Nat) (f : Array Nat → Array Nat)
    (hf : ∀ x, (f x).size = x.size) : Sized Γ (s.change a f) := fun b n hb => by
  rw [size_arr_change s a b f hf]; exact h b n hb

theorem Sized.write {Γ : Sizes} {s : St} (h : Sized Γ s) (r : Region) (b : Array Nat) : Sized Γ (s.write r b) :=
  h.change _ _ fun _ => size_splice' ..

theorem Sized.back {Γ : Sizes} (t : St) (j : Nat) (ps : List Arr) (rs : List Region) {s : St} (h : Sized Γ s) :
    Sized Γ (back t j ps rs s) := by
  induction ps generalizing j rs s with
  | nil => exact h
  | cons p ps ih =>
    cases rs with
    | nil => exact h
    | cons r rs => refine ih _ _ ?_; split; exact h.write _ _; exact h

/-- Each array keeps to the bound at its place. -/
inductive Under : Sizes → List (Array Nat) → Prop
  | nil : Under [] []
  | cons {b Γ x l} : (∀ n, b = some n → x.size ≤ n) → Under Γ l → Under (b :: Γ) (x :: l)

theorem Under.append {Γ Δ l k} (h : Under Γ l) (h' : Under Δ k) : Under (Γ ++ Δ) (l ++ k) := by
  induction h with
  | nil => exact h'
  | cons hb _ ih => exact .cons hb ih

theorem Under.get {Γ l} (h : Under Γ l) (a n : Nat) (ha : Γ.getD a none = some n) : (l.getD a #[]).size ≤ n := by
  induction h generalizing a with
  | nil => simp at ha
  | cons hb _ ih =>
    cases a with
    | zero => exact hb n ha
    | succ a => exact ih a ha

theorem Sized.frame {ps : Sizes} {as : List (Array Nat)} (hu : Under ps as) (h : Head) (vs : List Nat) :
    Sized (h.sizes ps) (h.frame vs as) := fun a n ha => by
  have hl : ∀ l : List Arr, Under (l.map fun l => some (l.size.getD 0)) (l.map fun l => zeros (l.size.getD 0)) := fun l => by
    induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons (fun n hn => by cases hn; simp [zeros]) ih
  have := (hu.append (hl h.locals)).get a n ha
  simpa [Head.frame, St.arr, List.getD_eq_getElem?_getD] using this

theorem under_none {ps : List Arr} {l : List (Array Nat)} (h : l.length = ps.length) : Under (ps.map fun _ => none) l := by
  induction ps generalizing l with
  | nil => cases l with
    | nil => exact .nil
    | cons => simp at h
  | cons p ps ih => cases l with
    | nil => simp at h
    | cons x l => exact .cons nofun (ih (by simpa using h))

end Threshold.Lang
