import Refine.Frazil.Statement.Tables
import Refine.Frazil.Proof.Tables.Sim
/-! # Scripts whose wires hold bits -/
/-- What x returns meets P, and it returns if total is set. -/
def Refine.Frazil.Tables.Ends {α : Type} (total : Prop) (x : Aeneas.Std.Result α) (P : α → Prop) : Prop :=
  (total → Aeneas.Std.WP.spec x P) ∧ ∀ r, x = .ok r → P r

namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
open _root_.MoulinCores.Circuits (Bit bitAt)
variable {α β C B : Type} {total : Prop}

/-! ## Bits -/
@[simp] theorem bit_True : bit True = 1 := by simp [bit]
@[simp] theorem bit_False : bit False = 0 := by simp [bit]
theorem bit_pos {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
theorem bit_neg {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit, h]
theorem bit_congr {p q : Prop} (h : p ↔ q) : bit p = bit q := by rw [propext h]
theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by by_cases p <;> by_cases q <;> simp [bit, *]
theorem twice (x : Bit) : x + x = 0 := by revert x; decide
theorem bit_xor (a b : Bool) : bit ((a ^^ b) = true) = bit (a = true) + bit (b = true) := by cases a <;> cases b <;> simp [twice]
theorem bit_bne (a b : Bool) : bit ((a != b) = true) = bit (a = true) + bit (b = true) := bit_xor a b
theorem bit_band (a b : Bool) : bit ((a && b) = true) = bit (a = true) * bit (b = true) := by cases a <;> cases b <;> simp
theorem bit_one (x : Bit) : bit (x = 1) = x := by
  have : x = 0 ∨ x = 1 := by revert x; decide
  rcases this with rfl | rfl <;> simp
theorem bitAt_eq (x i : ℕ) : bitAt x i = bit (x.testBit i = true) := by
  rw [bitAt, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
theorem sum_filter (l : List ℕ) (p : ℕ → Bool) (g : ℕ → Bit) : ((l.filter p).map g).sum = (l.map fun i => bit (p i = true) * g i).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : p i <;> simp [List.filter_cons, h, ih]
/-- A sum in which one term at most is not zero. -/
theorem sum_single (a n i₀ : ℕ) (p : ℕ → Prop) (g : ℕ → Bit) (h : ∀ i, a ≤ i → i < a + n → (p i ↔ i = i₀)) :
    ((List.range' a n).map fun i => bit (p i) * g i).sum = if a ≤ i₀ ∧ i₀ < a + n then g i₀ else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih fun i h1 h2 => h i h1 (by omega)]
    have e := h (a + n) (by omega) (by omega)
    simp only [one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bit_congr e]
    by_cases c : a + n = i₀
    · rw [if_neg (by omega), if_pos (by omega), bit_pos c, c]; simp
    · rw [bit_neg c]
      split_ifs <;> first | omega | simp

/-! ## Calls that end -/
theorem Ends.ret {P : α → Prop} {a : α} (h : P a) : Ends total (ok a) P :=
  ⟨fun _ => (spec_ok _).2 h, fun r e => by rwa [← Result.ok_injective e]⟩
theorem Ends.mono {x : Result α} {P Q : α → Prop} (h : Ends total x P) (h' : ∀ a, P a → Q a) : Ends total x Q :=
  ⟨fun t => spec_mono (h.1 t) h', fun r e => h' r (h.2 r e)⟩
theorem Ends.bind {x : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop} (h : Ends total x P)
    (h' : ∀ a, P a → Ends total (f a) Q) : Ends total (x >>= f) Q :=
  ⟨fun t => spec_bind (h.1 t) fun a p => (h' a p).1 t, fun r e => by
    obtain ⟨a, e1, e2⟩ := bind_inv e
    exact (h' a (h.2 a e1)).2 r e2⟩
theorem Ends.of_runs {code : Result (α × C)} {f : α → β} {script : Result (β × C)} {P : β × C → Prop} (e : Runs code f script)
    (h : Ends total script P) : Ends total code fun r => P (f r.1, r.2) := by
  have e' : (code >>= fun r => ok (f r.1, r.2)) = script := e
  refine ⟨fun t => ?_, fun r er => h.2 _ (by rw [← e', er]; simp)⟩
  obtain ⟨y, ey, py⟩ := spec_imp_exists (h.1 t)
  obtain ⟨a, e1, e2⟩ := bind_inv (e'.trans ey)
  rw [e1, spec_ok, Result.ok_injective e2]
  exact py

/-! ## Triples -/
variable (holds : C → B → Bit → Prop)
def Le (c c' : C) : Prop := ∀ b x, holds c b x → holds c' b x
variable (total) (inv : C → Prop) in
/-- The script x from a state c of the invariant keeps it and all values, and gives a result that meets P. -/
def Tr (x : StateT C Result α) (c : C) (P : C → α → Prop) : Prop := inv c → Ends total (x c) fun r => inv r.2 ∧ Le holds c r.2 ∧ P r.2 r.1
def All (c : C) (l : List B) (v : List Bit) : Prop := List.Forall₂ (holds c) l v
def Pairs (c : C) (l : List (B × B)) (v : List (Bit × Bit)) : Prop := List.Forall₂ (fun a b => holds c a.1 b.1 ∧ holds c a.2 b.2) l v
def dot (v : List (Bit × Bit)) : Bit := (v.map fun a => a.1 * a.2).sum
variable (total) (inv : C → Prop) in
/-- The calls compute, on lists that are not empty and not too long. -/
structure Law (o : Ops (StateT C Result) B) : Prop where
  sum : ∀ c l v one, l ≠ [] → l.length ≤ 2 ^ 31 → All holds c l v →
    Tr total holds inv (o.sum l one) c fun c' r => holds c' r (v.sum + bit (one = true))
  keep : ∀ c p v x y, (p ≠ [] ∨ x.isSome) → p.length ≤ 2 ^ 31 → Pairs holds c p v → Option.Rel (holds c) x y →
    Tr total holds inv (o.keep p x) c fun c' r => holds c' r (dot v + y.getD 0)
/-- A value holds a bit, and so does a form. -/
def VH (c : C) : Value B → Bit → Prop
  | .Fixed b, x => x = bit (b = true)
  | .Bits w, x => holds c w x
def FH (c : C) (t : Form B) (x : Bit) : Prop :=
  ∃ v : Form Bit, v.value = x ∧ v.one = t.one ∧ Pairs holds c t.products v.products ∧ All holds c t.linear v.linear
def Small (t : Form B) (n : ℕ) : Prop := t.products.length ≤ n ∧ t.linear.length ≤ n
variable {holds}
theorem Le.refl (c : C) : Le holds c c := fun _ _ h => h
theorem Le.trans {a b c : C} (h : Le holds a b) (h' : Le holds b c) : Le holds a c := fun _ _ x => h' _ _ (h _ _ x)
theorem All.up {c c' : C} {l v} (h : All holds c l v) (e : Le holds c c') : All holds c' l v := h.imp fun _ _ x => e _ _ x
theorem Pairs.up {c c' : C} {l v} (h : Pairs holds c l v) (e : Le holds c c') : Pairs holds c' l v :=
  h.imp fun _ _ x => ⟨e _ _ x.1, e _ _ x.2⟩
theorem VH.up {c c' : C} {v x} (h : VH holds c v x) (e : Le holds c c') : VH holds c' v x := by
  cases v; exacts [h, e _ _ h]
theorem FH.up {c c' : C} {t x} (h : FH holds c t x) (e : Le holds c c') : FH holds c' t x :=
  let ⟨v, h1, h2, h3, h4⟩ := h; ⟨v, h1, h2, h3.up e, h4.up e⟩
theorem All.get [Inhabited B] {c : C} {l v} (h : All holds c l v) {i} (hi : i < v.length) : holds c l[i]! v[i]! := by
  have e := h.length_eq
  rw [getElem!_pos l i (by omega), getElem!_pos v i hi]
  exact List.forall₂_iff_get.1 h |>.2 i _ _
theorem All.map {c : C} (l : List ℕ) (f : ℕ → B) (g : ℕ → Bit) (h : ∀ i ∈ l, holds c (f i) (g i)) : All holds c (l.map f) (l.map g) := by
  unfold All; rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact h
theorem FH.zero (c : C) : FH holds c .zero 0 := ⟨.zero, by simp [Form.value, Form.zero], rfl, .nil, .nil⟩
theorem Small.zero : Small (.zero : Form B) 0 := ⟨le_rfl, le_rfl⟩
theorem Small.mono {t : Form B} {n k} (h : Small t n) (e : n ≤ k) : Small t k := ⟨h.1.trans e, h.2.trans e⟩
theorem Small.add {t : Form B} {n} (h : Small t n) (x) : Small (t.add x) (n + 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases x with ⟨a | a, b | b⟩ <;> simp only [Form.add] <;> (try split) <;> constructor <;> (try simp only [List.length_append, List.length_singleton]) <;> omega
theorem FH.add {c : C} {t x a b u v} (h : FH holds c t x) (ha : VH holds c a u) (hb : VH holds c b v) :
    FH holds c (t.add (a, b)) (x + u * v) := by
  obtain ⟨w, rfl, h2, h3, h4⟩ := h
  have lin (y : B) (z : Bit) (hy : holds c y z) (k : Bool) :
      FH holds c (if k then { t with linear := t.linear ++ [y] } else t) (w.value + bit (k = true) * z) := by
    cases k
    · exact ⟨w, by simp, h2, h3, h4⟩
    · exact ⟨{ w with linear := w.linear ++ [z] }, by simp [Form.value]; ring, h2, h3, List.rel_append h4 (.cons hy .nil)⟩
  rcases a with a | a <;> rcases b with b | b
  · obtain rfl : u = _ := ha
    obtain rfl : v = _ := hb
    exact ⟨{ w with one := t.one ^^ (a && b) }, by simp only [Form.value, bit_xor, bit_band, h2]; ring, rfl, h3, h4⟩
  · obtain rfl : u = _ := ha
    exact lin b v hb a
  · obtain rfl : v = _ := hb
    rw [mul_comm]; exact lin a u ha b
  · exact ⟨{ w with products := w.products ++ [(u, v)] }, by simp [Form.value]; ring, h2, List.rel_append h3 (.cons ⟨ha, hb⟩ .nil), h4⟩

namespace Tr
variable {inv : C → Prop} {x : StateT C Result α} {c : C} {P : C → α → Prop} {Q : C → β → Prop}
theorem ret {a : α} (h : P c a) : Tr total holds inv (pure a) c P := fun i => Ends.ret ⟨i, Le.refl c, h⟩
theorem mono {P' : C → α → Prop} (h : Tr total holds inv x c P) (h' : ∀ c' a, Le holds c c' → P c' a → P' c' a) :
    Tr total holds inv x c P' :=
  fun i => Ends.mono (h i) fun r p => ⟨p.1, p.2.1, h' _ _ p.2.1 p.2.2⟩
theorem bind {f : α → StateT C Result β} (h : Tr total holds inv x c P)
    (h' : ∀ c' a, Le holds c c' → P c' a → Tr total holds inv (f a) c' Q) : Tr total holds inv (x >>= f) c Q :=
  fun i => Ends.bind (h i) fun r p => Ends.mono (h' r.2 r.1 p.2.1 p.2.2 p.1) fun _ q => ⟨q.1, p.2.1.trans q.2.1, q.2.2⟩
theorem map {f : α → β} (h : Tr total holds inv x c fun c' a => Q c' (f a)) : Tr total holds inv (f <$> x) c Q :=
  fun i => Ends.bind (h i) fun _ p => Ends.ret p
/-- A fold over a range. I k holds before turn k. -/
theorem fold (f : α → ℕ → StateT C Result α) (I : ℕ → C → α → Prop) (n : ℕ) : ∀ (a : ℕ) (c : C) (t : α), I a c t →
    (∀ k c' s, a ≤ k → k < a + n → Le holds c c' → I k c' s → Tr total holds inv (f s k) c' (I (k + 1))) →
    Tr total holds inv ((List.range' a n).foldlM f t) c (I (a + n)) := by
  induction n with
  | zero => exact fun a c t h _ => ret h
  | succ n ih =>
    intro a c t h hs
    rw [List.range'_succ, List.foldlM_cons, show a + (n + 1) = a + 1 + n by omega]
    exact bind (hs a c t le_rfl (by omega) (Le.refl c) h) fun c' s e p =>
      ih (a + 1) c' s p fun k c'' s' h1 h2 e' => hs k c'' s' (by omega) (by omega) (e.trans e')
theorem mapM {ι : Type} (f : ι → StateT C Result α) (R : C → α → ι → Prop) (up : ∀ c c' a i, Le holds c c' → R c a i → R c' a i) :
    ∀ (l : List ι) (c : C), (∀ i ∈ l, ∀ c', Le holds c c' → Tr total holds inv (f i) c' fun c'' a => R c'' a i) →
    Tr total holds inv (l.mapM f) c fun c' r => List.Forall₂ (R c') r l
  | [], _, _ => ret .nil
  | i :: l, c, h => by
    rw [List.mapM_cons]
    refine bind (h i (by simp) c (Le.refl c)) fun c' a e p => ?_
    refine bind (mapM f R up l c' fun j hj c'' e' => h j (by simp [hj]) c'' (e.trans e')) fun c'' r e' q => ?_
    exact ret (.cons (up _ _ _ _ e' p) q)
end Tr

end Refine.Frazil.Tables.Proof
