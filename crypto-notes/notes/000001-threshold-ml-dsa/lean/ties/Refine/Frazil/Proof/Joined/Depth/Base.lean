import Refine.Frazil.Proof.Joined.Depth.Defs
import Refine.Frazil.Proof.Tables.Pure.Base
/-! # Steps with a budget -/
noncomputable section
namespace Refine.Frazil.Joined.Depth
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables
open frazil.tables (Value Table)
variable {C B α β ι κ : Type}

abbrev Pairs (R : B → ℕ → Prop) (p : List (B × B)) (q : List (ℕ × ℕ)) : Prop := List.Forall₂ (fun a b => R a.1 b.1 ∧ R a.2 b.2) p q
/-- The laws of Steady in units of U, up to N units. -/
structure Law (o : Ops (StateT C Result) B) (S : C → ℕ → Prop) (Ext : C → C → Prop) (R : C → B → ℕ → Prop) (K : C → B → Prop) (N D : ℕ) : Prop where
  refl : ∀ c, Ext c c
  trans : ∀ {a b c}, Ext a b → Ext b c → Ext a c
  mono : ∀ {c n m}, S c n → n ≤ m → S c m
  lasts : ∀ {c c' b r}, Ext c c' → R c b r → R c' b r
  stays : ∀ {c c' b}, Ext c c' → K c b → K c' b
  sum : ∀ {c n l s} one, S c n → n + 1 ≤ N → l ≠ [] → l.length ≤ 400 → List.Forall₂ (R c) l s →
    o.sum l one c ⦃ b c' => S c' (n + 1) ∧ Ext c c' ∧ R c' b (depth.sum s one) ⦄
  keep : ∀ {c n p q x y}, S c n → n + (p.length + 4) ≤ N → p ≠ [] ∨ x.isSome → Pairs (R c) p q → Option.Rel (R c) x y → Id.run (depth.keep q y) ≤ D →
    o.keep p x c ⦃ b c' => S c' (n + (p.length + 4)) ∧ Ext c c' ∧ R c' b (depth.keep q y) ∧ K c' b ⦄
/-- x returns, has used up m at most, and its result meets P. -/
def Tr (S : C → ℕ → Prop) (Ext : C → C → Prop) (x : StateT C Result α) (c : C) (m : ℕ) (P : C → α → Prop) : Prop :=
  x c ⦃ r => S r.2 m ∧ Ext c r.2 ∧ P r.2 r.1 ⦄

variable {o : Ops (StateT C Result) B} {S : C → ℕ → Prop} {Ext : C → C → Prop} {R : C → B → ℕ → Prop} {K : C → B → Prop} {N D : ℕ}
theorem Tr.map {x : StateT C Result α} {c m} {f : α → β} {Q : C → β → Prop} (h : Tr S Ext x c m fun c' a => Q c' (f a)) :
    Tr S Ext (f <$> x) c m Q := spec_bind (m := x c) h fun _ p => .ret p
namespace Law
variable (L : Law o S Ext R K N D) {c c' : C} {m m' : ℕ} {x : StateT C Result α} {P : C → α → Prop} {Q : C → β → Prop}
include L
theorem ret {a : α} (s : S c m) (hm : m ≤ m') (h : P c a) : Tr S Ext (pure a) c m' P := .ret ⟨L.mono s hm, L.refl c, h⟩
theorem weak {P' : C → α → Prop} (h : Tr S Ext x c m P) (hm : m ≤ m') (h' : ∀ c' a, Ext c c' → P c' a → P' c' a) : Tr S Ext x c m' P' :=
  spec_mono h fun _ p => ⟨L.mono p.1 hm, p.2.1, h' _ _ p.2.1 p.2.2⟩
theorem bind {f : α → StateT C Result β} (h : Tr S Ext x c m P) (h' : ∀ c' a, S c' m → Ext c c' → P c' a → Tr S Ext (f a) c' m' Q) :
    Tr S Ext (x >>= f) c m' Q :=
  spec_bind (m := x c) h fun r p => spec_mono (h' r.2 r.1 p.1 p.2.1 p.2.2) fun _ q => ⟨q.1, L.trans p.2.1 q.2.1, q.2.2⟩
theorem all {l s} (e : Ext c c') (h : List.Forall₂ (R c) l s) : List.Forall₂ (R c') l s := h.imp fun _ _ => L.lasts e
theorem pairs {l s} (e : Ext c c') (h : Pairs (R c) l s) : Pairs (R c') l s := h.imp fun _ _ p => ⟨L.lasts e p.1, L.lasts e p.2⟩
theorem value {v w} (e : Ext c c') (h : ValueRel (R c) v w) : ValueRel (R c') v w := by
  cases h; exacts [.fixed _, .bits (L.lasts e ‹_›)]
theorem form {t s} (e : Ext c c') (h : FormRel (R c) t s) : FormRel (R c') t s := ⟨L.pairs e h.1, L.all e h.2, h.3⟩
theorem option {a b} (e : Ext c c') (h : Option.Rel (R c) a b) : Option.Rel (R c') a b := by
  cases h; exacts [.some (L.lasts e ‹_›), .none]
theorem sum_tr {l s} (one) (h : S c m) (hm : m + 1 ≤ N) (h0 : l ≠ []) (h1 : l.length ≤ 400) (hl : List.Forall₂ (R c) l s) :
    Tr S Ext (o.sum l one) c (m + 1) fun c' b => R c' b (depth.sum s one) := spec_mono (L.sum one h hm h0 h1 hl) fun ⟨_, _⟩ p => p
theorem keep_tr {p q a b} (h : S c m) (hm : m + (p.length + 4) ≤ N) (h0 : p ≠ [] ∨ a.isSome) (hp : Pairs (R c) p q) (ha : Option.Rel (R c) a b)
    (hd : Id.run (depth.keep q b) ≤ D) : Tr S Ext (o.keep p a) c (m + (p.length + 4)) fun c' y => R c' y (depth.keep q b) ∧ K c' y :=
  spec_mono (L.keep h hm h0 hp ha hd) fun ⟨_, _⟩ p => p
/-- A fold over a range, at the cost k for each turn. I i holds before turn i. -/
theorem fold (f : α → ℕ → StateT C Result α) (g : β → ℕ → Id β) (I : ℕ → C → α → β → Prop) (k n : ℕ) : ∀ (a : ℕ) (c : C) (m : ℕ) (s : α) (t : β),
    S c m → m + n * k ≤ N → I a c s t → (∀ i c' m' s t, a ≤ i → i < a + n → Ext c c' → S c' m' → m' + k ≤ N → I i c' s t →
      Tr S Ext (f s i) c' (m' + k) fun c'' s' => I (i + 1) c'' s' (g t i)) →
    Tr S Ext ((List.range' a n).foldlM f s) c (m + n * k) fun c' s' => I (a + n) c' s' ((List.range' a n).foldlM g t) := by
  induction n with
  | zero => exact fun a c m s t h _ i _ => L.ret h (by omega) i
  | succ n ih =>
    intro a c m s t h hm i hs
    rw [List.range'_succ, List.foldlM_cons, List.foldlM_cons, show a + (n + 1) = a + 1 + n by omega, show m + (n + 1) * k = m + k + n * k by ring]
    rw [show m + (n + 1) * k = m + k + n * k by ring] at hm
    exact L.bind (hs a c m s t le_rfl (by omega) (L.refl c) h (by omega) i) fun c' s' u e p =>
      ih (a + 1) c' _ s' _ u hm p fun j c'' m' s t h1 h2 e' => hs j c'' m' s t (by omega) (by omega) (L.trans e e')
/-- A map over related lists. -/
theorem mapM (f : ι → StateT C Result α) (g : κ → Id β) (A : C → ι → κ → Prop) (Z : C → α → β → Prop) (k : ℕ)
    (upA : ∀ {c c' a b}, Ext c c' → A c a b → A c' a b) (upZ : ∀ {c c' a b}, Ext c c' → Z c a b → Z c' a b)
    (hs : ∀ c m a b, S c m → m + k ≤ N → A c a b → Tr S Ext (f a) c (m + k) fun c' y => Z c' y (g b)) :
    ∀ (l : List ι) (l' : List κ) (c : C) (m : ℕ), S c m → m + l.length * k ≤ N → List.Forall₂ (A c) l l' →
    Tr S Ext (l.mapM f) c (m + l.length * k) fun c' r => List.Forall₂ (Z c') r (l'.mapM g)
  | _, _, _, _, h, _, .nil => L.ret h (by omega) .nil
  | a :: l, b :: l', c, m, h, hm, .cons p q => by
    rw [List.mapM_cons, List.mapM_cons, List.length_cons, show m + (l.length + 1) * k = m + k + l.length * k by ring]
    rw [List.length_cons, show m + (l.length + 1) * k = m + k + l.length * k by ring] at hm
    refine L.bind (hs c m a b h (by omega) p) fun c' y u e z => ?_
    refine L.bind (mapM f g A Z k upA upZ hs l l' c' _ u hm (q.imp fun _ _ => upA e)) fun c'' r u' e' z' => ?_
    exact L.ret u' le_rfl (.cons (upZ e' z) z')
/-- A map over one list. -/
theorem each (f : ι → StateT C Result α) (g : ι → Id β) (Z : C → ι → α → β → Prop) (k : ℕ) (l : List ι) (h : S c m) (hm : m + l.length * k ≤ N)
    (upZ : ∀ {c c' i a b}, Ext c c' → Z c i a b → Z c' i a b)
    (hs : ∀ a ∈ l, ∀ c' m, Ext c c' → S c' m → m + k ≤ N → Tr S Ext (f a) c' (m + k) fun c'' y => Z c'' a y (g a)) :
    Tr S Ext (l.mapM f) c (m + l.length * k) fun c' r => List.Forall₂ (fun y z => ∃ a ∈ l, Z c' a y z) r (l.mapM g) ∧
      List.Forall₂ (fun y a => ∃ z, Z c' a y z) r l := by
  induction l generalizing c m with
  | nil => exact L.ret h (by omega) ⟨.nil, .nil⟩
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, List.length_cons, show m + (l.length + 1) * k = m + k + l.length * k by ring]
    rw [List.length_cons, show m + (l.length + 1) * k = m + k + l.length * k by ring] at hm
    refine L.bind (hs a (by simp) c m (L.refl c) h (by omega)) fun c' y u e z => ?_
    refine L.bind (ih u hm fun b hb c'' m e' => hs b (by simp [hb]) c'' m (L.trans e e')) fun c'' r u' e' z' => ?_
    exact L.ret u' le_rfl ⟨.cons ⟨a, by simp, upZ e' z⟩ (z'.1.imp fun _ _ ⟨b, hb, w⟩ => ⟨b, by simp [hb], w⟩), .cons ⟨_, upZ e' z⟩ z'.2⟩
end Law

/-! ## Lists and forms -/
section
variable {R : B → ℕ → Prop}
theorem get_rel [Inhabited B] {l s} (h : List.Forall₂ R l s) {i} (hi : i < l.length) : R l[i]! s[i]! := by
  have e := h.length_eq
  rw [getElem!_pos l i hi, getElem!_pos s i (e ▸ hi)]
  exact (List.forall₂_iff_get.1 h).2 i hi (e ▸ hi)
theorem map_rel {α β : Type} {Z : α → β → Prop} (l : List ι) (f : ι → α) (g : ι → β) (h : ∀ i ∈ l, Z (f i) (g i)) :
    List.Forall₂ Z (l.map f) (l.map g) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact h
theorem snoc_rel {α β : Type} {Z : α → β → Prop} {l s a b} (h : List.Forall₂ Z l s) (p : Z a b) : List.Forall₂ Z (l ++ [a]) (s ++ [b]) :=
  List.rel_append h (.cons p .nil)
theorem empty_rel {α β : Type} {Z : α → β → Prop} {l s} (h : List.Forall₂ Z l s) : s.isEmpty = l.isEmpty := by cases h <;> rfl
theorem zero_rel : FormRel R .zero .zero := ⟨.nil, .nil, rfl⟩
theorem add_rel {t s a a' b b'} (h : FormRel R t s) (ha : ValueRel R a a') (hb : ValueRel R b b') : FormRel R (t.add (a, b)) (s.add (a', b')) := by
  cases ha <;> cases hb <;> simp only [Form.add]
  · exact ⟨h.1, h.2, by rw [h.3]⟩
  · split; exacts [⟨h.1, snoc_rel h.2 ‹_›, h.3⟩, h]
  · split; exacts [⟨h.1, snoc_rel h.2 ‹_›, h.3⟩, h]
  · exact ⟨snoc_rel h.1 ⟨‹_›, ‹_›⟩, h.2, h.3⟩
/-- At most n products and n further terms. -/
def Few (t : Form B) (n : ℕ) : Prop := t.products.length ≤ n ∧ t.linear.length ≤ n
theorem Few.add {t : Form B} {n} (h : Few t n) (x) : Few (t.add x) (n + 1) := by
  obtain ⟨a, b⟩ := h
  obtain ⟨_ | _, _ | _⟩ := x <;> simp only [Form.add] <;> (try split) <;> simp [Few] <;> omega
theorem few_zero : Few (.zero : Form B) 0 := ⟨le_rfl, le_rfl⟩
theorem named_add {t : Form B} (h : Form.Named t) (x) : Form.Named (t.add x) := by
  obtain ⟨_ | _, _ | _⟩ := x <;> simp only [Form.add] <;> (try split) <;> rcases h with h | h <;> simp [Form.Named, h]
theorem named_new (t : Form B) (b : B) {v : Value B} (h : v ≠ .Fixed false) : Form.Named (t.add (.Bits b, v)) := by
  cases v with
  | Fixed a => cases a <;> simp_all [Form.add, Form.Named]
  | Bits y => simp [Form.add, Form.Named]
theorem getD_rel {l s} (h : List.Forall₂ (ValueRel R) l s) (i : ℕ) : ValueRel R (l.getD i (.Fixed false)) (s.getD i (.Fixed false)) := by
  induction h generalizing i with
  | nil => exact .fixed _
  | cons p _ ih => cases i; exacts [p, ih _]
end

/-! ## Bounds on rounds -/
section
variable {r r' : ℕ}
theorem most_upto {l : List ℕ} (h : Upto r l) : most l ≤ r := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem upto_most (l : List ℕ) : Upto (most l) l := by
  induction l with
  | nil => simp [Upto]
  | cons a l ih => exact List.forall_mem_cons.2 ⟨le_max_left .., fun x hx => (ih x hx).trans (le_max_right ..)⟩
theorem upto_mono {l} (h : Upto r l) (e : r ≤ r') : Upto r' l := fun x hx => (h x hx).trans e
theorem upto_get {l : List ℕ} (h : Upto r l) (i : ℕ) : l[i]! ≤ r := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact Nat.zero_le _
theorem upto_snoc {l a} (h : Upto r l) (e : a ≤ r) : Upto r (l ++ [a]) := by
  intro x hx; rcases List.mem_append.1 hx with hx | hx
  exacts [h x hx, List.mem_singleton.1 hx ▸ e]
theorem upto_two {a b} (ha : a ≤ r) (hb : b ≤ r) : Upto r [a, b] := by simp [Upto, ha, hb]
theorem upto_map (l : List ι) (f : ι → ℕ) (h : ∀ i, f i ≤ r) : Upto r (l.map f) := fun x hx => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact h i
theorem keep_upto {q : List (ℕ × ℕ)} {y : Option ℕ} (h : ∀ a ∈ q, a.1 ≤ r ∧ a.2 ≤ r) (h' : ∀ a ∈ y, a ≤ r) : Id.run (depth.keep q y) ≤ r + 1 := by
  refine Nat.succ_le_succ (most_upto fun x hx => ?_)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨a, ha, e⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl | rfl
    exacts [(h a ha).1, (h a ha).2]
  · exact h' x (by simpa using hx)
theorem pair_upto {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) : Id.run (depth.keep [(a, b)] none) ≤ r + 1 := keep_upto (by simp [ha, hb]) (by simp)
theorem value_mono {v} (h : ValueUpto r v) (e : r ≤ r') : ValueUpto r' v := by cases v; exacts [trivial, Nat.le_trans h e]
theorem form_mono {t} (h : FormUpto r t) (e : r ≤ r') : FormUpto r' t :=
  ⟨fun a ha => ⟨(h.1 a ha).1.trans e, (h.1 a ha).2.trans e⟩, upto_mono h.2 e⟩
theorem zero_upto : FormUpto r .zero := ⟨by simp [Form.zero], by simp [Form.zero, Upto]⟩
theorem add_upto {t a b} (h : FormUpto r t) (ha : ValueUpto r a) (hb : ValueUpto r b) : FormUpto r (t.add (a, b)) := by
  cases a <;> cases b <;> simp only [Form.add]
  · exact h
  · split; exacts [⟨h.1, upto_snoc h.2 hb⟩, h]
  · split; exacts [⟨h.1, upto_snoc h.2 ha⟩, h]
  · exact ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) fun e => List.mem_singleton.1 e ▸ ⟨ha, hb⟩, h.2⟩
theorem getD_upto {l : List (Value ℕ)} (h : ∀ v ∈ l, ValueUpto r v) (i : ℕ) : ValueUpto r (l.getD i (.Fixed false)) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => trivial
  | some v => exact h v (List.mem_of_getElem? e)
theorem right_of {α β : Type} {Z : α → β → Prop} {P : β → Prop} {l s} (h : List.Forall₂ Z l s) (e : ∀ a b, Z a b → P b) : ∀ b ∈ s, P b := by
  induction h with
  | nil => simp
  | cons p _ ih => exact List.forall_mem_cons.2 ⟨e _ _ p, ih⟩
theorem left_of {α β : Type} {Z : α → β → Prop} {P : α → Prop} {l s} (h : List.Forall₂ Z l s) (e : ∀ a b, Z a b → P a) : ∀ a ∈ l, P a := by
  induction h with
  | nil => simp
  | cons p _ ih => exact List.forall_mem_cons.2 ⟨e _ _ p, ih⟩
/-- The depth of product number a. -/
def level (a : ℕ) : ℕ := Nat.clog 2 (factors a).length
theorem level_facts : ∀ a < 128, level a ≤ 3 ∧ (a ≠ 0 → (factors a).length ≠ 1 → level (Proof.low a) < level a ∧ level (Proof.high a) < level a) := by
  decide +kernel
end

end Refine.Frazil.Joined.Depth
