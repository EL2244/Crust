import Refine.Frazil.Statement.Tables
/-! # Rounds of wires, and gates with a budget -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.Frazil.Tables
open frazil.tables (Value Table)

def most (l : List ℕ) : ℕ := l.foldr max 0
/-- A wire is read as the round after which it stands. -/
def depth : Ops Id ℕ := ⟨fun l _ => most l, fun p x => most ((p.flatMap fun a => [a.1, a.2]) ++ x.toList) + 1⟩
section
variable {C B : Type}
inductive ValueRel (R : B → ℕ → Prop) : Value B → Value ℕ → Prop
  | fixed a : ValueRel R (.Fixed a) (.Fixed a)
  | bits {b r} : R b r → ValueRel R (.Bits b) (.Bits r)
structure FormRel (R : B → ℕ → Prop) (t : Form B) (s : Form ℕ) : Prop where
  products : List.Forall₂ (fun a b => R a.1 b.1 ∧ R a.2 b.2) t.products s.products
  linear : List.Forall₂ R t.linear s.linear
  one : t.one = s.one
/-- The form has at most n products and 300 further terms. Named adds that it names a wire. -/
def Form.Small {B : Type} (n : ℕ) (t : Form B) : Prop := t.products.length ≤ n ∧ t.linear.length ≤ 300
def Form.Named {B : Type} (t : Form B) : Prop := t.products ≠ [] ∨ t.linear ≠ []
/-- St c n says that the state c has used up n at most, Ext that a state goes on from another, and R c b r that b is a wire of round r. A
sum costs U, and a kept place U for each product and 4 U more. -/
structure Steady (o : Ops (StateT C Result) B) (St : C → ℕ → Prop) (Ext : C → C → Prop) (R : C → B → ℕ → Prop) (U : ℕ) : Prop where
  refl : ∀ c, Ext c c
  trans : ∀ {a b c}, Ext a b → Ext b c → Ext a c
  mono : ∀ {c n m}, St c n → n ≤ m → St c m
  lasts : ∀ {c c' b r}, Ext c c' → R c b r → R c' b r
  sum : ∀ {c n l s} one, St c n → n + U < 2 ^ 31 → l ≠ [] → l.length ≤ 400 → List.Forall₂ (R c) l s →
    o.sum l one c ⦃ b c' => St c' (n + U) ∧ Ext c c' ∧ R c' b (depth.sum s one) ⦄
  keep : ∀ {c n p q x y}, St c n → n + (p.length + 4) * U < 2 ^ 31 → p ≠ [] ∨ x.isSome → List.Forall₂ (fun a b => R c a.1 b.1 ∧ R c a.2 b.2) p q →
    Option.Rel (R c) x y → o.keep p x c ⦃ b c' => St c' (n + (p.length + 4) * U) ∧ Ext c c' ∧ R c' b (depth.keep q y) ⦄
/-- The same for gates that keep a place only up to round D. -/
structure SteadyTo (D : ℕ) (o : Ops (StateT C Result) B) (St : C → ℕ → Prop) (Ext : C → C → Prop) (R : C → B → ℕ → Prop) (U : ℕ) : Prop where
  refl : ∀ c, Ext c c
  trans : ∀ {a b c}, Ext a b → Ext b c → Ext a c
  mono : ∀ {c n m}, St c n → n ≤ m → St c m
  lasts : ∀ {c c' b r}, Ext c c' → R c b r → R c' b r
  sum : ∀ {c n l s} one, St c n → n + U < 2 ^ 31 → l ≠ [] → l.length ≤ 400 → List.Forall₂ (R c) l s →
    o.sum l one c ⦃ b c' => St c' (n + U) ∧ Ext c c' ∧ R c' b (depth.sum s one) ⦄
  keep : ∀ {c n p q x y}, St c n → n + (p.length + 4) * U < 2 ^ 31 → p ≠ [] ∨ x.isSome → List.Forall₂ (fun a b => R c a.1 b.1 ∧ R c a.2 b.2) p q →
    Option.Rel (R c) x y → Id.run (depth.keep q y) ≤ D →
    o.keep p x c ⦃ b c' => St c' (n + (p.length + 4) * U) ∧ Ext c c' ∧ R c' b (depth.keep q y) ⦄
theorem Steady.to {o : Ops (StateT C Result) B} {St Ext R U} (h : Steady o St Ext R U) (D : ℕ) : SteadyTo D o St Ext R U :=
  ⟨h.refl, h.trans, h.mono, h.lasts, h.sum, fun a b c d e _ => h.keep a b c d e⟩
end
/-- All rounds in a list, a value or a form are r at most. -/
def Upto (r : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x ≤ r
def ValueUpto (r : ℕ) : Value ℕ → Prop | .Bits x => x ≤ r | .Fixed _ => True
def FormUpto (r : ℕ) (t : Form ℕ) : Prop := (∀ a ∈ t.products, a.1 ≤ r ∧ a.2 ≤ r) ∧ Upto r t.linear
/-- Some bit of a threshold is set, and each function differs between some cell and its alias, read on the normal forms. -/
def Lively (T : Table) (w : ℕ) (functions : List (ℕ → Bool)) : Prop :=
  (∃ b < T.bits.val, ∃ a < 2 ^ w, coeff (fun j => (threshold T j).testBit b) a = true) ∧
  ∀ φ ∈ functions, ∃ a < 2 ^ w, coeff (fun j => φ j ^^ φ (other T j)) a = true

end Refine.Frazil.Joined
