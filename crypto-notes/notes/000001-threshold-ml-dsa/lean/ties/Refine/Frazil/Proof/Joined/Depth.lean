import Refine.Frazil.Proof.Joined.Depth.Bounded
/-! # The circuits return on gates that return while a budget lasts, and their rounds do not depend on the gates -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.Frazil.Tables
open frazil.tables (Value Table)
private theorem left (a b : List ℕ) : Upto (most (a ++ b)) a := fun x hx => Depth.upto_most _ x (by simp [hx])
private theorem right (a b : List ℕ) : Upto (most (a ++ b)) b := fun x hx => Depth.upto_most _ x (by simp [hx])
variable {C B : Type} [Inhabited B] {o : Ops (StateT C Result) B} {St : C → ℕ → Prop} {Ext : C → C → Prop} {R : C → B → ℕ → Prop} {U : ℕ}
  (h : Steady o St Ext R U) {c : C} {n : ℕ} {index fair cell : List B} {i f x : List ℕ}
include h
theorem close_ok {t : Form B} {s : Form ℕ} {a : Option B} {b : Option ℕ} (hc : St c n) (hn : n + U < 2 ^ 31) (ht : FormRel (R c) t s)
    (ha : Option.Rel (R c) a b) (small : t.linear.length ≤ 300) (named : Form.Named t ∨ a.isSome) :
    close o t a c ⦃ y c' => St c' (n + U) ∧ Ext c c' ∧ y.1 = t.products ∧ (y.1 ≠ [] ∨ y.2.isSome) ∧ (close depth s b).1 = s.products ∧
      Option.Rel (R c') y.2 (close depth s b).2 ⦄ :=
  let l := (s.products.flatMap fun a => [a.1, a.2]) ++ s.linear ++ b.toList
  have u := Depth.upto_most l
  spec_mono (close_ok' (h.to 0) (r := most l) hc hn ht ha small named
    ⟨fun a ha => ⟨u _ (by simp [l]; exact .inl ⟨_, _, ha, .inl rfl⟩), u _ (by simp [l]; exact .inl ⟨_, _, ha, .inr rfl⟩)⟩, fun a ha => u _ (by simp [l, ha])⟩
    fun a ha => u _ (by simp [l, show b = some a from ha])) fun ⟨_, _⟩ p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩
theorem rows_ok (table : List ℕ) (hc : St c n) (hn : n + 700 * U < 2 ^ 31) (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f)
    (w : 1 ≤ index.length ∧ index.length ≤ 4) (t : 1 ≤ fair.length ∧ fair.length ≤ 64) :
    rows o table index fair c ⦃ y c' => St c' (n + 700 * U) ∧ Ext c c' ∧ List.Forall₂ (FormRel (R c')) y (rows depth table i f) ∧
      y.length = index.length + 1 ∧ ∀ t ∈ y, Form.Small 16 t ⦄ :=
  spec_mono (rows_ok' (h.to _) table hc hn hi hf w t (left i f) (right i f) le_rfl) fun ⟨_, _⟩ p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩
theorem alias_ok (T : Table) (functions : List (ℕ → Bool)) (hc : St c n)
    (hn : n + (5 * 2 ^ index.length + 1000 + 2 * functions.length) * U < 2 ^ 31) (hi : List.Forall₂ (R c) index i)
    (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val) :
    «alias» o T functions index fair c ⦃ y c' => St c' (n + (5 * 2 ^ index.length + 1000 + 2 * functions.length) * U) ∧ Ext c c' ∧
      List.Forall₂ (FormRel (R c')) y («alias» depth T functions i f) ∧ y.length = functions.length ∧ (∀ t ∈ y, Form.Small 1 t) ∧
      (Lively T index.length functions → ∀ t ∈ y, Form.Named t) ⦄ :=
  spec_mono (alias_ok' (h.to _) T functions hc hn hi hf fit t (left i f) (right i f) le_rfl)
    fun ⟨_, _⟩ p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩
/-- K holds of each wire that a kept place gives. -/
theorem verdicts_ok (T : Table) (k₀ : ℕ) (K : C → B → Prop) (lasts : ∀ {c c' b}, Ext c c' → K c b → K c' b)
    (kept : ∀ c p x b c', o.keep p x c = .ok (b, c') → (∃ n, St c n ∧ n + (p.length + 4) * U < 2 ^ 31) → p ≠ [] ∨ x.isSome →
      (∃ (q : List (ℕ × ℕ)) (y : Option ℕ), List.Forall₂ (fun a b => R c a.1 b.1 ∧ R c a.2 b.2) p q ∧ Option.Rel (R c) x y) → K c' b)
    (hc : St c n) (hn : n + 22000 * U < 2 ^ 31) (hx : List.Forall₂ (R c) cell x) (hi : List.Forall₂ (R c) index i)
    (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val) (e : cell.length = index.length)
    (hk : k₀ < 2 ^ index.length) :
    verdicts o T k₀ cell index fair c ⦃ y c' => St c' (n + 22000 * U) ∧ Ext c c' ∧ List.Forall₂ (R c') y (verdicts depth T k₀ x i f) ∧
      y.length = 2 ^ index.length ∧ ∀ b ∈ y, K c' b ⦄ :=
  spec_mono (verdicts_ok' (h.to _) T k₀ K lasts kept hc hn hx hi hf fit t e hk (left x (i ++ f))
    (fun a ha => right x (i ++ f) a (by simp [ha])) (fun a ha => right x (i ++ f) a (by simp [ha])) le_rfl)
    fun ⟨_, _⟩ p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩

end Refine.Frazil.Joined
