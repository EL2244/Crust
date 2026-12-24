import Refine.Frazil.Proof.Joined.Depth.Scripts
/-! # The circuits on gates that keep places up to a round -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.Frazil.Tables
open frazil.tables (Value Table)
variable {C B : Type} [Inhabited B] {o : Ops (StateT C Result) B} {St : C → ℕ → Prop} {Ext : C → C → Prop} {R : C → B → ℕ → Prop} {U D r : ℕ}
  (h : SteadyTo D o St Ext R U) {c : C} {n : ℕ} {index fair cell : List B} {i f x : List ℕ}
include h
omit [Inhabited B] in
theorem law_with (n N : ℕ) (hn : n + N * U < 2 ^ 31) (K : C → B → Prop) (lasts : ∀ {c c' b}, Ext c c' → K c b → K c' b)
    (kept : ∀ c p x b c', o.keep p x c = .ok (b, c') → (∃ n, St c n ∧ n + (p.length + 4) * U < 2 ^ 31) → p ≠ [] ∨ x.isSome →
      (∃ (q : List (ℕ × ℕ)) (y : Option ℕ), List.Forall₂ (fun a b => R c a.1 b.1 ∧ R c a.2 b.2) p q ∧ Option.Rel (R c) x y) → K c' b) :
    Depth.Law o (fun c k => St c (n + k * U)) Ext R K N D := by
  have room {a b : ℕ} (e : a + b ≤ N) : n + a * U + b * U < 2 ^ 31 := by
    have := Nat.mul_le_mul_right U e
    rw [Nat.add_mul] at this; omega
  refine ⟨h.refl, h.trans, fun s e => h.mono s (by have := Nat.mul_le_mul_right U e; omega), h.lasts, lasts, fun one s e a b d => ?_,
    fun {c k p q x y} s e a b d z => ?_⟩
  · exact spec_mono (h.sum one s (by simpa using room e) a b d) fun ⟨_, _⟩ r => ⟨by rw [Nat.add_mul, one_mul, ← add_assoc]; exact r.1, r.2⟩
  · obtain ⟨⟨w, c'⟩, e', r⟩ := spec_imp_exists (h.keep s (room e) a b d z)
    rw [e']
    exact .ret ⟨by rw [Nat.add_mul, ← add_assoc]; exact r.1, r.2.1, r.2.2, kept c p x w c' e' ⟨_, s, room e⟩ a ⟨q, y, b, d⟩⟩
omit [Inhabited B] in
theorem law (n N : ℕ) (hn : n + N * U < 2 ^ 31) : Depth.Law o (fun c k => St c (n + k * U)) Ext R (fun _ _ => True) N D :=
  law_with h n N hn _ (fun _ _ => trivial) fun _ _ _ _ _ _ _ _ _ => trivial
theorem close_ok' {t : Form B} {s : Form ℕ} {a : Option B} {b : Option ℕ} (hc : St c n) (hn : n + U < 2 ^ 31) (ht : FormRel (R c) t s)
    (ha : Option.Rel (R c) a b) (small : t.linear.length ≤ 300) (named : Form.Named t ∨ a.isSome) (ub : FormUpto r s) (ub' : ∀ x ∈ b, x ≤ r) :
    close o t a c ⦃ y c' => St c' (n + U) ∧ Ext c c' ∧ y.1 = t.products ∧ (y.1 ≠ [] ∨ y.2.isSome) ∧ (close depth s b).1 = s.products ∧
      Option.Rel (R c') y.2 (close depth s b).2 ∧ ∀ x ∈ (close depth s b).2, x ≤ r ⦄ :=
  spec_mono (Depth.close_tr (law h n 1 (by simpa using hn)) (m := 0) (by simpa using hc) le_rfl ht ha small named ub ub')
    fun ⟨_, _⟩ p => ⟨by simpa using p.1, p.2⟩
theorem rows_ok' (table : List ℕ) (hc : St c n) (hn : n + 700 * U < 2 ^ 31) (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f)
    (w : 1 ≤ index.length ∧ index.length ≤ 4) (t : 1 ≤ fair.length ∧ fair.length ≤ 64) (ub : Upto r i) (ub' : Upto r f) (hd : r + 63 ≤ D) :
    rows o table index fair c ⦃ y c' => St c' (n + 700 * U) ∧ Ext c c' ∧ List.Forall₂ (FormRel (R c')) y (rows depth table i f) ∧
      y.length = index.length + 1 ∧ (∀ t ∈ y, Form.Small 16 t) ∧ ∀ s ∈ Id.run (rows depth table i f), FormUpto (r + 63) s ⦄ :=
  spec_mono (Depth.rows_tr (law h n 700 hn) (m := 0) (by simpa using hc) table le_rfl hi hf w t ub ub' hd)
    fun ⟨_, _⟩ p => ⟨by simpa using p.1, p.2⟩
theorem alias_ok' (T : Table) (functions : List (ℕ → Bool)) (hc : St c n)
    (hn : n + (5 * 2 ^ index.length + 1000 + 2 * functions.length) * U < 2 ^ 31) (hi : List.Forall₂ (R c) index i)
    (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val) (ub : Upto r i) (ub' : Upto r f) (hd : r + 67 ≤ D) :
    «alias» o T functions index fair c ⦃ y c' => St c' (n + (5 * 2 ^ index.length + 1000 + 2 * functions.length) * U) ∧ Ext c c' ∧
      List.Forall₂ (FormRel (R c')) y («alias» depth T functions i f) ∧ y.length = functions.length ∧ (∀ t ∈ y, Form.Small 1 t) ∧
      (Lively T index.length functions → ∀ t ∈ y, Form.Named t) ∧ ∀ s ∈ Id.run («alias» depth T functions i f), FormUpto (r + 67) s ⦄ :=
  spec_mono (Depth.alias_tr (law h n _ hn) (m := 0) (by simpa using hc) T functions (by omega) hi hf fit t ub ub' hd)
    fun ⟨_, _⟩ p => ⟨by simpa using p.1, p.2⟩
/-- K holds of each wire that a kept place gives. -/
theorem verdicts_ok' (T : Table) (k₀ : ℕ) (K : C → B → Prop) (lasts : ∀ {c c' b}, Ext c c' → K c b → K c' b)
    (kept : ∀ c p x b c', o.keep p x c = .ok (b, c') → (∃ n, St c n ∧ n + (p.length + 4) * U < 2 ^ 31) → p ≠ [] ∨ x.isSome →
      (∃ (q : List (ℕ × ℕ)) (y : Option ℕ), List.Forall₂ (fun a b => R c a.1 b.1 ∧ R c a.2 b.2) p q ∧ Option.Rel (R c) x y) → K c' b)
    (hc : St c n) (hn : n + 22000 * U < 2 ^ 31) (hx : List.Forall₂ (R c) cell x) (hi : List.Forall₂ (R c) index i)
    (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val) (e : cell.length = index.length)
    (hk : k₀ < 2 ^ index.length) (ux : Upto r x) (ub : Upto r i) (ub' : Upto r f) (hd : r + 69 ≤ D) :
    verdicts o T k₀ cell index fair c ⦃ y c' => St c' (n + 22000 * U) ∧ Ext c c' ∧ List.Forall₂ (R c') y (verdicts depth T k₀ x i f) ∧
      y.length = 2 ^ index.length ∧ (∀ b ∈ y, K c' b) ∧ Upto (r + 69) (verdicts depth T k₀ x i f) ⦄ :=
  spec_mono (Depth.verdicts_tr (law_with h n 22000 hn K lasts kept) (m := 0) (by simpa using hc) T k₀ le_rfl hx hi hf fit t e hk ux ub ub' hd)
    fun ⟨_, _⟩ p => ⟨by simpa using p.1, p.2⟩

end Refine.Frazil.Joined
