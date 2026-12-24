import Glaze.Game.Proof.Argument.Tidy
import Common.Tools.Prog
/-! # Runs from a table, and paths in trees -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β δ : Type} {F F' : Table₃ Γ}

/-! ## Runs and calls -/
@[simp] theorem runs_pure (a b : α) : Runs F (pure a : Code₃ Γ α) b ↔ b = a := Iff.rfl
@[simp] theorem runs_bind (p : Code₃ Γ α) (f : α → Code₃ Γ β) (b : β) : Runs F (p >>= f) b ↔ ∃ a, Runs F p a ∧ Runs F (f a) b := by
  induction p with
  | ret a => simp [Runs, Prog.ret_seq]
  | draw p k ih =>
    simp only [Prog.draw_seq, Runs, ih]
    exact ⟨fun ⟨x, h, a, u, v⟩ => ⟨a, ⟨x, h, u⟩, v⟩, fun ⟨a, ⟨x, h, u⟩, v⟩ => ⟨x, h, a, u, v⟩⟩
  | ask z k ih =>
    simp only [Prog.ask_seq, Runs, ih]
    exact ⟨fun ⟨x, h, a, u, v⟩ => ⟨a, ⟨x, h, u⟩, v⟩, fun ⟨a, ⟨x, h, u⟩, v⟩ => ⟨x, h, a, u, v⟩⟩
@[simp] theorem runs_map (f : α → β) (p : Code₃ Γ α) (b : β) : Runs F (f <$> p) b ↔ ∃ a, Runs F p a ∧ b = f a := by
  rw [← bind_pure_comp, runs_bind]; rfl
@[simp] theorem runs_ora (z : Ora₃ Γ) (v : z.Ans) : Runs (α := no_index z.Ans) F (ora₃ z) v ↔ F z = some v :=
  ⟨fun ⟨_, h, e⟩ => (show v = _ from e) ▸ h, fun h => ⟨v, h, rfl⟩⟩
@[simp] theorem runs_sample (p : PMF α) (a : α) : Runs F (sample p) a ↔ a ∈ p.support :=
  ⟨fun ⟨_, h, e⟩ => (show a = _ from e) ▸ h, fun h => ⟨a, h, rfl⟩⟩
@[simp] theorem runs_each {n : ℕ} (f : Fin n → Code₃ Γ α) (v : Fin n → α) : Runs F (each n f) v ↔ ∀ i, Runs F (f i) (v i) := by
  induction n with
  | zero => simpa [each_zero] using Subsingleton.elim _ _
  | succ n ih =>
    simp only [each_succ, runs_bind, runs_pure, ih, Fin.forall_fin_succ]
    refine ⟨?_, fun h => ⟨v 0, h.1, fun i => v i.succ, h.2, (Fin.cons_self_tail v).symm⟩⟩
    rintro ⟨a, h, w, h', rfl⟩; exact ⟨h, h'⟩
theorem Runs.mono (h : ∀ z v, F z = some v → F' z = some v) {p : Code₃ Γ α} {a : α} (r : Runs F p a) : Runs F' p a := by
  induction p with
  | ret a => exact r
  | draw p k ih => exact r.imp fun x r => ⟨r.1, ih x r.2⟩
  | ask z k ih => exact r.imp fun x r => ⟨h _ _ r.1, ih x r.2⟩
variable {y : Ora₃ Γ}
@[simp] theorem asks_pure (a : α) : Asks F y (pure a : Code₃ Γ α) ↔ False := Iff.rfl
@[simp] theorem asks_bind (p : Code₃ Γ α) (f : α → Code₃ Γ β) : Asks F y (p >>= f) ↔ Asks F y p ∨ ∃ a, Runs F p a ∧ Asks F y (f a) := by
  induction p with
  | ret a => simp [Runs, Asks, Prog.ret_seq]
  | draw p k ih =>
    simp only [Prog.draw_seq, Runs, Asks, ih]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, h, u | ⟨a, u, v⟩⟩; exacts [.inl ⟨x, h, u⟩, .inr ⟨a, ⟨x, h, u⟩, v⟩]
    · rintro (⟨x, h, u⟩ | ⟨a, ⟨x, h, u⟩, v⟩); exacts [⟨x, h, .inl u⟩, ⟨x, h, .inr ⟨a, u, v⟩⟩]
  | ask z k ih =>
    simp only [Prog.ask_seq, Runs, Asks, ih]
    refine ⟨?_, ?_⟩
    · rintro (e | ⟨x, h, u | ⟨a, u, v⟩⟩); exacts [.inl (.inl e), .inl (.inr ⟨x, h, u⟩), .inr ⟨a, ⟨x, h, u⟩, v⟩]
    · rintro ((e | ⟨x, h, u⟩) | ⟨a, ⟨x, h, u⟩, v⟩); exacts [.inl e, .inr ⟨x, h, .inl u⟩, .inr ⟨x, h, .inr ⟨a, u, v⟩⟩]
@[simp] theorem asks_map (f : α → β) (p : Code₃ Γ α) : Asks F y (f <$> p) ↔ Asks F y p := by
  rw [← bind_pure_comp, asks_bind]; simp
@[simp] theorem asks_ora (z : Ora₃ Γ) : Asks (α := no_index z.Ans) F y (ora₃ z) ↔ z = y := ⟨fun h => h.elim id fun ⟨_, _, e⟩ => e.elim, .inl⟩
@[simp] theorem asks_sample (p : PMF α) : Asks F y (sample p) ↔ False := ⟨fun ⟨_, _, e⟩ => e, False.elim⟩
theorem asks_each {n : ℕ} {f : Fin n → Code₃ Γ α} (h : Asks F y (each n f)) : ∃ i, Asks F y (f i) := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    simp only [each_succ, asks_bind, asks_pure, and_false, exists_false, or_false] at h
    obtain h | ⟨_, _, h⟩ := h
    exacts [⟨0, h⟩, (ih h).elim fun i h => ⟨i.succ, h⟩]
theorem Asks.mono (h : ∀ z v, F z = some v → F' z = some v) {p : Code₃ Γ α} (r : Asks F y p) : Asks F' y p := by
  induction p with
  | ret a => exact r
  | draw p k ih => exact r.imp fun x r => ⟨r.1, ih x r.2⟩
  | ask z k ih => exact r.imp_right fun r => r.imp fun x r => ⟨h _ _ r.1, ih x r.2⟩

/-! ## Choices -/
theorem anyOf_spec {P : α → Prop} {a : α} (h : anyOf P = some a) : P a := by
  unfold anyOf at h; split at h
  · next e => exact Option.some.inj h ▸ e.choose_spec
  · cases h
theorem anyOf_none {P : α → Prop} : anyOf P = none ↔ ∀ a, ¬ P a := by unfold anyOf; split <;> simp_all
theorem anyOf_some {P : α → Prop} {a : α} (h : P a) : ∃ a', anyOf P = some a' :=
  Option.ne_none_iff_exists'.1 fun e => anyOf_none.1 e a h
theorem anyOf_eq {P : α → Prop} {a : α} (h : P a) (one : ∀ a', P a' → a' = a) : anyOf P = some a :=
  (anyOf_some h).elim fun a' e => one a' (anyOf_spec e) ▸ e

/-! ## Paths -/
section
variable {E E' : δ → δ → δ → Prop} {d p : ℕ} {x x' z : δ}
/-- Each value has one pair of children at most. -/
def Single (E : δ → δ → δ → Prop) : Prop := ∀ l r l' r' z, E l r z → E l' r' z → l = l' ∧ r = r'
theorem Leads.lt (h : Leads E d p x z) : p < 2 ^ d := by
  induction d generalizing p z with
  | zero => have := h.1; omega
  | succ d ih =>
    obtain ⟨l, r, -, h⟩ := h
    split at h
    · omega
    · have := ih h; omega
theorem Leads.mono (e : ∀ l r z, E l r z → E' l r z) (h : Leads E d p x z) : Leads E' d p x z := by
  induction d generalizing p z with
  | zero => exact h
  | succ d ih =>
    obtain ⟨l, r, a, h⟩ := h
    refine ⟨l, r, e _ _ _ a, ?_⟩
    split at h <;> simp only [*, if_true, if_false] <;> exact ih h
theorem Leads.walk (one : Single E) (h : Leads E d p x z) :
    HashTree.walk (fun x => anyOf fun u : δ × δ => E u.1 u.2 x) d p z = some x := by
  induction d generalizing p z with
  | zero => exact congrArg some h.2.symm
  | succ d ih =>
    obtain ⟨l, r, a, h⟩ := h
    have e : (anyOf fun u : δ × δ => E u.1 u.2 z) = some (l, r) := anyOf_eq a fun u b => Prod.ext_iff.2 (one _ _ _ _ _ b a)
    simp only [HashTree.walk, e, Option.bind_eq_bind, Option.bind_some]
    split at h <;> simp only [*, if_true, if_false] <;> exact ih h
theorem Leads.start (one : Single E) (h : Leads E d p x z) (h' : Leads E d p x' z) : x = x' :=
  Option.some.inj ((h.walk one).symm.trans (h'.walk one))
/-- A walk down that ends gives a path. -/
theorem leads_of_walk (lt : p < 2 ^ d) (h : HashTree.walk (fun x => anyOf fun u : δ × δ => E u.1 u.2 x) d p z = some x) : Leads E d p x z := by
  induction d generalizing p z with
  | zero => exact ⟨by omega, (Option.some.inj h).symm⟩
  | succ d ih =>
    simp only [HashTree.walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, e, h⟩ := h
    refine ⟨u.1, u.2, anyOf_spec (P := fun u : δ × δ => E u.1 u.2 z) e, ?_⟩
    split at h <;> simp only [*, if_true, if_false] <;> exact ih (by omega) h
variable {node : δ → δ → Code₃ Γ δ}
theorem leads_of_climb {s : List δ} (h : Runs F (HashTree.climb node d p x s) (some z)) : Leads (fun l r z => Runs F (node l r) z) d p x z := by
  induction d generalizing p z s with
  | zero =>
    simp only [HashTree.climb, runs_pure] at h
    split at h
    · next e => exact ⟨e.1, (Option.some.inj h).symm⟩
    · cases h
  | succ d ih =>
    obtain _ | ⟨a, s⟩ := s
    · cases h
    simp only [HashTree.climb, runs_bind] at h
    obtain ⟨_ | u, h, h'⟩ := h
    · cases h'
    simp only [Option.elim_some, runs_map, Option.some.injEq, exists_eq_right'] at h'
    by_cases c : p < 2 ^ d <;> simp only [c, if_true, if_false] at h h'
    · exact ⟨u, a, h', by simpa only [c, if_true] using ih h⟩
    · exact ⟨a, u, h', by simpa only [c, if_false] using ih h⟩
theorem leads_of_grow {x : ℕ → δ} {τ : HashTree δ} (h : Runs F (HashTree.grow node d x) τ) (lt : p < 2 ^ d) :
    Leads (fun l r z => Runs F (node l r) z) d p (x p) τ.top := by
  induction d generalizing p x τ with
  | zero => obtain rfl : p = 0 := by omega
            obtain rfl : τ = .leaf (x 0) := h
            exact ⟨rfl, rfl⟩
  | succ d ih =>
    simp only [HashTree.grow, runs_bind, runs_pure] at h
    obtain ⟨l, hl, r, hr, u, hu, rfl⟩ := h
    refine ⟨l.top, r.top, hu, ?_⟩
    split
    · next c => exact ih hl c
    · have := ih (p := p - 2 ^ d) hr (by omega)
      rwa [show 2 ^ d + (p - 2 ^ d) = p by omega] at this
theorem asks_climb {s : List δ} (h : Asks F y (HashTree.climb node d p x s)) : ∃ l r, Asks F y (node l r) := by
  induction d generalizing p s with
  | zero => exact h.elim
  | succ d ih =>
    obtain _ | ⟨a, s⟩ := s
    · exact h.elim
    simp only [HashTree.climb, asks_bind] at h
    obtain h | ⟨_ | u, -, h⟩ := h
    · exact ih h
    · exact h.elim
    simp only [Option.elim_some, asks_map] at h
    split at h <;> exact ⟨_, _, h⟩
theorem asks_grow {x : ℕ → δ} (h : Asks F y (HashTree.grow node d x)) : ∃ l r, Asks F y (node l r) := by
  induction d generalizing x with
  | zero => exact h.elim
  | succ d ih =>
    simp only [HashTree.grow, asks_bind, asks_pure, and_false, exists_false, or_false] at h
    obtain h | ⟨_, -, h | ⟨_, -, h⟩⟩ := h
    exacts [ih h, ih h, ⟨_, _, h⟩]
end
section
variable {d p : ℕ}
theorem nodes_of_climb {x z s} (h : Runs F (HashTree.climb (fun l r => ora₃ (.node l r)) d p x s) (some z)) : Leads (Nodes F) d p x z :=
  (leads_of_climb h).mono fun _ _ _ => (runs_ora ..).1
theorem trees_of_climb {x z s} (h : Runs F (HashTree.climb (fun l r => ora₃ (.tree l r)) d p x s) (some z)) : Leads (Trees F) d p x z :=
  (leads_of_climb h).mono fun _ _ _ => (runs_ora ..).1
theorem nodes_of_grow {x τ} (h : Runs F (HashTree.grow (fun l r => ora₃ (.node l r)) d x) τ) (lt : p < 2 ^ d) : Leads (Nodes F) d p (x p) τ.top :=
  (leads_of_grow h lt).mono fun _ _ _ => (runs_ora ..).1
theorem trees_of_grow {x τ} (h : Runs F (HashTree.grow (fun l r => ora₃ (.tree l r)) d x) τ) (lt : p < 2 ^ d) : Leads (Trees F) d p (x p) τ.top :=
  (leads_of_grow h lt).mono fun _ _ _ => (runs_ora ..).1
end

/-! ## Tables -/
theorem Lab.full_digest (s : Lab Γ) {z : Ora₃ Γ} (h : ¬ IsChallenge z) : s.full z = s.book.table z := if_neg h
theorem Lab.full_challenge (s : Lab Γ) {z : Ora₃ Γ} (h : IsChallenge z) : s.full z = s.chal z := if_pos h
theorem Lab.nodes_full (s : Lab Γ) : Nodes s.full = Nodes s.book.table := by
  funext l r x; rw [Nodes, Nodes, s.full_digest id]
theorem Lab.trees_full (s : Lab Γ) : Trees s.full = Trees s.book.table := by
  funext l r x; rw [Trees, Trees, s.full_digest id]
theorem Tidy.nodes {C} {s : Lab Γ} (h : Tidy C s) : Single (Nodes s.book.table) := fun l r l' r' z a b => by
  simpa using h.once (.node l r) z (.node l' r') z trivial trivial a b rfl
theorem Tidy.trees {C} {s : Lab Γ} (h : Tidy C s) : Single (Trees s.book.table) := fun l r l' r' z a b => by
  simpa using h.once (.tree l r) z (.tree l' r') z trivial trivial a b rfl
@[simp] theorem narrow_widen (x : Seed) : narrow (widen x) = x := funext fun i => dif_pos i.2
theorem widen_injective : Injective widen := LeftInverse.injective narrow_widen
variable (T : Table₃ Γ) (b : Name Γ) (u : Seed × Test) (γ : Fin 20 → Rows)
theorem passing_eq (p : Fin 8192) : T.passing b u γ p = (leafAt T b u.1 p).bind fun v =>
    if ∀ j, (poly (u.2 j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r then some v.1 else none := by
  simp only [Table₃.passing, leafAt, Option.bind_eq_bind, Option.bind_assoc, Option.map_eq_map, Option.bind_map]; rfl
theorem passing_some {p : Fin 8192} {a : Rows} : T.passing b u γ p = some a ↔ ∃ v, leafAt T b u.1 p = some v ∧
    (∀ j, (poly (u.2 j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r) ∧ v.1 = a := by
  simp only [passing_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
theorem columns_eq : T.columns b u γ = (rowsOf T b u γ).map colsOf := by
  unfold Table₃.columns rowsOf; generalize anyOf _ = o; cases o <;> rfl

end Glaze.Game.Argument
