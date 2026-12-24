import Common.Dist
import Common.Hops.Statement.Boxes
import Common.OracleGames.Proof.CountLaw
/-! # Small lemmas on counts, weights and values of programs -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {Q Q' Z α β ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}

theorem avg_eq_mean (p : PMF α) (φ : α → ℝ≥0∞) : avg p φ = mean p φ := rfl

/-! ## Counts -/
theorem calls_pure (a : α) : Law.Calls c (pure a : Prog Q R α) n := trivial
theorem calls_sample (p : PMF α) : Law.Calls c (sample p : Prog Q R α) n := fun _ _ => trivial
theorem calls_call (x : Q) (h : (c x).toNat ≤ n) : Law.Calls c (call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem calls_one (x : Q) : Law.Calls c (call x : Prog Q R (R x)) 1 := calls_call x (Bool.toNat_le _)
theorem calls_add {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) m) :
    Law.Calls c (p >>= f) (n + m) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right _ _) fun a _ l => Law.calls_mono (h' a) (by omega))
theorem calls_le {p : Prog Q R α} {f : α → Prog Q R β} {k : ℕ} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) m)
    (l : n + m ≤ k) : Law.Calls c (p >>= f) k := Law.calls_mono (calls_add h h') l
theorem calls_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (each k f) (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact calls_le (h 0) (fun _ => calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by ring_nf; omega)
theorem calls_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} {k : ℕ} (h : Law.Calls c p n)
    (hr : ∀ x, Law.Calls c' (r x) (k * (c x).toNat)) : Law.Calls c' (p.via r) (k * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    refine calls_le (p := r x) (hr x) (fun y => ih y (h.2 y)) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]
theorem calls_ite {p p' : Prog Q R α} {b : Prop} [Decidable b] (h : Law.Calls c p n) (h' : Law.Calls c p' n) :
    Law.Calls c (if b then p else p') n := by split_ifs <;> assumption
/-- A count with no condition on the result gives Spends, with a condition that each result meets. -/
theorem spends_of {p : Prog Q R α} {P : α → Prop} (h : Law.Calls c p n) (l : Leaves P p) :
    Law.Spends c p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact l
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind (leaves_true p) fun a _ => hf a
/-- Counts of code that may fail. -/
theorem calls_optionBind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : Law.Calls c p.run n)
    (h' : ∀ a, Law.Calls c (f a).run m) : Law.Calls c (p >>= f).run (n + m) :=
  calls_add (p := p.run) h fun | some a => h' a | none => trivial
theorem calls_optionMapM {l : List ι} {f : ι → OptionT (Prog Q R) α} (h : ∀ i ∈ l, Law.Calls c (f i).run n) :
    Law.Calls c (l.mapM f).run (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Law.calls_mono (calls_optionBind (h i (by simp)) fun _ =>
      calls_optionBind (m := 0) (ih fun j hj => h j (by simp [hj])) fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem calls_optionForM {l : List ι} {f : ι → OptionT (Prog Q R) Unit} (h : ∀ i ∈ l, Law.Calls c (f i).run n) :
    Law.Calls c (l.forM f).run (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    exact Law.calls_mono (calls_optionBind (h i (by simp)) fun _ => ih fun j hj => h j (by simp [hj]))
      (by simp [Nat.succ_mul]; omega)

/-! ## Weights -/
variable {k : ℕ}
theorem weigh_mono {p : Prog (Q' ⊕ Z) (Two R' V) α} (h : Weigh c' k p n) (l : n ≤ m) : Weigh c' k p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p f ih => exact h
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨h.1, h.2.1.trans l, fun r => ih r (h.2.2 r) (by omega)⟩
    · exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem weigh_bind {p : Prog (Q' ⊕ Z) (Two R' V) α} {f : α → Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh c' k p n)
    (h' : ∀ a, Weigh c' k (f a) m) : Weigh c' k (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact weigh_mono (h' a) (Nat.le_add_left _ _)
  | draw p f ih => exact h
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), fun r => weigh_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
    · exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => weigh_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem weigh_map {p : Prog (Q' ⊕ Z) (Two R' V) α} (f : α → β) (h : Weigh c' k p n) : Weigh c' k (f <$> p) n :=
  weigh_bind (m := 0) h fun _ => trivial
theorem weigh_below {x : Q'} (h : c' x) (l : k ≤ n) : Weigh c' k (call (Sum.inl x) : Prog (Q' ⊕ Z) (Two R' V) _) n :=
  ⟨h, l, fun _ => trivial⟩
theorem weigh_side (z : Z) (l : 1 ≤ n) : Weigh c' k (call (Sum.inr z) : Prog (Q' ⊕ Z) (Two R' V) _) n := ⟨l, fun _ => trivial⟩
theorem weigh_each {j : ℕ} {f : Fin j → Prog (Q' ⊕ Z) (Two R' V) α} (h : ∀ i, Weigh c' k (f i) n) :
    Weigh c' k (each j f) (j * n) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact weigh_mono (weigh_bind (h 0) fun _ => weigh_bind (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by ring_nf; omega)
/-- A routine on the private oracles alone. -/
theorem weigh_plain {p : Prog Z V α} (h : Law.Plain (fun _ => true) p n) :
    Weigh c' k (p.via fun z => (call (Sum.inr z) : Prog (Q' ⊕ Z) (Two R' V) _)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact h
  | ask z f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
end Common.Hop
