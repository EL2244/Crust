import Graupel.Flat.Proof.Plan.Order
/-! # Flat Graupel: rules for programs whose requests the record allows -/
noncomputable section
namespace Graupel.Flat.Order
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Core (muOf)
variable {E : Evaluator} {α β γ : Type}

/-- The data that stay fixed along a run. -/
structure Scene (E : Evaluator) where
  (F : Primitives E) (T N : ℕ) (C : Finset Party) (g : (z : Top) → z.Ans) (table : Table)
abbrev Asking (E : Evaluator) := Prog (Op E ⊕ Empty) (Two Op.Reply Nothing)
variable (V : Scene E)
/-- Each request is allowed, and the output and the last record meet P. -/
def Scene.Wp (P : α → Record E → Prop) : Asking E α → Record E → Prop
  | .ret a, s => P a s
  | .draw _ k, s => ∀ b, Scene.Wp P (k b) s
  | .ask (.inl x) k, s => s.Allows V.F V.T V.N V.C V.g V.table x ∧
      ∀ r, Exact V.F V.g x r → Scene.Wp P (k r) (s.note V.g V.table x r)
  | .ask (.inr _) _, _ => False
namespace Scene
variable {V} {P P' : α → Record E → Prop} {p : Asking E α} {s s' s'' : Record E}
theorem Wp.pure {a : α} (h : P a s) : V.Wp P (Pure.pure a) s := h
theorem Wp.bind' {P : β → Record E → Prop} {f : α → Asking E β} (h : V.Wp (fun a s => V.Wp P (f a) s) p s) :
    V.Wp P (p >>= f) s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r u => ih r (h.2 r u)⟩
    · exact x.elim
theorem Wp.mono (h : V.Wp P p s) (u : ∀ a s, P a s → P' a s) : V.Wp P' p s := by
  induction p generalizing s with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r v => ih r (h.2 r v)⟩
    · exact x.elim
theorem Wp.bind {P' : β → Record E → Prop} {f : α → Asking E β} (h : V.Wp P p s) (u : ∀ a s, P a s → V.Wp P' (f a) s) :
    V.Wp P' (p >>= f) s := (h.mono u).bind'
theorem Wp.map {P' : β → Record E → Prop} {f : α → β} (h : V.Wp P p s) (u : ∀ a s, P a s → P' (f a) s) :
    V.Wp P' (f <$> p) s := h.bind u
theorem Wp.ite {c : Prop} {_ : Decidable c} {a b : Asking E α} (yes : c → V.Wp P a s) (no : ¬ c → V.Wp P b s) :
    V.Wp P (ite c a b) s := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h
theorem Wp.op {x : Op E} {P : x.Reply → Record E → Prop} (h : s.Allows V.F V.T V.N V.C V.g V.table x)
    (u : ∀ r, Exact V.F V.g x r → P r (s.note V.g V.table x r)) : V.Wp P (op x) s := ⟨h, u⟩
theorem Wp.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Asking E (R x × σ)} {J : σ → Record E → Prop}
    (step : ∀ x u s, J u s → V.Wp (fun r s => J r.2 s) (h x u) s) (A : Prog Q R α) {u s} (j : J u s) :
    V.Wp (fun r s => J r.2 s) (A.serve h u) s := by
  induction A generalizing u s with
  | ret a => exact j
  | draw q k ih => exact fun b => ih b j
  | ask x k ih => exact (step x u s j).bind fun r s v => ih r.1 v
theorem Wp.follows (ν : (e : Empty) → PMF (Nothing e)) (h : V.Wp P p s) :
    Follows V.F V.T V.N V.C V.g V.table (aside ν p) s := by
  unfold aside
  generalize (fun _ => none : (e : Empty) → Option (Nothing e)) = m
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r u => ih r (h.2 r u)⟩
    · exact x.elim
/-- A loop in which each pass keeps what the other passes need and give. -/
theorem Wp.each {n : ℕ} {f : Fin n → Asking E β} {J : Record E → Prop} {Pre : Fin n → Record E → Prop}
    {Done : Fin n → β → Record E → Prop} (Step : Fin n → Record E → Record E → Prop)
    (run : ∀ a s, J s → Pre a s → V.Wp (fun b s' => Step a s s' ∧ J s' ∧ Done a b s') (f a) s)
    (pre : ∀ a a' s s', a ≠ a' → Step a s s' → Pre a' s → Pre a' s')
    (done : ∀ a a' b s s', a ≠ a' → Step a s s' → Done a' b s → Done a' b s') (j : J s) (h : ∀ a, Pre a s) :
    V.Wp (fun v s' => J s' ∧ ∀ a, Done a (v a) s') (Common.each n f) s := by
  induction n generalizing J s with
  | zero => exact ⟨j, fun a => a.elim0⟩
  | succ n ih =>
    refine (run 0 s j (h 0)).bind fun b s' u => (ih (J := fun s => J s ∧ Done 0 b s) (Pre := fun a => Pre a.succ)
      (Done := fun a => Done a.succ) (fun a => Step a.succ) (fun a t v w => (run a.succ t v.1 w).mono fun c t' y => ?_)
      (fun a a' t t' ne => pre _ _ _ _ (by simpa using ne)) (fun a a' b t t' ne => done _ _ _ _ _ (by simpa using ne))
      ⟨u.2.1, u.2.2⟩ fun a => pre 0 _ _ _ (Fin.succ_ne_zero a).symm u.1 (h _)).bind fun v t w => ⟨w.1.1, ?_⟩
    · exact ⟨y.1, ⟨y.2.1, done _ _ _ _ _ (Fin.succ_ne_zero a) y.1 v.2⟩, y.2.2⟩
    · exact Fin.cases w.1.2 w.2
end Scene

/-! ## How a record changes -/
/-- The two lists grow. -/
structure Grows (s s' : Record E) : Prop where (listed : s.listed ⊆ s'.listed) (passed : s.passed ⊆ s'.passed)
/-- The lists grow. Apart from them, only the lot n and the phases of party j at names in D change. -/
structure Shift (j : Party) (n : Option ℕ) (D : Name → Prop) (s s' : Record E) : Prop extends Grows s s' where
  next : s'.next = s.next
  lot : ∀ m, n ≠ some m → s'.lot m = s.lot m
  phase : ∀ k τ, ¬ (k = j ∧ D τ) → s'.phase k τ = s.phase k τ
  named : ∀ τ ∈ s'.named, τ ∈ s.named ∨ n.isSome ∧ D τ
/-- The lists grow, and nothing else changes. -/
structure Still (s s' : Record E) : Prop extends Grows s s' where
  (next : s'.next = s.next) (lot : s'.lot = s.lot) (phase : s'.phase = s.phase) (named : s'.named = s.named)
variable {s s' s'' : Record E} {j : Party} {n : Option ℕ} {D D' : Name → Prop}
theorem Grows.refl (s : Record E) : Grows s s := ⟨List.Subset.refl _, List.Subset.refl _⟩
theorem Grows.trans (h : Grows s s') (h' : Grows s' s'') : Grows s s'' := 
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2 h'.2⟩
theorem Grows.has (h : Grows s s') {F : Primitives E} {x d} (u : s.Has F x d) : s'.Has F x d := ⟨h.1 u.1, u.2⟩
theorem Still.refl (s : Record E) : Still s s := ⟨.refl s, rfl, rfl, rfl, rfl⟩
theorem Still.trans (h : Still s s') (h' : Still s' s'') : Still s s'' :=
  ⟨h.1.trans h'.1, h'.next.trans h.next, h'.lot.trans h.lot, h'.phase.trans h.phase, h'.named.trans h.named⟩
theorem Still.shift (h : Still s s') : Shift j n D s s' :=
  ⟨h.1, h.next, fun _ _ => h.lot ▸ rfl, fun _ _ _ => h.phase ▸ rfl, fun _ u => .inl (h.named ▸ u)⟩
theorem Shift.trans (h : Shift j n D s s') (h' : Shift j n D s' s'') : Shift j n D s s'' :=
  ⟨h.1.trans h'.1, h'.next.trans h.next, fun m u => (h'.lot m u).trans (h.lot m u),
    fun k τ u => (h'.phase k τ u).trans (h.phase k τ u), fun τ u => (h'.named τ u).elim (h.named τ) .inr⟩
theorem Shift.mono (h : Shift j n D s s') (u : ∀ τ, D τ → D' τ) : Shift j n D' s s' :=
  ⟨h.1, h.next, h.lot, fun k τ v => h.phase k τ fun w => v ⟨w.1, u τ w.2⟩,
    fun τ v => (h.named τ v).imp_right fun w => ⟨w.1, u τ w.2⟩⟩
theorem put_self (τ : Name) (x : Phase E) : (s.put j τ x).phase j τ = x := by simp [Record.put]
theorem put_other {τ τ' : Name} {k} (x : Phase E) (h : ¬ (k = j ∧ τ' = τ)) : (s.put j τ x).phase k τ' = s.phase k τ' := by
  by_cases e : k = j
  · subst e; simp [Record.put, update_of_ne fun e => h ⟨rfl, e⟩]
  · simp [Record.put, update_of_ne e]
theorem shift_put (τ : Name) (x : Phase E) : Shift j n (· = τ) s (s.put j τ x) :=
  ⟨⟨List.Subset.refl _, List.Subset.refl _⟩, rfl, fun _ _ => rfl, fun _ _ h => put_other x h, fun _ => .inl⟩

/-! ## Programs that only hash, test and call oracles -/
/-- The program lets the lists grow, and Q holds of its output from then on. -/
def Scene.Soft (Q : α → Record E → Prop) (p : Asking E α) : Prop :=
  ∀ s, V.Wp (fun a s' => Still s s' ∧ ∀ s'', Grows s' s'' → Q a s'') p s
namespace Scene
variable {V} {Q Q' : α → Record E → Prop} {p : Asking E α}
theorem Soft.pure {a : α} (h : ∀ s, Q a s) : V.Soft Q (Pure.pure a) := fun s => ⟨.refl s, fun s _ => h s⟩
theorem Soft.then {P : β → Record E → Prop} {f : α → Asking E β} (h : V.Soft Q p)
    (u : ∀ a s', Still s s' → (∀ s'', Grows s' s'' → Q a s'') → V.Wp P (f a) s') : V.Wp P (p >>= f) s :=
  (h s).bind fun a s' v => u a s' v.1 v.2
theorem Soft.bind {Q' : β → Record E → Prop} {f : α → Asking E β} (h : V.Soft Q p)
    (u : ∀ a, V.Soft (fun b s => Q a s → Q' b s) (f a)) : V.Soft Q' (p >>= f) := fun _ =>
  h.then fun a s' v w => (u a s').mono fun _ _ y => ⟨v.trans y.1, fun t z => y.2 t z (w t (y.1.1.trans z))⟩
theorem Soft.mono (h : V.Soft Q p) (u : ∀ a s, Q a s → Q' a s) : V.Soft Q' p := fun s =>
  (h s).mono fun _ _ v => ⟨v.1, fun t w => u _ _ (v.2 t w)⟩
theorem Soft.map {Q' : β → Record E → Prop} {f : α → β} (h : V.Soft Q p) (u : ∀ a s, Q a s → Q' (f a) s) :
    V.Soft Q' (f <$> p) := h.bind fun a => .pure (u a)
theorem Soft.each {m : ℕ} {f : Fin m → Asking E β} {Q : Fin m → β → Record E → Prop} (h : ∀ a, V.Soft (Q a) (f a)) :
    V.Soft (fun v s => ∀ a, Q a (v a) s) (Common.each m f) := by
  induction m with
  | zero => exact .pure fun _ a => a.elim0
  | succ m ih => exact (h 0).bind fun _ => (ih fun a => h a.succ).bind fun _ => .pure fun _ u v => Fin.cases v u
theorem Soft.mapM {f : α → Asking E β} {Q : α → β → Record E → Prop} (h : ∀ a, V.Soft (Q a) (f a)) (l : List α) :
    V.Soft (fun v s => List.Forall₂ (fun a b => Q a b s) l v) (l.mapM f) := by
  induction l with
  | nil => exact .pure fun _ => .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure fun _ u v => .cons v u
theorem Soft.forEach {m : ℕ} {L : Fin m → Option β} {f : Fin m → β → Asking E γ} {Q : Fin m → β → γ → Record E → Prop}
    (h : ∀ a b, V.Soft (Q a b) (f a b)) :
    V.Soft (fun v s => ∀ a c, v a = some c → ∃ b, L a = some b ∧ Q a b c s) (forEach L f) := by
  refine Soft.each (Q := fun a v s => ∀ c, v = some c → ∃ b, L a = some b ∧ Q a b c s) fun a => ?_
  cases L a with
  | none => exact .pure fun _ _ e => nomatch e
  | some b => exact (h a b).map fun c s u c' e => ⟨b, rfl, Option.some.inj e ▸ u⟩
theorem Soft.hash (x : HashInput E) : V.Soft (fun d s => s.Has V.F x d) (op (.hash x)) := fun _ =>
  Wp.op trivial fun _ u => ⟨⟨⟨List.subset_cons_self .., List.Subset.refl _⟩, rfl, rfl, rfl, rfl⟩,
    fun _ v => ⟨v.1 List.mem_cons_self, u⟩⟩
theorem Soft.oracle (z : Top) : V.Soft (fun y _ => y = V.g z) (op (E := E) (.ora (.inl z))) := fun s =>
  Wp.op trivial fun _ u => ⟨.refl s, fun _ _ => u⟩
theorem Soft.test (tid j c o) : V.Soft (fun y s => ∀ d, y = some d → ((tid, j), c, d) ∈ s.passed) (op (E := E) (.test tid j c o)) :=
  fun _ => Wp.op trivial fun _ _ => ⟨⟨⟨List.Subset.refl _, List.subset_append_right ..⟩, rfl, rfl, rfl, rfl⟩,
    fun _ v d e => v.2 (by subst e; simp [Record.note])⟩
/-- A loop over the attempts of the batch rid, in which each pass changes the phase of its own attempt. -/
theorem Wp.forEach {L : ByAttempt β} {f : Attempt → β → Asking E γ} {rid : Digest} (J : Record E → Prop)
    (Done : Attempt → β → γ → Phase E → Prop)
    (run : ∀ a b s', L a = some b → Shift j n (fun τ => τ.1 = rid ∧ (L τ.2).isSome) s s' → J s' →
      s'.phase j (rid, a) = s.phase j (rid, a) →
      V.Wp (fun c s'' => Shift j n (· = (rid, a)) s' s'' ∧ J s'' ∧ Done a b c (s''.phase j (rid, a))) (f a b) s') (h : J s) :
    V.Wp (fun v s' => Shift j n (fun τ => τ.1 = rid ∧ (L τ.2).isSome) s s' ∧ (∀ a, (v a).isSome = (L a).isSome) ∧
      ∀ a c, v a = some c → ∃ b, L a = some b ∧ Done a b c (s'.phase j (rid, a))) (forEach L f) s := by
  have other {a a' : Attempt} {t t' : Record E} (ne : a ≠ a') (u : Shift j n (· = (rid, a)) t t') :
      t'.phase j (rid, a') = t.phase j (rid, a') := u.phase _ _ fun e => ne (Prod.mk.inj e.2).2.symm
  refine (Wp.each (J := fun t => Shift j n (fun τ => τ.1 = rid ∧ (L τ.2).isSome) s t ∧ J t)
    (Pre := fun a t => t.phase j (rid, a) = s.phase j (rid, a))
    (Done := fun a v t => v.isSome = (L a).isSome ∧ ∀ c, v = some c → ∃ b, L a = some b ∧ Done a b c (t.phase j (rid, a)))
    (fun a => Shift j n (· = (rid, a))) (fun a t u v => ?_) (fun a a' t t' ne u v => (other ne u).trans v)
    (fun a a' b t t' ne u v => other ne u ▸ v) ⟨(Still.refl s).shift, h⟩ fun _ => rfl).mono
    fun v t u => ⟨u.1.1, fun a => (u.2 a).1, fun a => (u.2 a).2⟩
  cases e : L a with
  | none => exact ⟨(Still.refl t).shift, u, rfl, fun _ e => nomatch e⟩
  | some b =>
    refine (run a b t e u.1 u.2 v).map fun c t' w => ⟨w.1, ⟨u.1.trans (w.1.mono ?_), w.2.1⟩, rfl,
      fun c' e' => ⟨b, rfl, Option.some.inj e' ▸ w.2.2⟩⟩
    rintro _ rfl; exact ⟨rfl, by simp [e]⟩
end Scene
end Graupel.Flat.Order
