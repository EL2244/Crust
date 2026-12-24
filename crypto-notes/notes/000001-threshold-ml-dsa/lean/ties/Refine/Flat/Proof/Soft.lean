import Aggregate.Outer.Statement.Streams
/-! # Steps that note a failed nonce and go on

The code tests some nonces late: it notes the failure, goes on, and refuses at the end. A step here refuses, or gives a
value, the next state, and whether such a nonce failed. -/
namespace Refine.Flat
open Classical

/-- A step on a state. -/
def Soft (σ A : Type) : Type := σ → Option (A × σ × Prop)

namespace Soft
variable {σ τ A B C : Type}

instance : Monad (Soft σ) where
  pure a := fun s => some (a, s, False)
  bind a k := fun s => (a s).bind fun x => (k x.1 x.2.1).map fun y => (y.1, y.2.1, x.2.2 ∨ y.2.2)

theorem pure_apply (a : A) (s : σ) : (pure a : Soft σ A) s = some (a, s, False) := rfl
theorem bind_apply (a : Soft σ A) (k : A → Soft σ B) (s : σ) :
    (a >>= k) s = (a s).bind fun x => (k x.1 x.2.1).map fun y => (y.1, y.2.1, x.2.2 ∨ y.2.2) := rfl
theorem bind_none {a : Soft σ A} {s : σ} (h : a s = none) (k : A → Soft σ B) : (a >>= k) s = none := by
  rw [bind_apply, h]; rfl
theorem bind_some {a : Soft σ A} {s s' : σ} {x : A} {m : Prop} (h : a s = some (x, s', m)) (k : A → Soft σ B) :
    (a >>= k) s = (k x s').map fun y => (y.1, y.2.1, m ∨ y.2.2) := by
  rw [bind_apply, h]; rfl

instance : LawfulMonad (Soft σ) := LawfulMonad.mk' _
  (id_map := fun a => funext fun s => by
    show (a >>= fun x => pure x) s = a s
    rw [bind_apply]
    cases a s <;> simp [pure_apply])
  (pure_bind := fun a k => funext fun s => by
    rw [bind_some (pure_apply a s)]
    cases k a s <;> simp)
  (bind_assoc := fun a k l => funext fun s => by
    simp only [bind_apply]
    cases a s with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases k x.1 x.2.1 with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_some]
        cases l y.1 y.2.1 <;> simp [or_assoc])

/-- Refuses unless p holds. -/
noncomputable def need (p : Prop) : Soft σ Unit := fun s => if p then some ((), s, False) else none
theorem need_pos {p : Prop} (h : p) : (need p : Soft σ Unit) = pure () := funext fun _ => if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (s : σ) : (need p : Soft σ Unit) s = none := if_neg h
theorem need_bind (p : Prop) (k : Unit → Soft σ A) (s : σ) : (need p >>= k) s = if p then k () s else none := by
  split
  · rw [need_pos ‹_›, pure_bind]
  · exact bind_none (need_neg ‹_› s) k

/-- The step passes from s: it gives a value, and no nonce failed. -/
def Passes (a : Soft σ A) (s : σ) : Prop := ∃ x s' m, a s = some (x, s', m) ∧ ¬ m

/-- The outcome o follows the outcome o' of a check that refuses at once: values are related by R and states by S, and
where o' refuses, o refuses or has noted a failed nonce. -/
def Tracks (S : σ → τ → Prop) (R : A → B → Prop) (o : Option (A × σ × Prop)) : Option (B × τ) → Prop
  | some y => ∃ x s m, o = some (x, s, m) ∧ ¬ m ∧ R x y.1 ∧ S s y.2
  | none => ∀ x s m, o = some (x, s, m) → m

variable {S S' : σ → τ → Prop} {D : Type} {R : A → B → Prop} {R' : C → D → Prop}

theorem Tracks.bind {a : Soft σ A} {s : σ} {o' : Option (B × τ)} {k : A → Soft σ C} {k' : B → τ → Option (D × τ)}
    (h : Tracks S R (a s) o') (hk : ∀ x y s' t', R x y → S s' t' → Tracks S' R' (k x s') (k' y t')) :
    Tracks S' R' ((a >>= k) s) (o'.bind fun y => k' y.1 y.2) := by
  cases o' with
  | none =>
    intro x s' m e
    rw [bind_apply] at e
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact .inl (h _ _ _ hu)
  | some y =>
    obtain ⟨x, s', m, e, hm, hr, hs⟩ := h
    have := hk x y.1 s' y.2 hr hs
    rw [bind_some e, Option.bind_some]
    generalize k' y.1 y.2 = o₂ at this ⊢
    cases o₂ with
    | none =>
      intro z s'' m' e'
      obtain ⟨v, hv, e'⟩ := Option.map_eq_some_iff.1 e'
      cases e'
      exact .inr (this _ _ _ hv)
    | some w =>
      obtain ⟨z, s'', m', e', hm', hr', hs'⟩ := this
      exact ⟨z, s'', m ∨ m', by rw [e']; rfl, fun h => h.elim hm hm', hr', hs'⟩
theorem Tracks.pure {x : A} {y : B} {s : σ} {t : τ} (hr : R x y) (hs : S s t) :
    Tracks S R ((pure x : Soft σ A) s) (some (y, t)) := ⟨x, s, False, rfl, id, hr, hs⟩
theorem Tracks.none : Tracks S R (none : Option (A × σ × Prop)) (none : Option (B × τ)) := fun _ _ _ e => nomatch e
theorem Tracks.mono {R₂ : A → B → Prop} {o : Option (A × σ × Prop)} {o' : Option (B × τ)} (h : Tracks S R o o')
    (hr : ∀ x y, R x y → R₂ x y) (hs : ∀ s t, S s t → S' s t) : Tracks S' R₂ o o' := by
  cases o' with
  | none => exact h
  | some y =>
    obtain ⟨x, s, m, e, hm, h1, h2⟩ := h
    exact ⟨x, s, m, e, hm, hr _ _ h1, hs _ _ h2⟩
theorem Tracks.passes {a : Soft σ A} {s : σ} {o' : Option (B × τ)} (h : Tracks S R (a s) o') :
    a.Passes s ↔ o'.isSome := by
  cases o' with
  | none => exact iff_of_false (fun ⟨_, _, _, e, hm⟩ => hm (h _ _ _ e)) (by simp)
  | some y =>
    obtain ⟨x, s', m, e, hm, -⟩ := h
    exact iff_of_true ⟨x, s', m, e, hm⟩ rfl

end Soft
end Refine.Flat
