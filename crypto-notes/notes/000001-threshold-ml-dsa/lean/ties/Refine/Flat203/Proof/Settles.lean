import Refine.Flat.Proof.Agrees
/-! # A result of the code that settles a step -/
namespace Refine.Flat
variable {α ε σ A B : Type} {m m' : Prop} {r : Aeneas.Std.core.result.Result α ε}

/-- The code accepts exactly if the outcome is a value and no nonce has failed. -/
def Settles (r : Aeneas.Std.core.result.Result α ε) (m : Prop) (o : Option (A × σ × Prop)) : Prop :=
  (∃ x, r = .Ok x) ↔ ∃ y s m', o = some (y, s, m') ∧ ¬ (m ∨ m')

theorem Settles.after {a : Soft σ B} {k : B → Soft σ A} {s s' : σ} {y : B} (e : a s = some (y, s', m'))
    (h : Settles r (m ∨ m') (k y s')) : Settles r m ((a >>= k) s) := by
  rw [Settles, Soft.bind_some e]
  refine h.trans ?_
  cases k y s' with
  | none => simp
  | some z =>
    exact ⟨fun ⟨_, _, _, e, h⟩ => by cases e; exact ⟨_, _, _, rfl, by rwa [← or_assoc]⟩,
      fun ⟨_, _, _, e, h⟩ => by cases e; exact ⟨_, _, _, rfl, by rwa [or_assoc]⟩⟩
theorem Settles.stop {a : Soft σ B} {k : B → Soft σ A} {s : σ} {e : ε} (h : a s = none) :
    Settles (.Err e : Aeneas.Std.core.result.Result α ε) m ((a >>= k) s) := by
  rw [Settles, Soft.bind_none h]; simp
/-- A step that is settled, and then a test. -/
theorem Settles.need {a : Soft σ Unit} {s : σ} {p : Prop} {β : Type} {r' : Aeneas.Std.core.result.Result β ε}
    (h : Settles r m (a s)) (e : (∃ x, r' = .Ok x) ↔ (∃ x, r = .Ok x) ∧ p) :
    Settles r' m ((a >>= fun _ => Soft.need p) s) := by
  rw [Settles, e, Soft.bind_apply]
  refine (and_congr_left' h).trans ?_
  cases a s with
  | none => simp
  | some z => obtain ⟨z, t, n⟩ := z; by_cases hp : p <;> simp [Soft.need, hp]
theorem Settles.passes {a : Soft σ A} {s : σ} (h : Settles r False (a s)) : (∃ x, r = .Ok x) ↔ a.Passes s := by
  simpa [Settles, Soft.Passes] using h

end Refine.Flat
