import MoulinUnaided.Whole.Parts.Register
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open Common (Layer Game Nothing)
variable {G : Setup} {α β σ₀ Q Z : Type} {R : Q → Type} {V : Z → Type} {n : ℕ} (k : Kit G) (Φ : Family G n R α σ₀)

omit k Φ in
theorem right_via {Z₀ : Type} {V₀ : Z₀ → Type} (p : Prog (Q ⊕ Z) (Two R V) β) : right (V₀ := V₀) p =
    p.via fun | .inl y => call (R := Two R (Two V₀ V)) (Sum.inl y) | .inr z => call (R := Two R (Two V₀ V)) (Sum.inr (Sum.inr z)) := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y f ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
end MoulinUnaided.Whole.Committees
