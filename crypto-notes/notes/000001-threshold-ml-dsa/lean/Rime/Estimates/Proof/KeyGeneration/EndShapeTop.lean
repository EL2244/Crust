import Common.Hops.Proof.Eval
import Common.Tools.Prog
noncomputable section
namespace Rime.Estimates.Keygen.Shape
open Classical Finset Function Common
section
variable {I Q α I' Q' α' I'' Q'' α'' Z₀ Z₁ σ β : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}
  {V₁ : Z₁ → Type}
theorem leaves_serve {h : (y : Q') → σ → Prog Q'' R'' (R' y × σ)} {P : σ → Prop} (u : ∀ y t, P t → Leaves (P ·.2) (h y t))
    (p : Prog Q' R' β) {t : σ} (v : P t) : Leaves (P ·.2) (p.serve h t) := by
  induction p generalizing t with
  | ret a => exact v
  | draw q k ih => exact fun b => ih b v
  | ask y k ih => exact Hop.leaves_bind (u y t v) fun r e => ih r.1 e
theorem leaves_right {P : β → Prop} {p : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} (u : Leaves P p) : Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret b => exact u
  | draw q g ih => exact fun b => ih b (u b)
  | ask y g ih => rcases y with x | z <;> exact fun r => ih r (u r)
end
end Rime.Estimates.Keygen.Shape
