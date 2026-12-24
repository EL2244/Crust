import Sylvanite.Spec.Math.Passwords.BridgeDefs
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
/-!
Costs on the paths that can happen. `Comp.Cost` also counts coins of probability zero; `prune` removes them.
-/
open ENNReal
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α β : Type}
/-- On every path whose answers satisfy `fit` and whose coins can fall, the weights add up to at most `n` and the result
satisfies `P`. -/
def SP (w : Q → ℕ) (fit : ∀ q, R q → Prop) (P : α → Prop) : Comp Q R α → ℕ → Prop
  | pure a, _ => P a
  | query q k, n => w q ≤ n ∧ ∀ r, fit q r → SP w fit P (k r) (n - w q)
  | sample p k, n => ∀ b ∈ p.support, SP w fit P (k b) n

open Classical in
/-- A point of the support, the given one if it is there. -/
noncomputable def inSupport (p : PMF β) (b : β) : p.support :=
  if h : b ∈ p.support then ⟨b, h⟩ else ⟨_, p.support_nonempty.some_mem⟩

/-- The same program without the coins of probability zero. -/
noncomputable def prune : Comp Q R α → Comp Q R α
  | pure a => pure a
  | query q k => query q fun r => (k r).prune
  | sample p k => sample p fun b => (k (inSupport p b)).prune

end Comp

end Sylvanite
