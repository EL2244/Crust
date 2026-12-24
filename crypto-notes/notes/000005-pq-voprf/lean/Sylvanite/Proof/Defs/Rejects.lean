import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Privacy.Defs
/-!
A bound on the weights of the answers on every path of a computation, and a weight that charges the right oracle only.
They serve adversaries that must stop once clients have rejected a given number of replies.
-/
namespace Sylvanite

/-- On every path, the weights of the answers received add up to at most `n`. -/
def Comp.Budget {Q : Type} {R : Q → Type} {α : Type} (w : ∀ q, R q → ℕ) : Comp Q R α → ℕ → Prop
  | .pure _, _ => True
  | .query q k, n => ∀ r, w q r ≤ n ∧ (k r).Budget w (n - w q r)
  | .sample _ k, n => ∀ b, (k b).Budget w n

/-- A weight on answers that charges the right oracle only. -/
def onR {X Y : Type} {RX : X → Type} {RY : Y → Type} (w : ∀ q, RY q → ℕ) :
    ∀ q, SumR RX RY q → ℕ
  | .inl _, _ => 0
  | .inr q, r => w q r

end Sylvanite
