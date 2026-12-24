import Common.Threshold
/-! # What a reduction costs -/
namespace Resets
open Common Common.Threshold
variable {τ : Types} {O O' α : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
def isStep : Move S → Bool | .step .. => true | _ => false
/-- The reduction `B` makes no more steps of machines, and no more calls of the oracles, than the adversary `A`. These
counts leave out the reduction's own bookkeeping, which its definition shows. -/
def Cheap (A : Adversary S α) (B : Adversary S' α) : Prop := ∀ n,
  ((∀ x, (A x).Calls isStep n) → ∀ x, (B x).Calls isStep n) ∧
  ((∀ x, (A x).Calls Move.isOracle n) → ∀ x, (B x).Calls Move.isOracle n)
end Resets
