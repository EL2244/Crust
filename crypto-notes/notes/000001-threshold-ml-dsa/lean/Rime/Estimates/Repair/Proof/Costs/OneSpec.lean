import Rime.Estimates.Repair.Proof.Costs.Spec
/-! # Suites 7 and 11: the own calls of the lattice solvers as one sum -/
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
def single (G : Setting) (k b c d : ℕ) : ℕ := 5 * G.W.qRun * keyed G + b * loadPrice G k + c * workPrice G k + d * takePrice G k
def Call.isLoad {G : Setting} {T : Signer G} : Call T → Bool | .recover .. | .reload .. => true | _ => false
def Call.isWork {G : Setting} {T : Signer G} : Call T → Bool
  | .away .. | .publish .. | .give .. | .other .. | .bare .. => true | _ => false
def Call.isTake {G : Setting} {T : Signer G} : Call T → Bool | .take .. => true | _ => false
def One : Prop := ∀ G (T : Signer G) k C' ld cost (b c d : ℕ) (A : Attacker T), G.W.qG ≤ 1 →
  (∀ i, Law.Calls Call.isLoad (A i) b) → (∀ i, Law.Calls Call.isWork (A i) c) → (∀ i, Law.Calls Call.isTake (A i) d) →
  Costs k C' ld 0 cost A (single G k b c d)
def Under (p : Route) : Prop := ∀ G b c d, 80 * G.W.qRun + b + c + d ≤ 2 ^ 64 → single G (p.width G) b c d ≤ 2 ^ 60 * keyed G
def OneThrough (p : Route) : Prop := One ∧ Under p
def OneClaims : Prop := OneThrough Bound.tested
end Rime.Estimates.Repair.Costs
