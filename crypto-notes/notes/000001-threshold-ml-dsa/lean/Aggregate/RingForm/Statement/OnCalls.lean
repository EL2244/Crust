import Aggregate.RingForm.Statement.Circuit
/-! # The inner game as an event among calls of the inner hash -/
noncomputable section
namespace Aggregate.RingForm
open Aggregate.Iop Aggregate.Form
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Built (asked)

/-- **A winner of the inner game,** classical or quantum, meets a wide trapdoor or the event that `IdealHash` prices, among
calls that are rooted at the salt of a registered list, as in `Built.OnCalls`. On the fixed hash the last term has no reduction. -/
def OnCalls : Prop := ∀ F₀ file P sol b S (Z : (form (fixed F₀ file P sol) b S).Player _), Premises F₀ file P →
  Form.inner Z ≤ 1 / 2 ^ 2800 + Z.wins fun h y => let A := challenge F₀ file P sol h.table y.sub y.wit y.pair
    y.Passes h ∧ Aggregate.Built.Rooted (Fidelity.Built.saltOf y.sub.salt) A ∧ Bad F₀ file (asked limbs A)
end Aggregate.RingForm
