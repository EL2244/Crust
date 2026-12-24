import Aggregate.Unregistered.Statement.Circuit
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Built.Any Aggregate.Iop.Fidelity.Shown.Any
/-! # The inner game as an event among calls of the inner hash -/
noncomputable section
namespace Aggregate.Unregistered
open Aggregate.Iop Aggregate.Form

/-- **A winner of the inner game,** classical or quantum, meets the event that `IdealHash` prices, among calls that are rooted at the
salts of the list, the identifier and the table, as in `Built.OnCalls`. On the fixed hash this term has no reduction. -/
def OnCalls : Prop := ∀ ts key file P b S (Z : (form (fixed ts key file P) b S).Player _), Premises ts key file P →
  Form.inner Z ≤ Z.wins fun h y => let o : Sub := y.sub; let A := challenge ts key file P h.table o y.wit y.pair
    y.Passes h ∧ Rooted (saltIn (salted (o.salt (o.leaf y.pair)))) (saltIn (salted o.id)) (saltOf ts) A ∧ Bad key file (asked limbs A)
end Aggregate.Unregistered
