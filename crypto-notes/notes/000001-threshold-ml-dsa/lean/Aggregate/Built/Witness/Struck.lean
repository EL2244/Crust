import Aggregate.Built.Statement.OnCalls
/-! # The last term of `OnCalls` counts passing candidates on bad calls alone -/
namespace Aggregate.Built
open Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Built (asked)

/-- A candidate counts only if it passes the inner game's tests and the calls under its challenge are bad. -/
theorem struck_needs (F₀ file P sol b S h y) (w : Struck F₀ file P sol b S h y) :
    y.Passes h ∧ Bad F₀ file (asked limbs (challenge F₀ file P sol h.table y.sub y.wit y.pair)) := ⟨w.1, w.2.2⟩
end Aggregate.Built
