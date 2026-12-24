import Graupel.Adaptive.Whole.Proof.All
import Graupel.Adaptive.Whole.Proof.NumCosts
/-! # Graupel under adaptive corruption: the claims -/
namespace Graupel.Falls
theorem unforgeable : Adaptive.Unforgeable := (joined hops).1
theorem atRelease : Adaptive.UnforgeableAtRelease := (joined hops).2
theorem atLastMessage : Adaptive.UnforgeableAtLastMessage := fun E F T N A ε q M t l l' e r b =>
  (later E F T N A).trans (atRelease E F T N A ε q M t l l' e r b)
theorem costs : Adaptive.Costs := costs_of fronted imitated Sums.paid
end Graupel.Falls
