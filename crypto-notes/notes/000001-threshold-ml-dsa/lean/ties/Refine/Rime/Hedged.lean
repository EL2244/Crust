import Refine.Rime.Main
import Refine.Rime.Witness.Hedged
import Rime.Hedge.Main
/-! # The bounds on forgery for the crate rime hold for a host that hedges the salt -/
namespace Rime.Tie
/-- The hedge before each Commit costs four units of the bound with numbers. -/
theorem hedgedSalt : Hedged.Claim := fun h =>
  have c := Hedged.carries (refines.1 h).1; ⟨c, Hedged.bounded c Hedge.Main.numbers⟩
/-- At toy functions an honest session under this host ends in a signature with a chance above zero. -/
theorem hedgedSigns : Witness.Hedged.Runs := Witness.Hedged.runs fun h => (refines.1 h).1
end Rime.Tie
