import MoulinUnaided.Proof.Whole.Flat.WideRowLine
import MoulinUnaided.Proof.Whole.Flat.WideRowSeen
namespace MoulinUnaided.Whole.Real.Solvers
open Moulin.Engine
theorem shown : Shown :=
  have := Fact.mk CrsLayer.passing
  ⟨rows, fun _ _ l k last => ⟨sent_holds l k last, named_holds l k last, housed l k last⟩⟩
end MoulinUnaided.Whole.Real.Solvers
