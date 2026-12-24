import Shared.Games.Gadget.SmGadget
import MoulinUnaided.Proof.EngineWitness.More
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.More
open Classical Finset
variable {G : Setup}
  {t : Moulin.Engine.Task G} {h : Party G}

variable (hh : (honest t.old).head? = some h)
include hh
theorem cast_zero : (cast t)[0]? = some h := by rw [← List.head?_eq_getElem?, cast, List.head?_append, hh]; rfl
end MoulinUnaided.Engine.Witness.More
