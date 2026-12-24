import Refine.Yedoma.Witness.Clear
import Refine.Yedoma.Witness.Holder
import Refine.Yedoma.Witness.Laws
import Refine.Yedoma.Witness.Record
import Refine.Yedoma.Proof.Builder.Clear
import Refine.Yedoma.Proof.Builder.Tracks
/-! # Tracks and Clear are met -/
noncomputable section
namespace Refine.Yedoma.Witness
open yedoma

attribute [local instance] engine in
/-- The code's program on the engine of nets tracks the calls of the circuits, and these have a reading in the clear. -/
theorem gates_met (W : SeedEngine.Words64) (V : Values) :
    Tracks gates.Builder.Insts.YedomaGatesGatesWirePublic Builder.gates IsBuilder ∧ Clear Builder.gates (reading sight V) :=
  ⟨(Proof.builderFollows W).1, Proof.builderClear sight V builds⟩

end Refine.Yedoma.Witness
