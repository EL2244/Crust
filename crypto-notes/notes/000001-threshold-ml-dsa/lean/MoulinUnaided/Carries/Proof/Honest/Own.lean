import MoulinUnaided.Carries.Proof.Honest.OwnLines
import MoulinUnaided.Carries.Proof.Honest.OwnShape
import MoulinUnaided.Carries.Proof.Honest.Plan
import MoulinUnaided.Proof.EngineWitness.Own
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset MoulinUnaided.Engine.Witness.Mine

theorem ownRC : OwnRC := fun _ _ _ _ c _ _ hr _ h =>
  ⟨shapedC h hr (In_gamma c), item1C h, item2C h, trivial, item4C h,
    fun i hi => read_eqC h (i := 0) (s := .ph i) ⟨rfl, hi⟩, trivial, linesC h, lk_eqC h⟩
end MoulinUnaided.Engine.Witness
