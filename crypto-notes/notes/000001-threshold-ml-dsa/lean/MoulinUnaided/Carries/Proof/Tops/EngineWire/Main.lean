import MoulinUnaided.Carries.Proof.EngineWire.Ideal
import MoulinUnaided.Carries.Proof.EngineWire.MidMove
import MoulinUnaided.Carries.Proof.EngineWire.Outer
import MoulinUnaided.Carries.Proof.EngineWire.Parts
import MoulinUnaided.Carries.Proof.EngineWire.Real
import MoulinUnaided.Carries.Proof.EngineWire.Whole
import MoulinUnaided.Carries.Proof.SharedDrawn
import MoulinUnaided.EngineWire.Main
/-! # The theorems on the engine on real messages -/
namespace MoulinUnaided

theorem engine_wire_compilesC : EngineWire.CompilesC := EngineWire.compiles_ofC (EngineWire.realsC committed_tosses)
  (EngineWire.middleC EngineWire.shapesC EngineWire.neversC EngineWire.plants) EngineWire.idealsC
theorem engine_wire_realizesC : EngineWire.RealizesC := EngineWire.realizes_ofC engine_wire_compilesC matrix_names Engine.claimSharedDrawnC
theorem padded_realizesC : EngineWire.PaddedRealizesC := EngineWire.padded_realizesC engine_wire_realizesC
theorem realizes_by_partsC : EngineWire.RealizesByPartsC := EngineWire.realizesByPartsC engine_wire_compilesC engine_wire_realizesC
theorem whole_realizesC : EngineWire.WholeRealizesC := EngineWire.wholeRealizesC realizes_by_partsC
end MoulinUnaided
