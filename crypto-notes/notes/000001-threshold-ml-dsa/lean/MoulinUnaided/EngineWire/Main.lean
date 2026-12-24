import MoulinUnaided.Proof.EngineWire.MidMove
import MoulinUnaided.Proof.EngineWire.Real
import MoulinUnaided.Proof.EngineWire.Toss
import MoulinUnaided.Proof.EngineWire.Names
import MoulinUnaided.Proof.EngineWire.Ideal
import MoulinUnaided.Proof.EngineWire.Outer
import MoulinUnaided.Proof.EngineWire.Whole
import MoulinUnaided.Proof.EngineWire.Parts
import MoulinUnaided.Proof.EngineWire.Pads
import MoulinUnaided.Proof.EngineSharedDrawn
/-! # The theorems on the engine on real messages -/
namespace MoulinUnaided

theorem echo_tags : EngineWire.Tags.Claim := EngineWire.Tags.claim
theorem encrypted_points : EngineWire.Seals.Claim := EngineWire.Seals.claim
theorem committed_tosses : EngineWire.Tosses.Claim := EngineWire.Tosses.claim
theorem matrix_names : EngineWire.Names := EngineWire.names
theorem engine_wire_compiles : EngineWire.Compiles := EngineWire.compiles_of (EngineWire.reals committed_tosses)
  (EngineWire.middle EngineWire.shapes EngineWire.nevers EngineWire.plants) EngineWire.ideals
theorem engine_wire_realizes : EngineWire.Realizes := EngineWire.realizes_of engine_wire_compiles matrix_names Engine.claimSharedDrawn
theorem engine_wire_figure : EngineWire.Figure := EngineWire.figure
theorem pad_laid : EngineWire.Laid := EngineWire.laid
theorem pads_cancel : EngineWire.Cancels := EngineWire.cancels
theorem few_pads : EngineWire.FewPads := EngineWire.fewPads
theorem real_pads : EngineWire.Pads := EngineWire.pads
theorem padded_compiles : EngineWire.PaddedCompiles := EngineWire.padded_compiles engine_wire_compiles
theorem padded_realizes : EngineWire.PaddedRealizes := EngineWire.padded_realizes engine_wire_realizes
theorem tables_by_parts : EngineWire.Parts.Claim := EngineWire.Parts.claim
theorem parts_act_alike : EngineWire.ActAlike := EngineWire.actAlike
theorem realizes_by_parts : EngineWire.RealizesByParts := EngineWire.realizesByParts engine_wire_compiles engine_wire_realizes
theorem whole_realizes : EngineWire.WholeRealizes := EngineWire.wholeRealizes realizes_by_parts
end MoulinUnaided
