import Block.Active.Proof.Apart.Guard
import Block.Active.Proof.Wire.Ordered
import Block.Engine.Proof.SharedDrawn
/-! # The theorems on the engine for blocks on real messages -/
namespace MoulinBlock.EngineWire.Join

theorem names : Names := EngineWire.names
theorem wire_compiles : Compiles := compiles_of (reals MoulinUnaided.EngineWire.Tosses.claim) (middle shapes nevers plants) ideals
theorem wire_realizes : Realizes := realizes_of wire_compiles names Engine.claimSharedDrawn
theorem wire_figure : Figure := figure
theorem pad_laid : Laid := laid
theorem pads_cancel : Cancels := cancels
theorem few_pads : FewPads := fewPads
theorem real_pads : Pads := pads
theorem pads_compile : PaddedCompiles := padded_compiles wire_compiles
theorem pads_realize : PaddedRealizes := padded_realizes wire_realizes
theorem parts_act_alike : ActAlike := actAlike
theorem realizes_by_parts : RealizesByParts := realizesByParts wire_compiles wire_realizes
theorem whole_realizes : WholeRealizes := wholeRealizes realizes_by_parts
theorem forgets : Forgets := EngineWire.forgets
theorem apart_compiles : Apart.Compiles := Apart.compiles
theorem apart_moves : Apart.SameMoves := Apart.sameMoves
end MoulinBlock.EngineWire.Join
