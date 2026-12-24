import Block.Active.Proof.Game.Figure
import Block.Active.Proof.Game.Sides
import Block.Active.Proof.Game.GameCalls
import MoulinUnaided.Active.Main
/-! # The theorems on blocks with the engine on real messages, exchanged keys and an active network -/
set_option maxRecDepth 8000
namespace MoulinBlock.Active.Main
open Common.Channels MoulinUnaided MoulinBlock.EngineWire

theorem names : Names := Join.names
theorem wire_compiles : Compiles := Join.wire_compiles
theorem wire_realizes : EngineWire.Realizes := Join.wire_realizes
theorem wire_figure : EngineWire.Figure := Join.wire_figure
theorem pad_laid : Laid := Join.pad_laid
theorem pads_cancel : Cancels := Join.pads_cancel
theorem few_pads : FewPads := Join.few_pads
theorem real_pads : EngineWire.Pads := Join.real_pads
theorem pads_compile : PaddedCompiles := Join.pads_compile
theorem pads_realize : PaddedRealizes := Join.pads_realize
theorem parts_act_alike : ActAlike := Join.parts_act_alike
theorem realizes_by_parts : RealizesByParts := Join.realizes_by_parts
theorem whole_realizes : WholeRealizes := Join.whole_realizes
theorem forgets : Forgets := Join.forgets
theorem apart_compiles : EngineWire.Apart.Compiles := Join.apart_compiles
theorem apart_moves : EngineWire.Apart.SameMoves := Join.apart_moves
theorem net_to_scheme : NetToScheme := netToScheme
attribute [local irreducible] Common.Law.Calls Counted
theorem net_counts : NetCounted := @netCounted
theorem to_scheme [Block.Joined.Params] : ToScheme := toScheme crossed_keys named_readers forgets apart_realizes
  (@onBoard .small Block.Joined.noName apart_same_calls) (asking apart_same_calls) apart_compiles apart_moves net_to_scheme
theorem counts [Block.Joined.Params] : Counted := counted apart_same_calls Join.apart_moves @net_counts
theorem draws [Block.Joined.Params] : Draws := Active.draws apart_same_calls apart_moves
theorem solvers [Block.Joined.Params] : Solvers := Active.solvers crossed_solvers
theorem same_key : SameKey := @sameKey .small
attribute [local irreducible] Common.Channels.readGame in
theorem own_side : OwnSide := @sides_fit .small named_readers Join.forgets
theorem refusals : Refusals := keeps_rules
theorem secure : Lines :=
  ⟨⟨@Active.secure .small (@to_scheme .small) (@counts .small) _ _ Block.Refused.Proof.lines.1.1, @Active.secure .small (@to_scheme .small) (@counts .small) _ _ Block.Refused.Proof.lines.1.2⟩,
    @Active.secure .large (@to_scheme .large) (@counts .large) _ _ Block.Refused.Proof.lines.2.1, @Active.secure .large (@to_scheme .large) (@counts .large) _ _ Block.Refused.Proof.lines.2.2⟩
theorem figure : Active.Figure :=
  ⟨@inNumbers .small (@to_scheme .small) (@counts .small) crossed_priced crossed_numbers _ _ _ 1.06 _ _ Block.Refused.Proof.lines.1.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
  @inNumbers .large (@to_scheme .large) (@counts .large) crossed_priced crossed_numbers _ _ _ 1.09 _ _ Block.Refused.Proof.lines.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
set_option exponentiation.threshold 300 in
theorem room : Room := by norm_num [Room, AtCaps]
end MoulinBlock.Active.Main
