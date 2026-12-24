import MoulinMajority.Counted.Kept.Proof.ControlMeet
import MoulinMajority.Counted.Kept.Proof.SoundCarry
/-! # Controls on the clause for kept states

True tables exist and fit the lent shapes, also through each lane. Each carry exists under its cap, and a block pays
for each lane. What is read at an end follows from what fin reads and pays for. A step and tab make no call. A lane
past r, of the wrong side, or with other blocks than its string is refused, and so is a read by a digest at a long key
or of narrow cells. Routines that pass their string on meet Chained and Picked, and an end that leaves the kept blocks
out fails. No control covers the fees of 1,600 and 3,200 units, the digest and the second copy of a table, the numbers
of takes and ends, or the premises of Kept/Forgery. -/
namespace MoulinMajority.Counted.Kept
theorem controls :
    type_of% @Sound.lanes_fit ∧
    type_of% @Sound.lends_stands ∧
    type_of% @Sound.bare_value ∧
    type_of% @Sound.tab_holds ∧
    type_of% @Sound.carry_holds ∧
    type_of% @Control.nested_refused ∧
    type_of% @Sound.end_traced ∧
    type_of% @Sound.pick_traced ∧
    type_of% @Control.lane_drop ∧
    type_of% @Control.headed_key ∧
    type_of% @Control.grown_key ∧
    type_of% @Control.lane_calls ∧
    type_of% @Control.layout_one ∧
    type_of% @Control.layout_prefix ∧
    type_of% @Control.layout_counts ∧
    type_of% @Control.strings_eq ∧
    type_of% @Control.lane_named ∧
    type_of% @Control.lane_wired ∧
    type_of% @Control.step_no_call ∧
    type_of% @Control.wrong_blocks ∧
    type_of% @Control.read_short ∧
    type_of% @Control.read_narrow ∧
    type_of% @Control.no_code ∧
    type_of% @Control.cheat_void ∧
    type_of% @Control.lane_pays ∧
    type_of% @Control.forward_chained ∧
    type_of% @Control.own_chained ∧
    type_of% @Control.forgets_blocks ∧
    type_of% @Control.forward_picked :=
  ⟨@Sound.lanes_fit, @Sound.lends_stands, @Sound.bare_value, @Sound.tab_holds, @Sound.carry_holds,
    @Control.nested_refused, @Sound.end_traced, @Sound.pick_traced, @Control.lane_drop, @Control.headed_key,
    @Control.grown_key, @Control.lane_calls, @Control.layout_one, @Control.layout_prefix, @Control.layout_counts,
    @Control.strings_eq, @Control.lane_named, @Control.lane_wired, @Control.step_no_call, @Control.wrong_blocks,
    @Control.read_short, @Control.read_narrow, @Control.no_code, @Control.cheat_void, @Control.lane_pays,
    @Control.forward_chained, @Control.own_chained, @Control.forgets_blocks, @Control.forward_picked⟩
end MoulinMajority.Counted.Kept
