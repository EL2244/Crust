import Rime.Counted.Kept.Proof.Claims.Narrow
import Rime.Counted.Kept.Proof.Controls.More
import Rime.Counted.Kept.Proof.Library.SoundCarry
/-! # Controls on the clause Chained

Each part names one control, and no control builds gates. These rules have no control: the fee of 1,600 units as a
bound for a copy, the numbers in takes and ends, paying them twice, the chains' text, the place of the cap, the price
of a marked query by its chain, the quantum row, the reach of the link, the lane below for forgery, and each premise
of Rime.Counted.Kept.Claim. No part shows that a chain meets the clause. -/
open Rime.Counted.Kept.Library
namespace Rime.Counted.Kept
/-- In order: values under tables agree with the circuit and lie in the laid shapes; in each state where Quick and Wired
hold, the link compares a value at each string; true tables exist and fit the lanes; the carry exists under its cap;
ratios at each event give the ratio of the sums; the costs with chains give those without; a step makes no call; a
call on a lane needs the lane, has its kind and pays for it; and chains that forget a block, merge strings, lack a
needed lane or keep all blocks fail. -/
theorem controls :
    type_of% @Sound.fixed_eq ∧
    type_of% @Sound.value_seen ∧
    type_of% @Sound.value_holds ∧
    type_of% @Control.true_tables ∧
    type_of% @Control.true_value ∧
    type_of% @Control.link_live ∧
    type_of% @Control.laned_fit ∧
    type_of% @Control.rime_stands ∧
    type_of% @Control.value_agree ∧
    type_of% @Control.lane_calls ∧
    type_of% @Control.lane_whole ∧
    type_of% @Control.through_other ∧
    type_of% @Control.carry_holds ∧
    type_of% @Control.carry_few ∧
    type_of% @Control.carry_bits ∧
    type_of% @Control.end_traced ∧
    type_of% @Sound.events_paid ∧
    type_of% @Fast.narrow ∧
    type_of% @Control.step_mute ∧
    type_of% @Control.step_alone ∧
    type_of% @Control.lane_named ∧
    type_of% @Control.lane_unkept ∧
    type_of% @Control.lane_other_kind ∧
    type_of% @Control.lane_number ∧
    type_of% @Control.block_pays ∧
    type_of% @Control.lane_pays ∧
    type_of% @Control.laned_grows ∧
    type_of% @Control.ends_flat ∧
    type_of% @Control.forgets_fails ∧
    type_of% @Control.parted_fails ∧
    type_of% @Control.below_needed ∧
    type_of% @Control.own_needed ∧
    type_of% @Control.hoard_fails :=
  ⟨@Sound.fixed_eq, @Sound.value_seen, @Sound.value_holds, @Control.true_tables, @Control.true_value,
    @Control.link_live,
    @Control.laned_fit, @Control.rime_stands, @Control.value_agree, @Control.lane_calls, @Control.lane_whole,
    @Control.through_other, @Control.carry_holds, @Control.carry_few, @Control.carry_bits, @Control.end_traced,
    @Sound.events_paid, @Fast.narrow, @Control.step_mute, @Control.step_alone, @Control.lane_named, @Control.lane_unkept,
    @Control.lane_other_kind, @Control.lane_number, @Control.block_pays, @Control.lane_pays, @Control.laned_grows,
    @Control.ends_flat, @Control.forgets_fails, @Control.parted_fails, @Control.below_needed, @Control.own_needed,
    @Control.hoard_fails⟩
end Rime.Counted.Kept
