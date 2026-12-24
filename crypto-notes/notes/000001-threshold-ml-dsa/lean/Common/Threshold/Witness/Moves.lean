import Common.Threshold.Proof.FaultMoves
import Common.Threshold.Proof.ResourceMoves
/-! # The game and its faults do what their comments say

Written plays against a toy whose machines show what they get fix the answer to each kind of move, the first states, the
freshness of coins, the bound on corrupt parties, the reach of each fault of machines and what the adversary gains at each ideal resource. -/
namespace Common.Threshold.Witness
theorem runs_interleave_and_start_once : Moves.Runs := Moves.runs
theorem models_cap_no_work : Moves.NoCap := Moves.noCap
theorem game_refuses_by_its_rules_alone : Moves.NoOtherRefusal := Moves.noOtherRefusal
theorem corruption_shows_state_and_ends_steps : Moves.Corruptions := Moves.corruptions
theorem rules_are_read_at_each_move : Moves.Rules := Moves.rules
theorem resources_take_true_callers : Moves.Resources := Moves.resources
theorem first_states_are_the_corrupt_ones : Moves.FirstStates := Moves.firstStates
theorem steps_get_fresh_coins : Moves.FreshCoins := Moves.freshCoins
theorem bound_on_corrupt_parties_is_exact : Moves.Bound := Moves.bound
theorem hidden_draws_are_seen : Moves.Draws := Moves.draws
theorem no_erasure_shows_all_history : Moves.History := Moves.history
theorem restores_reach_each_state : Moves.Restores := Moves.restores
theorem each_coin_can_repeat : Moves.Repeats := Moves.repeats
theorem network_sets_next_coin : Moves.Supplies := Moves.supplies
theorem leaks_show_present_state : Moves.Leaks := Moves.leaks
theorem channels_show_and_delay : Moves.Channels := Moves.channels
theorem log_is_read_by_all : Moves.Ledger := Moves.ledger
theorem computation_waits_for_adversary : Moves.Computation := Moves.computation
end Common.Threshold.Witness
