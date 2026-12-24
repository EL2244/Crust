import MoulinMajority.Sealed.Identify.Witness.Met
import MoulinMajority.Sealed.Identify.Witness.Run
import MoulinMajority.Sealed.Identify.Witness.Intrude
import MoulinMajority.Sealed.Identify.Witness.Pair
import MoulinMajority.Sealed.Identify.Witness.SilentOccurs
/-! # The witnesses for identification under the sealed layer -/
namespace MoulinMajority.Sealed.Identify.Witness
theorem readable : Readable := fun _ => reads_all
theorem premises_met : Met := met
theorem false_tag_pairs : Pairs := pairs
theorem honest_run : Passes := passes
theorem pair_from_handed_tags : Paired := paired
theorem blame_by_replay : Replayed := replayed
theorem empty_finding : Unnamed := unnamed
theorem empty_finding_occurs : SilentOccurs := silent_occurs unnamed
theorem other_inputs_break : Intruded := intruded
theorem other_inputs_same_game : SameGame := same_game
end MoulinMajority.Sealed.Identify.Witness
