import Nesting.Honest
import Nesting.Vector
import Nesting.Anchors
/-!
# The merge proof as a type that nests

Kit.sys is the system of two types, the small leaf and the node, for any row system whose gates hold a permutation and whose
slots fit the shape of Check. Tow.sys is that system on Keccak-p[1600, 12] at the parameters of Appendix A.
-/
namespace TapeTheorems.Nesting.Statements
open CompiledLine
/-- (L), (N) and (Wt), with nothing assumed about Check. -/
alias types_meet := Kit.sys_ok
alias weights_meet := Kit.weights
/-- Bit solutions of a slot have valid words; those of the leaf give witnesses. -/
alias slot_sound := Kit.slot_sound
alias leaf_sound := Kit.leaf_sound
/-- Honest provers pass Check at all challenges, and every tree of merges within the caps can be built, if some nonce passes. -/
alias leaf_complete := Kit.leaf_complete
alias merge_complete := Kit.merge_complete
alias any_depth := Kit.tower
/-- The finders for digests win only with a collision of h, truncated. -/
alias finders_collide := Kit.finders
/-- The step of Lemma S1; a merger can keep an anchor, or lift it along a path. -/
alias anchors_sound := Fmt.anchors_sound
alias anchors_keep := Fmt.keep
alias anchors_lift := Fmt.lift
/-- The instance: fields, 1,509 + 16 calls, the permutation, the round errors and the bound. -/
alias fields_exist := tow_exists
alias keccak_calls := Tow.calls
alias keccak_perm := Tow.perm_eq
alias keccak_sponge := Tow.sponge
alias keccak_vector := vector
alias keccak_errors := Tow.errors
alias keccak_types_meet := Tow.types_meet
alias setting_one := Tow.setting_one
alias setting_one_numbers := Tow.numbers
alias setting_one_shapes := Tow.shapes
/-- The hypotheses on the experiment hold for an honest prover of a leaf; the settings of the simplest case and of the variant hold as well. -/
alias honest_experiment := Tow.honest
alias simplest_setting := Tow.simple_ok
alias no_integers_setting := Tow.free_ok
#print axioms types_meet
#print axioms weights_meet
#print axioms slot_sound
#print axioms leaf_sound
#print axioms leaf_complete
#print axioms merge_complete
#print axioms any_depth
#print axioms finders_collide
#print axioms anchors_sound
#print axioms anchors_keep
#print axioms anchors_lift
#print axioms fields_exist
#print axioms keccak_calls
#print axioms keccak_perm
#print axioms keccak_sponge
#print axioms keccak_vector
#print axioms keccak_errors
#print axioms keccak_types_meet
#print axioms setting_one
#print axioms setting_one_numbers
#print axioms setting_one_shapes
#print axioms honest_experiment
#print axioms simplest_setting
#print axioms no_integers_setting
end TapeTheorems.Nesting.Statements
