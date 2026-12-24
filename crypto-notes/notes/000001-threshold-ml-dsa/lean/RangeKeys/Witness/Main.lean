import RangeKeys.Witness.Lax
import RangeKeys.Witness.ListsRun
import RangeKeys.Witness.Steady
import RangeKeys.Witness.SteadyBinds
import RangeKeys.Witness.Root
import RangeKeys.Witness.HashedRoot
import RangeKeys.Witness.Shapes
import RangeKeys.Witness.HashedRun
import RangeKeys.Witness.HashedShapes
/-! # Range keys: witnesses and controls -/
namespace RangeKeys.Witness
theorem premises_met : Met := met
theorem shares_decode : Decodes := decodes
theorem honest_run : HonestRun := honestRun
theorem overrun_forges : Overrun := overrun_wins
theorem lax_vouch : LaxVouch := laxVouch
theorem some_sign : SomeSign := someSign
theorem quorums_split : Splits := splits
theorem too_few_lots : TooFew := tooFew
theorem responses_leak : Leaks := leaks
theorem late_offset : LateOffset := lateOffset
theorem lists_met : Lists.Met := Lists.Control.met
theorem unsound_list : Lists.Unsound := Lists.Control.unsound
theorem terms_needed : Lists.TermsNeeded := Lists.Control.termsNeeded
theorem echoes_alone : Lists.EchoesAlone := Lists.Control.echoesAlone
theorem list_run : Lists.Reaches := Lists.Run.reaches
theorem list_signs : Lists.Signs := Lists.Run.signs
theorem calm_is_quiet : Drive.CalmIsQuiet := Drive.calmIsQuiet
theorem list_lively : Lists.Lively := Lists.Run.lively
theorem unbound_keys : Lists.Unbound := Lists.Run.unbound
theorem guard_needed : GuardNeeded := guardNeeded
theorem policy_needed : ListsRoot.Control.PolicyNeeded := ListsRoot.Control.policyNeeded
theorem hashed_root_met : HashedRoot.Control.Met := HashedRoot.Control.met
theorem hashed_policy_needed : HashedRoot.Control.PolicyNeeded := HashedRoot.Control.policyNeeded
theorem foreign_passes : HashedRoot.Control.ForeignPasses := HashedRoot.Control.foreignPasses
theorem steady_signs : SteadySigns := steadySigns
theorem steady_binds : SteadyBinds := steadyBinds
theorem lax_at_rows : LaxAtRows := laxAtRows
theorem run_at_rows : RunAtRows := runAtRows
theorem shapes_met : Shapes.Met := Shapes.Witnessed.met
theorem shapes_unbound : Shapes.Unbound := Shapes.Witnessed.unbound
theorem hashed_odds : Hashed.Play.Agrees := Hashed.Play.agrees
theorem hashed_unbound : Hashed.Play.Unbound := Hashed.Play.unbound
theorem hashed_borrowed : Hashed.Play.Borrowed := Hashed.Play.borrowed
theorem hashed_steady : Hashed.Play.SteadyMeets := Hashed.Play.steadyMeets
theorem hashed_terms : Hashed.Play.TermsNeeded := Hashed.Play.termsNeeded
theorem hashed_clashes : Hashed.Play.Clashes := Hashed.Play.clashes
theorem hashed_opens : Hashed.Play.Opens := Hashed.Play.opens_name
theorem hashed_run : Hashed.Play.Reaches := Hashed.Play.reaches
theorem hashed_signs : Hashed.Play.Signs := Hashed.Play.network_signs
theorem hashed_run_at_rows : Hashed.Play.RunAtRows := Hashed.Play.runAtRows
theorem hashed_plain_run : Hashed.Play.PlainRun := Hashed.Play.plainRun
theorem hashed_sized : Hashed.Play.Sized := Hashed.Play.sized
theorem hashed_shapes_met : HashedShapes.Play.Met := HashedShapes.Play.met
theorem hashed_shapes_unbound : HashedShapes.Play.Unbound := HashedShapes.Play.unbound
theorem hashed_shapes_run : HashedShapes.Play.Reaches := HashedShapes.Play.reaches
theorem hashed_shapes_signs : HashedShapes.Play.Signs := HashedShapes.Play.network_signs
theorem hashed_shapes_run_at_rows : HashedShapes.Play.RunAtRows := HashedShapes.Play.runAtRows
end RangeKeys.Witness
