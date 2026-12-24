import Refine.RangeKeys.Proof.DecideKey
/-! # Rounds 5 to 9 of key generation -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem decisions (O : Oracles) (g : Group) : Decisions O g := fun _ U req =>
  ⟨echo_deal_spec U req, spares_spec U req, echo_plan_spec U req, open_plan_spec U req, vouch_spec U req⟩

end Refine.RangeKeys
