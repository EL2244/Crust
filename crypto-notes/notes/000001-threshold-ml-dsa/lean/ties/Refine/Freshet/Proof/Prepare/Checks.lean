import Refine.Freshet.Proof.Prepare.Checks.Invite
import Refine.Freshet.Proof.Prepare.Checks.Judge
/-! # The coordinator up to the first decision -/
noncomputable section
namespace Refine.Freshet.Prepare
open Spec

theorem checks (O : Oracles) (g : Group) : Checks O g := fun _ U =>
  ⟨fun rs => ⟨Check.lives_spec U.group rs, Check.relay_spec U.group rs, fun sh ls fit =>
    Check.new_spec ⟨U.wide, U.runs, U.group, fit⟩ rs sh ls⟩, fun _ hx =>
    ⟨fun hb i a b => ⟨Check.take_spec U hx hb i a b, fun l => Check.fits_spec U hx hb i l a, Check.judge_spec U hx hb i a⟩,
      fun i hi => ⟨Check.joined_spec hx i hi, Check.front_spec hx i hi, Check.leave_out_spec hx i hi⟩, Check.count_spec U hx⟩⟩

end Refine.Freshet.Prepare
