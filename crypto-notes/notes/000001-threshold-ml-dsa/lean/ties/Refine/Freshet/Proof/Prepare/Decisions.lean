import Refine.Freshet.Proof.Prepare.Decisions.Echo
import Refine.Freshet.Proof.Prepare.Decisions.Show
import Refine.Freshet.Proof.Prepare.Decisions.Open
/-! # Rounds 5 to 8 of a party -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem decisions (O : Oracles) (g : Group) : Decisions O g := fun _ U req hq =>
  ⟨Decide.echo_deal_spec U req hq, Decide.spares_step_spec U req,
    fun x hx => ⟨Decide.show_spec U req x hx, Decide.echo_plan_spec U req hq x hx⟩, Decide.open_spec U req,
    fun _ S h => plan_decode_spec U.wide U.group h S req, fun π _ sid sorted ds => plan_keys_spec U.at π sid sorted ds req⟩

end Refine.Freshet.Prepare
