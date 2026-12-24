import Refine.Freshet.Witness.Honest.Dealt
import Refine.Freshet.Witness.Honest.Quiet
/-! # The end of an honest run is good -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
variable [Lock] {O : Oracles} {g : Group} {u : Inputs}

theorem good (h : (runOf O g u).Vouches) : (runOf O g u).ended.Good O g u :=
  ⟨passed h, (facts h.toDeals).shows, dealt_as h.toDeals, fun hr _ _ => quiet_signs h.toDeals hr⟩
omit [Lock] in
theorem honestRun : HonestRun := fun _ _ _ hs hf => ran hs hf (A := False) (fun _ _ h _ => h) False.elim good

end Refine.Freshet.Prepare.Honest
