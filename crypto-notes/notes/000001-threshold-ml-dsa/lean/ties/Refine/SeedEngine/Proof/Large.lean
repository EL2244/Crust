import Refine.SeedEngine.Proof.Large.Lists
import Refine.SeedEngine.Proof.Large.Pads
import Refine.SeedEngine.Proof.Large.Six
/-! # The claims on large.rs -/
noncomputable section
namespace Refine.SeedEngine.Large

theorem inP_holds : InP := ⟨primeP_spec, room_spec, fun x => ⟨reduce_long_spec x, reduceP_spec x⟩, mulP_spec,
  fun a b ha => ⟨fun hb => ⟨addP_spec a b ha hb, subP_spec a b ha hb⟩, powerP_spec a b ha, inverseP_spec a ha⟩,
  fun U j hj => ⟨phiP_spec U j hj, lagrangeP_spec U j hj⟩⟩
theorem inSix_holds : InSix := ⟨defaultSix_spec, ofSix_spec, elementsP_spec, fun a b c ha hb hc =>
  ⟨embedSix_spec c hc, plusSix_spec a b ha hb, minusSix_spec a b ha hb, timesSix_spec a b ha hb, scaleSix_spec a c ha hc⟩⟩

end Refine.SeedEngine.Large
