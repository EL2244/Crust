import Refine.SeedEngine.Proof.Prime.Lists
import Refine.SeedEngine.Proof.Prime.Star
/-! # The claims on prime.rs -/
noncomputable section
namespace Refine.SeedEngine.Proof

theorem inP_holds : InP := ⟨primeP_spec, reduceP_spec, mulP_spec,
  fun a b ha => ⟨fun hb => ⟨addP_spec a b ha hb, subP_spec a b ha hb⟩, powerP_spec a b ha, inverseP_spec a ha, downP_spec a ha⟩, upP_spec,
  fun U j hj => ⟨phiP_spec U j hj, lagrangeP_spec U j hj⟩, starP_spec⟩
theorem inSix_holds : InSix := ⟨defaultSix_spec, ofSix_spec, elementsP_spec,
  fun a b c ha hb hc => ⟨plusSix_spec a b ha hb, minusSix_spec a b ha hb, timesSix_spec a b ha hb, scaleSix_spec a c ha hc⟩⟩

end Refine.SeedEngine.Proof
