import Refine.SeedEngine.Proof.Rings.Send
import Refine.SeedEngine.Proof.Rings.Open
import Refine.SeedEngine.Proof.Primes.Terms
/-! # The claims on forms, terms and bundles modulo 2^n and P, on the words of the store -/
namespace Refine.SeedEngine.Batch.Words

theorem ringForms_holds : RingForms := Rings.ringForms_holds
theorem weighsL_holds : WeighsL := Rings.weighsL_holds
theorem ringSizes_holds : RingSizes := Rings.ringSizes_holds
theorem sendsRings_holds : SendsRings := Rings.sendsRings_holds
theorem opensRings_holds : OpensRings := Rings.opensRings_holds
theorem termsP_holds : TermsP := Primes.termsP_holds

end Refine.SeedEngine.Batch.Words
