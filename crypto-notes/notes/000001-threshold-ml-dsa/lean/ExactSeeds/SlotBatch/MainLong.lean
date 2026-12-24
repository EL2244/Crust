import ExactSeeds.SlotBatch.Witness.LongMet
/-! # The claims on long streams from a cipher on slots, with an instance -/
namespace ExactSeeds.SlotBatch

theorem cipherByUse : Joined.CipherByUse := Joined.Proof.cipherByUse
theorem cipherCalls : Joined.CipherCalls := Joined.Proof.cipherCalls
theorem longEnough : Joined.LongEnough := Joined.Proof.longEnough
theorem cipherMet : Joined.CipherMet := Joined.Witness.cipherMet
theorem threeParts : Joined.ThreeParts := Joined.Witness.threeParts
end ExactSeeds.SlotBatch
