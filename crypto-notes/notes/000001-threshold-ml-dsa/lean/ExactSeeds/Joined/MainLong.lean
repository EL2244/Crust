import ExactSeeds.Joined.Witness.LongMet
/-! # The claims on long streams from a cipher, with an instance -/
namespace ExactSeeds.Joined

theorem cipher_by_use : CipherByUse := Proof.cipherByUse
theorem cipher_calls : CipherCalls := Proof.cipherCalls
theorem long_enough : LongEnough := Proof.longEnough
theorem cipher_met : CipherMet := Witness.cipherMet
theorem three_parts : ThreeParts := Witness.threeParts
end ExactSeeds.Joined
