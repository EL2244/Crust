import MoulinHelped.Release.Proof
/-! # The theorems on conditional release -/
namespace MoulinHelped.Release
theorem releases : Claim := Proof.claim
theorem apart : Apart := Proof.apart
theorem at_size : AtSize := Proof.atSize
theorem honest : Honest := Proof.honest
theorem no_factor : NoFactor := Proof.noFactor
theorem known_key : KnownKey := Proof.knownKey
theorem one_mask : OneMask := Proof.oneMask
theorem guess : Guess := Proof.guess
end MoulinHelped.Release
