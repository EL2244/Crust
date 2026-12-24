import Moulin.Proof.Gadgets
/-! # The theorems on signs, trits and the key -/
namespace Moulin

theorem sign_uniform : Gadgets.Sign := Gadgets.sign
theorem trit_uniform : Gadgets.Trit := Gadgets.trits
theorem key_standard : Gadgets.Key := Gadgets.key
theorem gadgets : Gadgets.Claim := ⟨sign_uniform, trit_uniform, key_standard⟩
end Moulin
