import Rep3.Spec.Keccak
import Test.Prims
/-! The hash with which the test vectors are checked, against SHAKE of FIPS 202 and against `shakeHash`. -/
namespace Faest.Rep3.Keccak.Vectors

def message (n : Nat) : Bits := (List.range n).flatMap fun i => toBits (BitVec.ofNat 8 (7 * i + 3))

open Standards.Fips202 in
#guard [(0, 32), (37, 32), (135, 16), (136, 16), (167, 16), (168, 16), (200, 200)].all fun (n, d) =>
  Test.unpackBits (Test.shake 168 (Test.packBits (message n)) d) = (SHAKE128 (message n) (8 * d)).toList ∧
  Test.unpackBits (Test.shake 136 (Test.packBits (message n)) d) = (SHAKE256 (message n) (8 * d)).toList
#guard shakeHash 1088 ⟨.H5, message 36⟩ = Test.shakeRO 128 1088 ⟨.H5, message 36⟩
example : ∀ t, domain t = (Test.tagByte t).toBitVec := by intro t; cases t <;> rfl

end Faest.Rep3.Keccak.Vectors
