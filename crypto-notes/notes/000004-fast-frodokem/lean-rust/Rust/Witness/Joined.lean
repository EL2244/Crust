import Rust.Challenge.Standards
import Rust.Witness.Machine

/-! # What the joins give -/

open FrodoRust Standards

namespace FrodoAsm.Verus.Kem.Witness

variable [Unspecified]

/-- Routines whose calls are runs of the machine meet the contracts. -/
theorem x86_contracts (join : Challenge.X86_CALLS) (h : X86.Claims) (a r s p b permutation address read drawn) :
    @Contracts _ (real X86.Step (.X86 a r s p b) permutation address read drawn) :=
  @join _ (real ..) (x86_calls h a r s p b permutation address read drawn)

theorem arm_contracts (join : Challenge.ARM_CALLS) (h : Arm.Claims) (l s permutation address read drawn) :
    @Contracts _ (real Arm.Step (.Arm l s) permutation address read drawn) :=
  @join _ (real ..) (arm_calls h l s permutation address read drawn)

/-- A block of `A` is AES-128 of FIPS 197 under `seedA`. -/
theorem aes_block (h : Challenge.AES_128) (seed : Seq u8) (l : seed.length = 16) (i j : Int) :
    aes seed (aes_input i j) = (Fips197.AES_128 (Frodo.as_block (aes_input i j)) (Frodo.as_block seed)).toList := by
  have l' : (aes_input i j).length = 16 := by simp [aes_input, Seq.add, Seq.new]
  unfold Challenge.AES_128 at h
  with_reducible exact h _ _ l l'

/-- The hash of every parameter set is SHAKE128 or SHAKE256 of FIPS 202. -/
theorem shake_is (h : Challenge.SHAKE128) (h' : Challenge.SHAKE256) (p : Params) (m : Seq u8) (n : Nat) :
    shake p m n = if p.shake_is_128 then Frodo.shake128 m (n / 8)
      else (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb m) (8 * (n / 8)))).toList := by
  rw [shake, h, h']

end FrodoAsm.Verus.Kem.Witness
