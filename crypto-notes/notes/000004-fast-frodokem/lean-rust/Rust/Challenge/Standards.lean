import Rust.Gen.Kem
import Spec.Frodo

/-! # AES-128 and SHAKE of the transcription are those of note 000014, without proof -/

open FrodoAsm FrodoAsm.Verus Standards

namespace FrodoRust.Challenge

def AES_128 : Prop := ∀ [Unspecified] (key input : List (BitVec 8)), key.length = 16 → input.length = 16 →
  Kem.aes key input = (Fips197.AES_128 (Frodo.as_block input) (Frodo.as_block key)).toList

def SHAKE128 : Prop := ∀ [Unspecified] (m : List (BitVec 8)) (n : Nat), Verus.shake128 m n = Frodo.shake128 m n

def SHAKE256 : Prop := ∀ [Unspecified] (m : List (BitVec 8)) (n : Nat),
  Kem.shake256 m n = (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb m) (8 * n))).toList

end FrodoRust.Challenge
