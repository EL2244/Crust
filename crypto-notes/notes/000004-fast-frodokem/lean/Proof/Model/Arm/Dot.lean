import Proof.Model.Word

/-! # The products of SDOT -/

namespace FrodoAsm.Arm

/-- Byte `i` of a word as a signed number. -/
def sbyte {n : Nat} (x : BitVec n) (i : Nat) : Int := (bits_at x (8 * i) 8 : BitVec 8).toInt

/-- The sum of the products of the four signed bytes of two words, modulo `2 ^ 32`. -/
def dot4 (x y : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32
    (sbyte x 0 * sbyte y 0 + sbyte x 1 * sbyte y 1 +
      sbyte x 2 * sbyte y 2 + sbyte x 3 * sbyte y 3)

end FrodoAsm.Arm
