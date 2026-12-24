import Rust.Proof.Math.Bytes64

/-! The lemmas of the Verus module std_specs. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_be64_round_trip (v : u64) (b : Seq u8) (i : Int)
    (h1 : 0 ≤ i)
    (h2 : i + 8 ≤ (Seq.len b : Int))
    (h3 : Seq.index b i = be64_byte v 0)
    (h4 : Seq.index b (i + 1) = be64_byte v 1)
    (h5 : Seq.index b (i + 2) = be64_byte v 2)
    (h6 : Seq.index b (i + 3) = be64_byte v 3)
    (h7 : Seq.index b (i + 4) = be64_byte v 4)
    (h8 : Seq.index b (i + 5) = be64_byte v 5)
    (h9 : Seq.index b (i + 6) = be64_byte v 6)
    (h10 : Seq.index b (i + 7) = be64_byte v 7) :
    be64_at b i = v := by
  let b0 : u8 := Seq.index b i
  let b1 : u8 := Seq.index b (i + 1)
  let b2 : u8 := Seq.index b (i + 2)
  let b3 : u8 := Seq.index b (i + 3)
  let b4 : u8 := Seq.index b (i + 4)
  let b5 : u8 := Seq.index b (i + 5)
  let b6 : u8 := Seq.index b (i + 6)
  let b7 : u8 := Seq.index b (i + 7)
  have h11 : asU 64 (b0.toNat : Int) <<< 56 ||| asU 64 (b1.toNat : Int) <<< 48 ||| asU 64 (b2.toNat : Int) <<< 40 ||| asU 64 (b3.toNat : Int) <<< 32 ||| asU 64 (b4.toNat : Int) <<< 24 ||| asU 64 (b5.toNat : Int) <<< 16 ||| asU 64 (b6.toNat : Int) <<< 8 ||| asU 64 (b7.toNat : Int) = v := by
    have h12 : b0 = asU 8 ((v >>> 56).toNat : Int) := by grind [vd]
    have h13 : b1 = asU 8 ((v >>> 48 &&& 0xff#64).toNat : Int) := by grind [vd]
    have h14 : b2 = asU 8 ((v >>> 40 &&& 0xff#64).toNat : Int) := by grind [vd]
    have h15 : b3 = asU 8 ((v >>> 32 &&& 0xff#64).toNat : Int) := by grind [vd]
    have h16 : b4 = asU 8 ((v >>> 24 &&& 0xff#64).toNat : Int) := by grind [vd]
    have h17 : b5 = asU 8 ((v >>> 16 &&& 0xff#64).toNat : Int) := by grind [vd]
    have h18 : b6 = asU 8 ((v >>> 8 &&& 0xff#64).toNat : Int) := by grind [vd]
    have h19 : b7 = asU 8 ((v &&& 0xff#64).toNat : Int) := by grind [vd]
    rw [h12, h13, h14, h15, h16, h17, h18, h19]
    simp only [asU8_and, asU8_top, asU64_u8]
    exact join_be v
  assumption

end FrodoAsm.Verus.Kem
