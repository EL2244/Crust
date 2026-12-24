import Refine.SeedEngine.Witness.Words
/-! # A plan that Program::finish gave -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option maxRecDepth 20000

/-- The plan of the adder in the tests of the crate, for three holders and 300 lanes: sums of bits, claims, loose places and
a link. -/
def adder : Plan where
  terms := ⟨u 3, u 1, .repeat 64#usize 3#u8, .Aes, u 1⟩
  parties := ⟨s 7, s 0, s 7, s 6, true⟩
  nodes := v [
    ⟨.Residue, u 300, u 0, s 4, false, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 0)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 5)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 10)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 15)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 20)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 25)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 30)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 35)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 40)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 45)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 50)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 55)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 60)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 65)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 70)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 75)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 80)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 85)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 90)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 95)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 100)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 105)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 110)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 115)⟩,
    ⟨.Bit, u 300, u 1, s 4, true, u 0, false, .Shown⟩, ⟨.Residue, u 300, u 0, s 0, false, u 0, false, .Given⟩,
    ⟨.Residue, u 300, u 0, s 3, false, u 0, false, .Drawn (u 2) (u 0)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩,
    ⟨.Bit, u 300, u 0, s 3, true, u 0, false, .OfSet (s 4)⟩, ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 38) (u 69)⟩,
    ⟨.Bit, u 300, u 1, s 4, false, u 0, false, .Xor (u 38) (u 48)⟩, ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 69) (u 48)⟩,
    ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 75) (u 48)⟩, ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 0)⟩,
    ⟨.Bit, u 300, u 2, s 0, false, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 1, s 0, true, u 0, false, .Xor (u 74) (u 78)⟩,
    ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 5)⟩, ⟨.Bit, u 300, u 2, s 0, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 40) (u 70)⟩, ⟨.Bit, u 300, u 2, s 0, false, u 0, false, .Xor (u 40) (u 80)⟩,
    ⟨.Bit, u 300, u 2, s 0, false, u 0, false, .Xor (u 70) (u 80)⟩, ⟨.Bit, u 300, u 2, s 0, false, u 0, false, .Xor (u 84) (u 80)⟩,
    ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 10)⟩, ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 300, u 2, s 0, true, u 0, false, .Xor (u 83) (u 87)⟩, ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 15)⟩,
    ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 42) (u 71)⟩,
    ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Xor (u 42) (u 89)⟩, ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Xor (u 71) (u 89)⟩,
    ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Xor (u 93) (u 89)⟩, ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 20)⟩,
    ⟨.Bit, u 300, u 4, s 0, false, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 3, s 0, true, u 0, false, .Xor (u 92) (u 96)⟩,
    ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 25)⟩, ⟨.Bit, u 300, u 4, s 0, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 44) (u 72)⟩, ⟨.Bit, u 300, u 4, s 0, false, u 0, false, .Xor (u 44) (u 98)⟩,
    ⟨.Bit, u 300, u 4, s 0, false, u 0, false, .Xor (u 72) (u 98)⟩, ⟨.Bit, u 300, u 4, s 0, false, u 0, false, .Xor (u 102) (u 98)⟩,
    ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 30)⟩, ⟨.Bit, u 300, u 5, s 0, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 300, u 4, s 0, true, u 0, false, .Xor (u 101) (u 105)⟩, ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 35)⟩,
    ⟨.Bit, u 300, u 5, s 0, false, u 0, false, .Shown⟩, ⟨.Bit, u 300, u 1, s 0, false, u 0, false, .Xor (u 46) (u 73)⟩,
    ⟨.Bit, u 300, u 5, s 0, false, u 0, false, .Xor (u 46) (u 107)⟩, ⟨.Bit, u 300, u 5, s 0, false, u 0, false, .Xor (u 73) (u 107)⟩,
    ⟨.Bit, u 300, u 5, s 0, false, u 0, false, .Xor (u 111) (u 107)⟩, ⟨.Bit, u 300, u 5, s 0, true, u 0, false, .Xor (u 110) (u 114)⟩,
    ⟨.Bit, u 300, u 6, s 0, false, u 0, false, .And (u 81) (u 32)⟩, ⟨.Bit, u 300, u 6, s 0, false, u 0, false, .And (u 90) (u 33)⟩,
    ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Not (u 99)⟩, ⟨.Bit, u 300, u 6, s 0, false, u 0, false, .Xor (u 116) (u 117)⟩,
    ⟨.Bit, u 300, u 3, s 0, false, u 0, false, .Concat (v [(u 118, u 150, u 150), (u 118, u 0, u 150)])⟩,
    ⟨.Bit, u 300, u 6, s 0, false, u 0, false, .Flip (u 120) (u 32)⟩, ⟨.Bit, u 300, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 40)⟩,
    ⟨.Bit, u 300, u 7, s 0, true, u 0, false, .Shown⟩, ⟨.K, u 1, u 0, s 1, false, u 0, false, .Drawn (u 4) (u 0)⟩,
    ⟨.K, u 2, u 0, s 0, false, u 0, true, .Drawn (u 3) (u 45)⟩, ⟨.K, u 1, u 0, s 2, false, u 0, false, .Drawn (u 5) (u 0)⟩,
    ⟨.K, u 2, u 0, s 0, false, u 0, true, .Drawn (u 3) (u 53)⟩, ⟨.K, u 1, u 0, s 4, false, u 0, false, .Drawn (u 6) (u 0)⟩,
    ⟨.K, u 2, u 0, s 0, false, u 0, true, .Drawn (u 3) (u 61)⟩, ⟨.Residue, u 9, u 0, s 4, false, u 0, false, .Drawn (u 0) (u 300)⟩,
    ⟨.Bit, u 207, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 120)⟩, ⟨.Bit, u 207, u 1, s 4, false, u 0, false, .Shown⟩,
    ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 7) (u 0)⟩, ⟨.Bit, u 387, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 124)⟩,
    ⟨.Bit, u 387, u 3, s 4, false, u 0, false, .Shown⟩, ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 7) (u 4)⟩,
    ⟨.K, u 182, u 0, s 4, false, u 0, false, .Drawn (u 1) (u 131)⟩, ⟨.K, u 182, u 5, s 4, false, u 0, false, .Shown⟩,
    ⟨.K, u 13, u 5, s 0, false, u 0, false, .Given⟩, ⟨.K, u 13, u 5, s 0, false, u 0, false, .Given⟩, ⟨.K, u 13, u 5, s 0, false, u 0, false, .Given⟩,
    ⟨.K, u 1, u 5, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 69)⟩,
    ⟨.K, u 14, u 8, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 125)⟩,
    ⟨.K, u 14, u 9, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 181)⟩,
    ⟨.K, u 14, u 10, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 237)⟩,
    ⟨.K, u 14, u 11, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 2, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 293)⟩,
    ⟨.K, u 2, u 12, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 3) (u 301)⟩,
    ⟨.K, u 6, u 0, s 0, false, u 0, false, .Drawn (u 8) (u 0)⟩, ⟨.F, u 3, u 0, s 0, false, u 0, false, .Drawn (u 9) (u 0)⟩]
  steps := v [
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 1), some (u 2), some (u 0), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 3), some (u 4), some (u 1), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 5), some (u 6), some (u 2), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 7), some (u 8), some (u 3), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 9), some (u 10), some (u 4), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 11), some (u 12), some (u 5), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 13), some (u 14), some (u 6), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 15), some (u 16), some (u 7), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 17), some (u 18), some (u 8), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 19), some (u 20), some (u 9), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 21), some (u 22), some (u 10), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 23), some (u 24), some (u 11), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 25), some (u 26), some (u 12), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 27), some (u 28), some (u 13), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 29), some (u 30), some (u 14), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 31), some (u 32), some (u 15), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 33), some (u 34), some (u 16), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 35), some (u 36), some (u 17), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 37), some (u 38), some (u 18), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 39), some (u 40), some (u 19), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 41), some (u 42), some (u 20), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 43), some (u 44), some (u 21), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 45), some (u 46), some (u 22), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 300, s 4, none, some (u 47), some (u 48), some (u 23), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Kept, .Bit, u 300, s 7, some (⟨v [(u 76, u 77)], some (u 48), none⟩), some (u 79), some (u 80), some (u 24), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Kept, .Bit, u 300, s 7, some (⟨v [(u 74, u 78)], none, none⟩), some (u 82), some (u 83), some (u 25), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Kept, .Bit, u 300, s 7, some (⟨v [(u 85, u 86)], some (u 80), none⟩), some (u 88), some (u 89), some (u 26), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Kept, .Bit, u 300, s 7, some (⟨v [(u 83, u 87)], none, none⟩), some (u 91), some (u 92), some (u 27), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Kept, .Bit, u 300, s 7, some (⟨v [(u 94, u 95)], some (u 89), none⟩), some (u 97), some (u 98), some (u 28), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Kept, .Bit, u 300, s 7, some (⟨v [(u 92, u 96)], none, none⟩), some (u 100), some (u 101), some (u 29), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Kept, .Bit, u 300, s 7, some (⟨v [(u 103, u 104)], some (u 98), none⟩), some (u 106), some (u 107), some (u 30), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Kept, .Bit, u 300, s 7, some (⟨v [(u 101, u 105)], none, none⟩), some (u 109), some (u 110), some (u 31), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 6, .Open, .Bit, u 300, s 6, some (⟨v [], some (u 115), none⟩), none, none, some (u 32), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 7, .Kept, .Bit, u 300, s 7, some (⟨v [(u 119, u 121)], none, none⟩), some (u 122), some (u 123), some (u 34), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Loose (u 0), .K, u 2, s 7, none, some (u 125), none, none, none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Loose (u 1), .K, u 2, s 7, none, some (u 127), none, none, none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Loose (u 2), .K, u 2, s 7, none, some (u 129), none, none, none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 207, s 4, none, some (u 131), some (u 132), some (u 35), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Open, .K, u 1, s 6, some (⟨v [], some (u 133), none⟩), none, none, some (u 36), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Note (u 2), .Residue, u 9, s 4, none, none, none, some (u 37), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Input (u 2), .Bit, u 387, s 4, none, some (u 134), some (u 135), some (u 38), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Open, .K, u 1, s 6, some (⟨v [], some (u 136), none⟩), none, none, some (u 39), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Input (u 2), .K, u 182, s 4, none, some (u 137), some (u 138), some (u 40), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Kept, .K, u 14, s 7, none, some (u 143), some (u 144), some (u 41), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 9, .Kept, .K, u 14, s 7, none, some (u 145), some (u 146), some (u 42), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 10, .Kept, .K, u 14, s 7, none, some (u 147), some (u 148), some (u 43), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 11, .Kept, .K, u 14, s 7, none, some (u 149), some (u 150), some (u 44), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 12, .Kept, .K, u 2, s 7, none, some (u 151), some (u 152), some (u 45), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 13, .Open, .K, u 1, s 6, none, none, none, some (u 46), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩]
  publics := v [
    ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩,
    ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩,
    ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩,
    ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩,
    ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 1, false⟩, ⟨.Bit, u 300, u 2, false⟩,
    ⟨.Bit, u 300, u 2, false⟩, ⟨.Bit, u 300, u 3, false⟩, ⟨.Bit, u 300, u 3, false⟩, ⟨.Bit, u 300, u 4, false⟩, ⟨.Bit, u 300, u 4, false⟩,
    ⟨.Bit, u 300, u 5, false⟩, ⟨.Bit, u 300, u 5, false⟩, ⟨.Bit, u 300, u 6, false⟩, ⟨.Bit, u 300, u 6, true⟩, ⟨.Bit, u 300, u 7, false⟩,
    ⟨.Bit, u 207, u 1, false⟩, ⟨.K, u 1, u 2, false⟩, ⟨.Residue, u 9, u 3, false⟩, ⟨.Bit, u 387, u 3, false⟩, ⟨.K, u 1, u 4, false⟩,
    ⟨.K, u 182, u 5, false⟩, ⟨.K, u 14, u 8, false⟩, ⟨.K, u 14, u 9, false⟩, ⟨.K, u 14, u 10, false⟩, ⟨.K, u 14, u 11, false⟩, ⟨.K, u 2, u 12, false⟩,
    ⟨.K, u 1, u 13, false⟩]
  lines := v [
    ⟨.Bit, u 300, ⟨v [(u 2, u 4)], some (u 48), none⟩, none, none, some (u 0), w 4, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 76, u 77)], some (u 48), none⟩, some (u 80), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 74, u 78)], none, none⟩, some (u 83), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 85, u 86)], some (u 80), none⟩, some (u 89), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 83, u 87)], none, none⟩, some (u 92), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 94, u 95)], some (u 89), none⟩, some (u 98), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 92, u 96)], none, none⟩, some (u 101), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 103, u 104)], some (u 98), none⟩, some (u 107), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 101, u 105)], none, none⟩, some (u 110), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [], some (u 115), none⟩, none, some (u 32), some (u 0), w 2, none, v [], u 0⟩,
    ⟨.Bit, u 300, ⟨v [(u 119, u 121)], none, none⟩, some (u 123), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 133), none⟩, none, some (u 36), some (u 0), w 256, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 136), none⟩, none, some (u 39), some (u 0), w 256, none, v [], u 0⟩,
    ⟨.K, u 13, ⟨v [(u 139, u 140)], none, none⟩, some (u 141), none, some (u 0), w 16, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 142), none⟩, none, none, none, w 32, none, v [], u 0⟩]
  regions := v [
    ⟨.Source, .Known (u 2) (s 0), .String, u 0, s 0, (u 0, u 0), none, false, u 309, u 0⟩,
    ⟨.Mask, .Known (u 2) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 859, u 0⟩,
    ⟨.Source, .One (s 4), .String, u 0, s 0, (u 0, u 0), none, false, u 300, u 78⟩,
    ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 305, u 430⟩,
    ⟨.Source, .Known (u 0) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 4, u 153⟩,
    ⟨.Source, .Known (u 1) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 4, u 155⟩,
    ⟨.Source, .Known (u 2) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 4, u 157⟩,
    ⟨.Source, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 8, u 159⟩, ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 24, u 0⟩,
    ⟨.Blind, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 33, u 12⟩]
  ties := v [
    us [49]]
  numbers := v [
    ⟨u 2, u 300, v [(u 2, s 1), (u 4, s 2), (u 6, s 4), (u 8, s 8), (u 10, s 16), (u 12, s 32), (u 14, s 64), (u 16, s 128), (u 18, s 256), (u 20, s 512), (u 22, s 1023), (u 24, s 2046), (u 26, s 4092), (u 28, s 8184), (u 30, s 16368), (u 32, s 32736), (u 34, s 65472), (u 36, s 130944), (u 38, s 261888), (u 40, s 523776), (u 42, s 1047552), (u 44, s 2095104), (u 46, s 4190208)], .Direct (u 0) (s 1), u 0⟩]
  factors := v []
  factors_ready := u 0
  own_wires := u 130
  link := some (⟨u 1, .make 2#usize [u 38, u 41], v [⟨u 2, us [0], v [⟨u 0, u 130, u 132, u 39, u 135⟩], u 13, u 42, u 139, u 140, u 141, u 142⟩]⟩)
  weighed := u 7
  folds := v [
    ⟨.K, us [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], us [11, 12, 13, 14], u 7, us [8, 8, 8, 8, 2], us [43, 44, 45, 46, 47], false, some ((u 153, u 48)), u 2, u 154, v [], v [], false⟩,
    ⟨.F, v [], v [], u 7, v [], v [], false, none, u 1, u 155, v [], v [], false⟩]
  run := false
  checks := v []
  covered := false
  firm := none
  seals := none
  rounds := v [
    us [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 37], us [24, 25, 38], us [26, 27, 39, 40],
    us [28, 29, 41], us [30, 31, 42], us [32], us [33], us [34, 35, 36, 43], us [44], us [45], us [46], us [47], us [48]]

end Refine.SeedEngine.Batch.Witness
