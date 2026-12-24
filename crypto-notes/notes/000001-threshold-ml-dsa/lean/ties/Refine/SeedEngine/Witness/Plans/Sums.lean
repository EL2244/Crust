import Refine.SeedEngine.Witness.Words
/-! # A plan that Program::finish gave -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option maxRecDepth 20000

/-- The plan of the program on residues in the tests of the crate, for seven holders, degree two, six preparers, one outsider
and 1,100 lanes: sum and cut places, wires over F and given factors. -/
def sums : Plan where
  terms := ⟨u 7, u 2, .repeat 64#usize 3#u8, .Keccak, u 1⟩
  parties := ⟨s 63, s 64, s 62, s 56, true⟩
  nodes := v [
    ⟨.Residue, u 1100, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Residue, u 1108, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 1100)⟩,
    ⟨.Residue, u 1108, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 2208)⟩, ⟨.Residue, u 1108, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 0)⟩,
    ⟨.Residue, u 1108, u 1, s 0, false, u 0, false, .Shown⟩, ⟨.Residue, u 1100, u 1, s 0, false, u 0, false, .Given⟩,
    ⟨.Residue, u 1100, u 2, s 0, false, u 0, false, .Given⟩, ⟨.Residue, u 1100, u 3, s 0, false, u 0, false, .Given⟩,
    ⟨.Bit, u 1100, u 0, s 1, false, u 0, false, .Drawn (u 2) (u 0)⟩, ⟨.Bit, u 1100, u 0, s 1, false, u 0, false, .Drawn (u 2) (u 18)⟩,
    ⟨.Bit, u 1100, u 0, s 1, false, u 0, false, .Drawn (u 2) (u 36)⟩, ⟨.Bit, u 1100, u 0, s 1, false, u 0, false, .Drawn (u 3) (u 0)⟩,
    ⟨.Bit, u 1100, u 1, s 1, false, u 0, false, .Shown⟩, ⟨.Bit, u 1100, u 0, s 1, false, u 0, false, .Drawn (u 3) (u 18)⟩,
    ⟨.Bit, u 1100, u 1, s 1, false, u 0, false, .Shown⟩, ⟨.Bit, u 1100, u 0, s 2, false, u 0, false, .Drawn (u 4) (u 0)⟩,
    ⟨.Bit, u 1100, u 0, s 2, false, u 0, false, .Drawn (u 4) (u 18)⟩, ⟨.Bit, u 1100, u 0, s 2, false, u 0, false, .Drawn (u 4) (u 36)⟩,
    ⟨.Bit, u 1100, u 0, s 2, false, u 0, false, .Drawn (u 5) (u 0)⟩, ⟨.Bit, u 1100, u 1, s 2, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 1100, u 0, s 2, false, u 0, false, .Drawn (u 5) (u 18)⟩, ⟨.Bit, u 1100, u 1, s 2, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 1100, u 0, s 4, false, u 0, false, .Drawn (u 6) (u 0)⟩, ⟨.Bit, u 1100, u 0, s 4, false, u 0, false, .Drawn (u 6) (u 18)⟩,
    ⟨.Bit, u 1100, u 0, s 4, false, u 0, false, .Drawn (u 6) (u 36)⟩, ⟨.Bit, u 1100, u 0, s 4, false, u 0, false, .Drawn (u 7) (u 0)⟩,
    ⟨.Bit, u 1100, u 1, s 4, false, u 0, false, .Shown⟩, ⟨.Bit, u 1100, u 0, s 4, false, u 0, false, .Drawn (u 7) (u 18)⟩,
    ⟨.Bit, u 1100, u 1, s 4, false, u 0, false, .Shown⟩, ⟨.F, u 100, u 0, s 1, false, u 0, false, .Drawn (u 8) (u 0)⟩,
    ⟨.F, u 100, u 2, s 0, false, u 0, false, .Given⟩, ⟨.F, u 100, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 1108)⟩,
    ⟨.F, u 100, u 3, s 0, false, u 0, false, .Shown⟩, ⟨.Residue, u 9, u 0, s 1, false, u 0, false, .Drawn (u 8) (u 1100)⟩,
    ⟨.Bit, u 207, u 0, s 1, false, u 0, false, .Drawn (u 3) (u 36)⟩, ⟨.Bit, u 207, u 1, s 1, false, u 0, false, .Shown⟩,
    ⟨.Residue, u 9, u 0, s 2, false, u 0, false, .Drawn (u 9) (u 0)⟩, ⟨.Bit, u 207, u 0, s 2, false, u 0, false, .Drawn (u 5) (u 36)⟩,
    ⟨.Bit, u 207, u 1, s 2, false, u 0, false, .Shown⟩, ⟨.Residue, u 9, u 0, s 4, false, u 0, false, .Drawn (u 10) (u 0)⟩,
    ⟨.Bit, u 207, u 0, s 4, false, u 0, false, .Drawn (u 7) (u 36)⟩, ⟨.Bit, u 207, u 1, s 4, false, u 0, false, .Shown⟩,
    ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 11) (u 0)⟩, ⟨.Bit, u 387, u 0, s 1, false, u 0, false, .Drawn (u 3) (u 40)⟩,
    ⟨.Bit, u 387, u 5, s 1, false, u 0, false, .Shown⟩, ⟨.Bit, u 387, u 0, s 2, false, u 0, false, .Drawn (u 5) (u 40)⟩,
    ⟨.Bit, u 387, u 5, s 2, false, u 0, false, .Shown⟩, ⟨.Bit, u 387, u 0, s 4, false, u 0, false, .Drawn (u 7) (u 40)⟩,
    ⟨.Bit, u 387, u 5, s 4, false, u 0, false, .Shown⟩, ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 11) (u 4)⟩,
    ⟨.K, u 210, u 0, s 1, false, u 0, false, .Drawn (u 3) (u 47)⟩, ⟨.K, u 210, u 7, s 1, false, u 0, false, .Shown⟩,
    ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩,
    ⟨.K, u 1, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 210, u 0, s 2, false, u 0, false, .Drawn (u 5) (u 47)⟩,
    ⟨.K, u 210, u 7, s 2, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩,
    ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 1, u 7, s 0, false, u 0, false, .Given⟩,
    ⟨.K, u 210, u 0, s 4, false, u 0, false, .Drawn (u 7) (u 47)⟩, ⟨.K, u 210, u 7, s 4, false, u 0, false, .Shown⟩,
    ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 7, s 0, false, u 0, false, .Given⟩,
    ⟨.K, u 1, u 7, s 0, false, u 0, false, .Given⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 12) (u 0)⟩,
    ⟨.K, u 14, u 8, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 10, u 0, s 0, false, u 0, false, .Drawn (u 12) (u 56)⟩,
    ⟨.K, u 10, u 9, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 12) (u 96)⟩,
    ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 13) (u 0)⟩, ⟨.F, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 2208)⟩,
    ⟨.F, u 14, u 8, s 0, false, u 0, false, .Shown⟩, ⟨.F, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 2362)⟩,
    ⟨.F, u 14, u 9, s 0, false, u 0, false, .Shown⟩, ⟨.F, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 2516)⟩,
    ⟨.F, u 14, u 10, s 0, false, u 0, false, .Shown⟩, ⟨.F, u 12, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 2670)⟩,
    ⟨.F, u 12, u 11, s 0, false, u 0, false, .Shown⟩, ⟨.F, u 1, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 2802)⟩,
    ⟨.F, u 21, u 0, s 0, false, u 0, false, .Drawn (u 14) (u 0)⟩]
  steps := v [
    ⟨u 1, .Open, .Residue, u 1108, s 62, some (⟨v [(u 1, u 1)], none, none⟩), none, none, some (u 0), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Kept, .Residue, u 1108, s 62, some (⟨v [(u 2, u 2)], none, none⟩), some (u 3), some (u 4), some (u 1), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Open, .Residue, u 1108, s 62, some (⟨v [(u 2, u 4)], none, none⟩), none, none, some (u 2), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Sum, .Residue, u 1100, s 7, none, none, none, some (u 3), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 0), .Bit, u 1100, s 1, none, some (u 11), some (u 12), some (u 4), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 0), .Bit, u 1100, s 1, none, some (u 13), some (u 14), some (u 5), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 1), .Bit, u 1100, s 2, none, some (u 18), some (u 19), some (u 6), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 1), .Bit, u 1100, s 2, none, some (u 20), some (u 21), some (u 7), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 1100, s 4, none, some (u 25), some (u 26), some (u 8), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 1100, s 4, none, some (u 27), some (u 28), some (u 9), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Cut ⟨u 4, u 11, u 9, s 64⟩, .Residue, u 1100, s 7, none, none, none, some (u 10), some (u 11), none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Kept, .F, u 100, s 62, some (⟨v [(u 29, u 30)], none, none⟩), some (u 31), some (u 32), some (u 12), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 0), .Bit, u 207, s 1, none, some (u 34), some (u 35), some (u 13), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 1), .Bit, u 207, s 2, none, some (u 37), some (u 38), some (u 14), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Input (u 2), .Bit, u 207, s 4, none, some (u 40), some (u 41), some (u 15), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Open, .K, u 1, s 56, some (⟨v [], some (u 42), none⟩), none, none, some (u 16), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Note (u 0), .Residue, u 9, s 1, none, none, none, some (u 17), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Input (u 0), .Bit, u 387, s 1, none, some (u 43), some (u 44), some (u 18), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Note (u 1), .Residue, u 9, s 2, none, none, none, some (u 19), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Input (u 1), .Bit, u 387, s 2, none, some (u 45), some (u 46), some (u 20), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Note (u 2), .Residue, u 9, s 4, none, none, none, some (u 21), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Input (u 2), .Bit, u 387, s 4, none, some (u 47), some (u 48), some (u 22), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 6, .Open, .K, u 1, s 56, some (⟨v [], some (u 49), none⟩), none, none, some (u 23), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 7, .Input (u 0), .K, u 210, s 1, none, some (u 50), some (u 51), some (u 24), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 7, .Input (u 1), .K, u 210, s 2, none, some (u 56), some (u 57), some (u 25), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 7, .Input (u 2), .K, u 210, s 4, none, some (u 62), some (u 63), some (u 26), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Kept, .K, u 14, s 62, none, some (u 68), some (u 69), some (u 27), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 9, .Kept, .K, u 10, s 62, none, some (u 70), some (u 71), some (u 28), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 12, .Open, .K, u 1, s 56, none, none, none, some (u 29), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Kept, .F, u 14, s 62, none, some (u 74), some (u 75), some (u 30), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 9, .Kept, .F, u 14, s 62, none, some (u 76), some (u 77), some (u 31), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 10, .Kept, .F, u 14, s 62, none, some (u 78), some (u 79), some (u 32), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 11, .Kept, .F, u 12, s 62, none, some (u 80), some (u 81), some (u 33), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 12, .Open, .F, u 1, s 56, none, none, none, some (u 34), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩]
  publics := v [
    ⟨.Residue, u 1108, u 1, false⟩, ⟨.Residue, u 1108, u 1, false⟩, ⟨.Residue, u 1108, u 2, false⟩, ⟨.Residue, u 1100, u 3, false⟩,
    ⟨.Bit, u 1100, u 1, false⟩, ⟨.Bit, u 1100, u 1, false⟩, ⟨.Bit, u 1100, u 1, false⟩, ⟨.Bit, u 1100, u 1, false⟩, ⟨.Bit, u 1100, u 1, false⟩,
    ⟨.Bit, u 1100, u 1, false⟩, ⟨.Residue, u 1100, u 2, false⟩, ⟨.Bit, u 825, u 2, false⟩, ⟨.F, u 100, u 3, false⟩, ⟨.Bit, u 207, u 1, false⟩,
    ⟨.Bit, u 207, u 1, false⟩, ⟨.Bit, u 207, u 1, false⟩, ⟨.K, u 1, u 4, false⟩, ⟨.Residue, u 9, u 5, false⟩, ⟨.Bit, u 387, u 5, false⟩,
    ⟨.Residue, u 9, u 5, false⟩, ⟨.Bit, u 387, u 5, false⟩, ⟨.Residue, u 9, u 5, false⟩, ⟨.Bit, u 387, u 5, false⟩, ⟨.K, u 1, u 6, false⟩,
    ⟨.K, u 210, u 7, false⟩, ⟨.K, u 210, u 7, false⟩, ⟨.K, u 210, u 7, false⟩, ⟨.K, u 14, u 8, false⟩, ⟨.K, u 10, u 9, false⟩, ⟨.K, u 1, u 12, false⟩,
    ⟨.F, u 14, u 8, false⟩, ⟨.F, u 14, u 9, false⟩, ⟨.F, u 14, u 10, false⟩, ⟨.F, u 12, u 11, false⟩, ⟨.F, u 1, u 12, false⟩]
  lines := v [
    ⟨.Residue, u 1108, ⟨v [(u 1, u 1)], none, none⟩, none, some (u 0), some (u 0), w 2, none, v [], u 0⟩,
    ⟨.Residue, u 1108, ⟨v [(u 2, u 2)], none, none⟩, some (u 4), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Residue, u 1108, ⟨v [(u 2, u 4)], none, none⟩, none, some (u 2), some (u 0), w 2, none, v [], u 0⟩,
    ⟨.F, u 100, ⟨v [(u 29, u 30)], none, none⟩, some (u 32), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 42), none⟩, none, some (u 16), some (u 0), w 256, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 49), none⟩, none, some (u 23), some (u 0), w 256, none, v [], u 0⟩,
    ⟨.K, u 14, ⟨v [(u 52, u 53)], none, none⟩, some (u 54), none, some (u 0), w 16, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 55), none⟩, none, none, none, w 32, none, v [], u 0⟩,
    ⟨.K, u 14, ⟨v [(u 58, u 59)], none, none⟩, some (u 60), none, some (u 0), w 16, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 61), none⟩, none, none, none, w 32, none, v [], u 0⟩,
    ⟨.K, u 14, ⟨v [(u 64, u 65)], none, none⟩, some (u 66), none, some (u 0), w 16, none, v [], u 0⟩,
    ⟨.K, u 1, ⟨v [], some (u 67), none⟩, none, none, none, w 32, none, v [], u 0⟩]
  regions := v [
    ⟨.Source, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 3316, u 0⟩, ⟨.Mask, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 2813, u 0⟩,
    ⟨.Source, .Known (u 0) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 54, u 829⟩,
    ⟨.Mask, .Known (u 0) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 887, u 704⟩,
    ⟨.Source, .Known (u 1) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 54, u 856⟩,
    ⟨.Mask, .Known (u 1) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 887, u 1148⟩,
    ⟨.Source, .Known (u 2) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 54, u 883⟩,
    ⟨.Mask, .Known (u 2) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 887, u 1592⟩,
    ⟨.Source, .Known (u 0) (s 0), .String, u 0, s 0, (u 0, u 0), none, false, u 1109, u 910⟩,
    ⟨.Source, .Known (u 1) (s 0), .String, u 0, s 0, (u 0, u 0), none, false, u 9, u 1188⟩,
    ⟨.Source, .Known (u 2) (s 0), .String, u 0, s 0, (u 0, u 0), none, false, u 9, u 1191⟩,
    ⟨.Source, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 8, u 1194⟩, ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 100, u 2036⟩,
    ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 56, u 0⟩, ⟨.Blind, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 231, u 28⟩]
  ties := v [
    us [7]]
  numbers := v [
    ⟨u 0, u 1100, v [(u 8, s 1), (u 9, s 2), (u 10, s 4), (u 12, s 8), (u 14, s 16)], .Given (u 0), u 0⟩,
    ⟨u 0, u 1100, v [(u 8, s 1), (u 9, s 2), (u 10, s 4), (u 12, s 8), (u 14, s 16)], .Direct (u 0) (s 3), u 0⟩,
    ⟨u 1, u 1100, v [(u 15, s 1), (u 16, s 2), (u 17, s 4), (u 19, s 8), (u 21, s 16)], .Given (u 0), u 0⟩,
    ⟨u 1, u 1100, v [(u 15, s 1), (u 16, s 2), (u 17, s 4), (u 19, s 8), (u 21, s 16)], .Direct (u 0) (s 3), u 0⟩,
    ⟨u 2, u 1100, v [(u 22, s 1), (u 23, s 2), (u 24, s 4), (u 26, s 8), (u 28, s 16)], .Given (u 0), u 0⟩,
    ⟨u 2, u 1100, v [(u 22, s 1), (u 23, s 2), (u 24, s 4), (u 26, s 8), (u 28, s 16)], .Direct (u 0) (s 3), u 0⟩]
  factors := us [1100]
  factors_ready := u 0
  own_wires := u 33
  link := some (⟨u 3, .make 2#usize [u 15, u 22], v [⟨u 0, us [0, 1], v [⟨u 0, u 33, u 35, u 16, u 44⟩], u 14, u 23, u 52, u 53, u 54, u 55⟩, ⟨u 1, us [2, 3], v [⟨u 0, u 36, u 38, u 18, u 46⟩], u 14, u 24, u 58, u 59, u 60, u 61⟩, ⟨u 2, us [4, 5], v [⟨u 0, u 39, u 41, u 20, u 48⟩], u 14, u 25, u 64, u 65, u 66, u 67⟩]⟩)
  weighed := u 7
  folds := v [
    ⟨.K, v [], us [4, 5, 6, 7, 8, 9, 10, 11], u 7, us [8, 6], us [26, 27], false, some ((u 72, u 28)), u 2, u 73, v [], v [], false⟩,
    ⟨.F, us [0, 1, 2], us [3], u 7, us [8, 8, 8, 7], us [29, 30, 31, 32], false, some ((u 82, u 33)), u 3, u 83, v [], v [], false⟩]
  run := false
  checks := v []
  covered := false
  firm := none
  seals := none
  rounds := v [
    us [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14], us [2, 10], us [3, 11], us [15], us [16, 17, 18, 19, 20, 21], us [22], us [23, 24, 25], us [26, 29],
    us [27, 30], us [31], us [32], us [28, 33]]

end Refine.SeedEngine.Batch.Witness
