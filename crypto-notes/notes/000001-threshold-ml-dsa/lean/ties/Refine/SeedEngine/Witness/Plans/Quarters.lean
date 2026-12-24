import Refine.SeedEngine.Witness.Words
/-! # A plan that Program::finish gave -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option maxRecDepth 20000

/-- A plan on a covering for four holders on two slots, with four parts in round 1, claims by slot in K and one claim in F. -/
def quarters : Plan where
  terms := ⟨u 4, u 1, .repeat 64#usize 3#u8, .Aes, u 2⟩
  parties := ⟨s 15, s 0, s 7, s 9, true⟩
  nodes := v [
    ⟨.Bit, u 520, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Bit, u 520, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 9)⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 0)⟩, ⟨.Bit, u 520, u 1, s 0, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 2) (u 0)⟩, ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 2) (u 9)⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 3) (u 0)⟩, ⟨.Bit, u 520, u 1, s 0, false, u 1, false, .Shown⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 18)⟩, ⟨.Bit, u 520, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 27)⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 9)⟩, ⟨.Bit, u 520, u 1, s 0, false, u 0, false, .Shown⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 2) (u 18)⟩, ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 2) (u 27)⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 3) (u 9)⟩, ⟨.Bit, u 520, u 1, s 0, false, u 1, false, .Shown⟩,
    ⟨.Bit, u 520, u 0, s 0, false, u 1, false, .Drawn (u 3) (u 18)⟩, ⟨.Bit, u 520, u 2, s 0, true, u 1, false, .Shown⟩,
    ⟨.Residue, u 3, u 0, s 0, false, u 0, false, .Drawn (u 4) (u 0)⟩, ⟨.Residue, u 3, u 0, s 0, false, u 0, false, .Drawn (u 4) (u 3)⟩,
    ⟨.Residue, u 3, u 0, s 0, false, u 0, false, .Drawn (u 5) (u 0)⟩, ⟨.Residue, u 3, u 1, s 0, true, u 0, false, .Shown⟩,
    ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 18)⟩, ⟨.K, u 14, u 3, s 0, false, u 0, false, .Shown⟩,
    ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 74)⟩, ⟨.K, u 14, u 4, s 0, false, u 0, false, .Shown⟩,
    ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 130)⟩, ⟨.K, u 14, u 5, s 0, false, u 0, false, .Shown⟩,
    ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 186)⟩, ⟨.K, u 14, u 6, s 0, false, u 0, false, .Shown⟩,
    ⟨.K, u 2, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 242)⟩, ⟨.K, u 2, u 7, s 0, false, u 0, false, .Shown⟩,
    ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 6) (u 0)⟩, ⟨.K, u 1, u 0, s 0, false, u 1, false, .Drawn (u 7) (u 0)⟩,
    ⟨.K, u 4, u 0, s 0, false, u 0, false, .Drawn (u 8) (u 0)⟩, ⟨.K, u 4, u 0, s 0, false, u 1, false, .Drawn (u 9) (u 0)⟩,
    ⟨.K, u 4, u 0, s 0, false, u 0, false, .Drawn (u 10) (u 0)⟩, ⟨.K, u 4, u 0, s 0, false, u 1, false, .Drawn (u 11) (u 0)⟩,
    ⟨.F, u 14, u 0, s 0, false, u 0, false, .Drawn (u 5) (u 3)⟩, ⟨.F, u 14, u 3, s 0, false, u 0, false, .Shown⟩,
    ⟨.F, u 14, u 0, s 0, false, u 0, false, .Drawn (u 5) (u 157)⟩, ⟨.F, u 14, u 4, s 0, false, u 0, false, .Shown⟩,
    ⟨.F, u 2, u 0, s 0, false, u 0, false, .Drawn (u 5) (u 311)⟩, ⟨.F, u 2, u 5, s 0, false, u 0, false, .Shown⟩,
    ⟨.F, u 1, u 0, s 0, false, u 0, false, .Drawn (u 5) (u 333)⟩, ⟨.F, u 8, u 0, s 0, false, u 0, false, .Drawn (u 12) (u 0)⟩]
  steps := v [
    ⟨u 1, .Kept, .Bit, u 520, s 15, some (⟨v [(u 0, u 1)], none, none⟩), some (u 2), some (u 3), some (u 0), none, some (u 0), false, u 0, none, none, v [], v [], s 1, u 0⟩,
    ⟨u 1, .Kept, .Bit, u 520, s 15, some (⟨v [(u 4, u 5)], none, none⟩), some (u 6), some (u 7), some (u 1), none, some (u 1), false, u 1, none, none, v [], v [], s 2, u 1⟩,
    ⟨u 1, .Kept, .Bit, u 520, s 15, some (⟨v [(u 8, u 9)], none, none⟩), some (u 10), some (u 11), some (u 2), none, some (u 0), false, u 0, none, none, v [], v [], s 4, u 2⟩,
    ⟨u 1, .Kept, .Bit, u 520, s 15, some (⟨v [(u 12, u 13)], none, none⟩), some (u 14), some (u 15), some (u 3), none, some (u 1), false, u 1, none, none, v [], v [], s 8, u 3⟩,
    ⟨u 2, .Kept, .Bit, u 520, s 15, some (⟨v [(u 7, u 15)], none, none⟩), some (u 16), some (u 17), some (u 4), none, some (u 1), false, u 1, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 1, .Kept, .Residue, u 3, s 7, some (⟨v [(u 18, u 19)], none, none⟩), some (u 20), some (u 21), some (u 5), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Kept, .K, u 14, s 7, none, some (u 22), some (u 23), some (u 6), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Kept, .K, u 14, s 7, none, some (u 24), some (u 25), some (u 7), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Kept, .K, u 14, s 7, none, some (u 26), some (u 27), some (u 8), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 6, .Kept, .K, u 14, s 7, none, some (u 28), some (u 29), some (u 9), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 7, .Kept, .K, u 2, s 7, none, some (u 30), some (u 31), some (u 10), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Open, .K, u 1, s 9, none, none, none, some (u 11), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Open, .K, u 1, s 9, none, none, none, some (u 12), none, none, false, u 1, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Kept, .F, u 14, s 7, none, some (u 38), some (u 39), some (u 13), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Kept, .F, u 14, s 7, none, some (u 40), some (u 41), some (u 14), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Kept, .F, u 2, s 7, none, some (u 42), some (u 43), some (u 15), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Open, .F, u 1, s 9, none, none, none, some (u 16), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩]
  publics := v [
    ⟨.Bit, u 520, u 1, false⟩, ⟨.Bit, u 520, u 1, false⟩, ⟨.Bit, u 520, u 1, false⟩, ⟨.Bit, u 520, u 1, false⟩, ⟨.Bit, u 520, u 2, false⟩,
    ⟨.Residue, u 3, u 1, false⟩, ⟨.K, u 14, u 3, false⟩, ⟨.K, u 14, u 4, false⟩, ⟨.K, u 14, u 5, false⟩, ⟨.K, u 14, u 6, false⟩, ⟨.K, u 2, u 7, false⟩,
    ⟨.K, u 1, u 8, false⟩, ⟨.K, u 1, u 8, false⟩, ⟨.F, u 14, u 3, false⟩, ⟨.F, u 14, u 4, false⟩, ⟨.F, u 2, u 5, false⟩, ⟨.F, u 1, u 8, false⟩]
  lines := v [
    ⟨.Bit, u 520, ⟨v [(u 0, u 1)], none, none⟩, some (u 3), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 520, ⟨v [(u 4, u 5)], none, none⟩, some (u 7), none, some (u 1), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 520, ⟨v [(u 8, u 9)], none, none⟩, some (u 11), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 520, ⟨v [(u 12, u 13)], none, none⟩, some (u 15), none, some (u 1), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 520, ⟨v [(u 7, u 15)], none, none⟩, some (u 17), none, some (u 1), w 1, none, v [], u 0⟩,
    ⟨.Residue, u 3, ⟨v [(u 18, u 19)], none, none⟩, some (u 21), none, some (u 0), w 1, none, v [], u 0⟩]
  regions := v [
    ⟨.Source, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 36, u 0⟩, ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 250, u 0⟩,
    ⟨.Source, .All, .Word, u 1, s 0, (u 0, u 0), none, false, u 36, u 18⟩, ⟨.Mask, .All, .Word, u 1, s 0, (u 0, u 0), none, false, u 27, u 125⟩,
    ⟨.Source, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 6, u 36⟩, ⟨.Mask, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 344, u 139⟩,
    ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, true, u 4, u 225⟩, ⟨.Mask, .All, .Word, u 1, s 0, (u 0, u 0), none, true, u 4, u 227⟩,
    ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, true, u 16, u 0⟩, ⟨.Blind, .All, .Word, u 1, s 0, (u 0, u 0), none, true, u 16, u 8⟩,
    ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, true, u 16, u 16⟩, ⟨.Blind, .All, .Word, u 1, s 0, (u 0, u 0), some (u 10), true, u 16, u 16⟩,
    ⟨.Blind, .All, .String, u 0, s 0, (u 0, u 0), none, false, u 88, u 24⟩]
  ties := v []
  numbers := v []
  factors := v []
  factors_ready := u 0
  own_wires := u 22
  link := none
  weighed := u 2
  folds := v [
    ⟨.K, us [0, 1, 2, 3, 4], v [], u 2, us [8, 8, 8, 8, 2], us [6, 7, 8, 9, 10], false, none, u 1, u 34, v [], v [⟨us [0, 2], v [], u 32, u 11, u 34, u 36⟩, ⟨us [1, 3, 4], v [], u 33, u 12, u 35, u 37⟩], false⟩,
    ⟨.F, us [5], v [], u 2, us [8, 8, 2], us [13, 14, 15], false, some ((u 44, u 16)), u 2, u 45, v [], v [], false⟩]
  run := false
  checks := v []
  covered := true
  firm := none
  seals := none
  rounds := v [
    us [0, 1, 2, 3, 5], us [4], us [6, 13], us [7, 14], us [8, 15], us [9], us [10], us [11, 12, 16]]

end Refine.SeedEngine.Batch.Witness
