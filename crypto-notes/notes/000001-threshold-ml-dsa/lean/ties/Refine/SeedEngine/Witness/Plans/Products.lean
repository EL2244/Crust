import Refine.SeedEngine.Witness.Words
/-! # A plan that Program::finish gave -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option maxRecDepth 20000

/-- The plan of two layers of 200,000 products for three holders, where the second level of the check keeps groups whole. -/
def products : Plan where
  terms := ⟨u 3, u 1, .repeat 64#usize 3#u8, .Aes, u 1⟩
  parties := ⟨s 7, s 0, s 7, s 6, true⟩
  nodes := v [
    ⟨.Bit, u 200000, u 0, s 0, true, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Bit, u 200000, u 0, s 0, true, u 0, false, .Drawn (u 0) (u 3125)⟩,
    ⟨.Bit, u 200000, u 0, s 0, true, u 0, false, .Drawn (u 0) (u 6250)⟩, ⟨.Bit, u 200000, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 0)⟩,
    ⟨.Bit, u 200000, u 1, s 0, true, u 0, false, .Shown⟩, ⟨.Bit, u 200000, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 3125)⟩,
    ⟨.Bit, u 200000, u 2, s 0, true, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6250)⟩,
    ⟨.K, u 14, u 3, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6306)⟩,
    ⟨.K, u 14, u 4, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6362)⟩,
    ⟨.K, u 14, u 5, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6418)⟩,
    ⟨.K, u 14, u 6, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6474)⟩,
    ⟨.K, u 14, u 7, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 14, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6530)⟩,
    ⟨.K, u 14, u 8, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 2, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6586)⟩,
    ⟨.K, u 2, u 9, s 0, false, u 0, false, .Shown⟩, ⟨.K, u 1, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 6594)⟩,
    ⟨.K, u 6, u 0, s 0, false, u 0, false, .Drawn (u 2) (u 0)⟩]
  steps := v [
    ⟨u 1, .Kept, .Bit, u 200000, s 7, some (⟨v [(u 0, u 1)], none, none⟩), some (u 3), some (u 4), some (u 0), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Kept, .Bit, u 200000, s 7, some (⟨v [(u 4, u 2)], none, none⟩), some (u 5), some (u 6), some (u 1), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Kept, .K, u 14, s 7, none, some (u 7), some (u 8), some (u 2), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 4, .Kept, .K, u 14, s 7, none, some (u 9), some (u 10), some (u 3), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 5, .Kept, .K, u 14, s 7, none, some (u 11), some (u 12), some (u 4), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 6, .Kept, .K, u 14, s 7, none, some (u 13), some (u 14), some (u 5), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 7, .Kept, .K, u 14, s 7, none, some (u 15), some (u 16), some (u 6), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 8, .Kept, .K, u 14, s 7, none, some (u 17), some (u 18), some (u 7), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 9, .Kept, .K, u 2, s 7, none, some (u 19), some (u 20), some (u 8), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 10, .Open, .K, u 1, s 6, none, none, none, some (u 9), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩]
  publics := v [
    ⟨.Bit, u 200000, u 1, false⟩, ⟨.Bit, u 200000, u 2, false⟩, ⟨.K, u 14, u 3, false⟩, ⟨.K, u 14, u 4, false⟩, ⟨.K, u 14, u 5, false⟩,
    ⟨.K, u 14, u 6, false⟩, ⟨.K, u 14, u 7, false⟩, ⟨.K, u 14, u 8, false⟩, ⟨.K, u 2, u 9, false⟩, ⟨.K, u 1, u 10, false⟩]
  lines := v [
    ⟨.Bit, u 200000, ⟨v [(u 0, u 1)], none, none⟩, some (u 4), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 200000, ⟨v [(u 4, u 2)], none, none⟩, some (u 6), none, some (u 0), w 1, none, v [], u 0⟩]
  regions := v [
    ⟨.Source, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 9375, u 0⟩, ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 6598, u 0⟩,
    ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 24, u 0⟩]
  ties := v []
  numbers := v []
  factors := v []
  factors_ready := u 0
  own_wires := u 7
  link := none
  weighed := u 2
  folds := v [
    ⟨.K, us [0, 1], v [], u 2, us [8, 8, 8, 8, 8, 8, 2], us [2, 3, 4, 5, 6, 7, 8], true, some ((u 21, u 9)), u 2, u 22, v [], v [], false⟩]
  run := false
  checks := v []
  covered := false
  firm := none
  seals := none
  rounds := v [
    us [0], us [1], us [2], us [3], us [4], us [5], us [6], us [7], us [8], us [9]]

end Refine.SeedEngine.Batch.Witness
