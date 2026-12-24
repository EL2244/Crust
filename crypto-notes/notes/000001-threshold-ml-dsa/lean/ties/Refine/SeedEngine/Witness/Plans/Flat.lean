import Refine.SeedEngine.Witness.Words
/-! # A plan that Program::finish gave -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option maxRecDepth 20000

/-- The plan of two layers of 70,000 products for five holders, four preparers, one outsider and no folds. -/
def flat : Plan where
  terms := ⟨u 5, u 1, .repeat 64#usize 3#u8, .Keccak, u 1⟩
  parties := ⟨s 15, s 16, s 14, s 12, false⟩
  nodes := v [
    ⟨.Bit, u 70000, u 0, s 0, true, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Bit, u 70000, u 0, s 0, true, u 0, false, .Drawn (u 0) (u 1094)⟩,
    ⟨.Bit, u 70000, u 0, s 0, true, u 0, false, .Drawn (u 0) (u 2188)⟩, ⟨.Bit, u 70000, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 0)⟩,
    ⟨.Bit, u 70000, u 1, s 0, true, u 0, false, .Shown⟩, ⟨.Bit, u 70000, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 1094)⟩,
    ⟨.Bit, u 70000, u 2, s 0, true, u 0, false, .Shown⟩, ⟨.K, u 5, u 0, s 0, false, u 0, false, .Drawn (u 2) (u 0)⟩]
  steps := v [
    ⟨u 1, .Kept, .Bit, u 70000, s 14, some (⟨v [(u 0, u 1)], none, none⟩), some (u 3), some (u 4), some (u 0), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Kept, .Bit, u 70000, s 14, some (⟨v [(u 4, u 2)], none, none⟩), some (u 5), some (u 6), some (u 1), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩]
  publics := v [
    ⟨.Bit, u 70000, u 1, false⟩, ⟨.Bit, u 70000, u 2, false⟩]
  lines := v [
    ⟨.Bit, u 70000, ⟨v [(u 0, u 1)], none, none⟩, some (u 4), none, some (u 0), w 1, none, v [], u 0⟩,
    ⟨.Bit, u 70000, ⟨v [(u 4, u 2)], none, none⟩, some (u 6), none, some (u 0), w 1, none, v [], u 0⟩]
  regions := v [
    ⟨.Source, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 3282, u 0⟩, ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 2188, u 0⟩,
    ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 20, u 0⟩]
  ties := v []
  numbers := v []
  factors := v []
  factors_ready := u 0
  own_wires := u 7
  link := none
  weighed := u 2
  folds := v [
    ⟨.K, us [0, 1], v [], u 2, v [], v [], false, none, u 1, u 7, v [], v [], false⟩]
  run := false
  checks := v []
  covered := false
  firm := none
  seals := none
  rounds := v [
    us [0], us [1]]

end Refine.SeedEngine.Batch.Witness
