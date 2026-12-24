import Refine.SeedEngineFirm.Witness.Plans.Packed
/-! # The fields of the batch with a packed place -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plays
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest

/-- The plan, its test, the note of holder j and the packed place. -/
def B : Plan := A6.1
def T : program.firm.Test := ⟨.K, vec [word 0], vec [], word 1, vec [], false, vec [], vec [], vec [some (word 3), none], vec []⟩
def tally : program.firm.Tallied := ⟨0#usize, vec [T], word 2, (word 2, word 3), (word 3, word 4), Build.ruled 36⟩
def noteStep (j : ℕ) : Step := ⟨1#usize, .Note (word j), .Bit, 512#usize, Build.one (word j), none, none, none, some (word j), none, none, false, 0#usize,
  none, none, vec [], vec [], 0#u32, 0#usize⟩
def keptStep : Step := ⟨word 1, .Kept, .Bit, 1#usize, 15#u32, some (square 0), some (word 1), some (word 2), some (word 4), none, some 0#usize, false, 0#usize,
  none, none, vec [], vec [], 0#u32, 0#usize⟩
def bundle1 : Load := ⟨.packed [(4, 0, 0)], .Bit, 15, 1, (0, 2), none, 1⟩
theorem firmB : FirmOk B := finished.1
theorem finishedB : Finished B := finished
theorem b1 : rounds B = 3 ∧ places B 1 = [0, 1, 2, 3, 4] ∧ places B 2 = [] ∧ places B 3 = [] ∧ givens B = [] ∧ preparers B = 15 ∧ B.link = none ∧
    B.run = false ∧ B.terms = four ∧ B.seals = none ∧ B.folds.val = [] ∧ locks B = [0, 1, 2, 3] ∧ deg B = 4 ∧ B.parties.preparers = 15#u32 ∧
    B.parties.outsiders = 0#u32 ∧ B.publics.val.length = 5 ∧ B.nodes.val.length = 4 ∧ B.steps.val.length = 5 ∧ ¬ IsAudit B := by
  refine ⟨roundsA, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, deg4, rfl, rfl, ?_⟩ <;>
    simp [B, A6, places, givens, locks, IsAudit, vec_val, nats, word_val, node, List.range_succ]
theorem b2 : step B 0 = noteStep 0 ∧ step B 1 = noteStep 1 ∧ step B 2 = noteStep 2 ∧ step B 3 = noteStep 3 ∧ step B 4 = keptStep := by
  simp [B, A6, step, vec_val, noteStep, keptStep, square]
theorem b3 : loads B 1 = [bundle1, note 0, note 1, note 2, note 3] ∧ loads B 2 = [] ∧ loads B 3 = [] := loadsA
theorem b4 : tallies B = [tally] ∧ tally.tests.val = [T] ∧ tally.«name».val = 0 ∧ tally.commit.val = 2 ∧ ∀ r, appended B r = 0 := by
  simp [B, A6, tallies, T, tally, vec_val, word_val, appended]
theorem b5 : ringsOf B 0 = [.K] ∧ testAt B 0 0 = T ∧ (∀ r, commitIn B r = if r = 2 then some 0 else none) ∧
    ∀ r, revealIn B r = if r = 3 then some 0 else none := by
  have c (r) : commitIn B r = if r = 2 then some 0 else none := by
    simp only [commitIn, b4.1, List.length_singleton, List.range_one, List.filter_cons, List.getElem!_cons_zero, b4.2.2.2.1]
    split_ifs <;> simp_all
  refine ⟨by simp [ringsOf, b4, T], by simp [testAt, b4], c, fun r => ?_⟩
  simp only [revealIn, c]
  split_ifs <;> first | rfl | omega
theorem m15 : members 15 = {0, 1, 2, 3} := by decide
theorem b6 : tails B 1 = (0, 0) ∧ tails B 2 = (64, 64) ∧ tails B 3 = (64, 192) ∧ ranks B = [0, 1, 2, 3] ∧ allTargets B = [0, 1, 2, 3] ∧
    (List.range 4).map (waitsAt B) = [[], [], [], []] := by
  have a : allTargets B = [0, 1, 2, 3] := by simp [allTargets, b1, l15]
  refine ⟨?_, ?_, ?_, by simp [ranks, a, List.range_succ], a, ?_⟩
  iterate 3 simp [tails, b5, b1, m15, eachBytes, ringBytes]
  simp [waitsAt, B, A6, vec_val, node, Local, List.range_succ]
theorem b7 : line B 0 = ⟨.Bit, 1#usize, square 0, some (word 2), none, some 0#usize, Build.ruled 0, none, vec [], 0#usize⟩ ∧ B.lines.val.length = 1 ∧
    (node B 0).op = .Drawn (word 0) 0#usize ∧ (node B 1).op = .Drawn (word 1) 0#usize ∧ (node B 2).op = .Shown ∧
    (node B 3).op = .Drawn (word 2) 0#usize ∧ (region B 0).stream = .Source ∧ (region B 1).stream = .Mask ∧ (region B 2).stream = .Blind ∧
    (node B 0).ring = .Bit ∧ (node B 1).ring = .Bit ∧ (node B 3).ring = .K ∧ (node B 0).count.val = 1 ∧ (node B 1).count.val = 1 := by
  simp [B, A6, line, node, region, vec_val, square]

end Refine.SeedEngineFirm.Met.Plays
