import Refine.SeedEngineFirm.Witness.Plans.Levels
/-! # The rows of the batch with a level hold on wires that are all one -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plans
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Honest Polynomial

def ones : Mem := ⟨fun _ => .k [1], fun _ => .none, fun _ => .none, fun _ => .none, []⟩
theorem fixed {R : Type} [CommRing R] (x : ℕ → R) (a : R) (S d : ℕ) (v : R) : Batch.OnCurve x a S d (fun _ => v) v := ⟨C v, by simp, by simp, by simp⟩
theorem checks : ChecksMet := by
  have w (c s l) : Under (pointE (deg B6.1)) (slotE B6.1.terms) B6.1 c s (fun _ => l) l :=
    ⟨fun _ => l, ⟨fun _ _ => rfl, fun _ => fixed ..⟩, fun _ _ => rfl⟩
  have L : line B6.1 0 = ⟨.K, 1#usize, square 0, some (word 2), none, some 0#usize, ruled 0, none, vec [], 0#usize⟩ := by simp [B6, line, vec_val, square]
  have n : (node B6.1 0).count.val = 1 ∧ (node B6.1 2).count.val = 1 := by simp [B6, node, vec_val]
  obtain ⟨c, hc, t, ht, r, b, o⟩ : ∃ c ∈ tallies B6.1, ∃ t ∈ c.tests.val, t.ring = .K ∧ t.blocks.val ≠ [] ∧ Slots.order t = [0] := by
    simp [B6, tallies, vec_val, Slots.order, nats, word_val]
  refine ⟨B6.1, fun _ => ones, ones, finishedB, c, hc, t, ht, r, b, ⟨?_, fun _ _ => fixed ..⟩, ?_, ?_, ?_⟩
  · simp [o, L, rowWires, reads, formWires, starWires, square, vec_val, word_val, nats, WireOn, w, Honest.lanesIn, fieldK, Check.checkK, ones, Vec.ks, n]
  · simp [RowsHold, o, L, ringOf, fieldK, Check.checkK, Check.row, Check.plain, Check.entry, square, vec_val, ones, Vec.ks]
  · simp only [degreeZ, b, false_and, if_false]
    exact c7.ge
  · simp [o, L, square, vec_val, ones, Vec.ks]

end Refine.SeedEngineFirm.Met.Plans
