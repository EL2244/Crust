import Refine.GyreHelpedBatch.Main.Pack
import Refine.GyreHelpedBatch.Main.Hash
import Refine.GyreHelpedBatch.Main.Check
/-! # The premises on tables, streams and folds can be met -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
namespace Witness

/-- Outside calls for any oracles, the tables of 5 helpers with one lane and of 128 helpers with 32 lanes, and the largest first and last folds. -/
theorem premises_met [w : Wide] (O : Oracles) : (∃ X, Draws X O) ∧ (∃ x, IsGeometry x ⟨5, 2, 1⟩) ∧ (∃ x, IsGeometry x ⟨128, 32, 32⟩) ∧
    (∃ x, IsFold 16 1 (2 ^ 28) x) ∧ ∃ x, IsFold 16 0 16 x := by
  have geo (m h k : Usize) (v : Valid ⟨m, h, k⟩) : ∃ x, IsGeometry x ⟨m, h, k⟩ := by
    obtain ⟨r, -, hr⟩ := WP.spec_imp_exists ((packs w).1 m h k)
    cases r with
    | none => exact absurd v hr
    | some x => exact ⟨x, hr⟩
  refine ⟨?_, geo 5#usize 2#usize 1#usize (by simp [Valid, Geometry.Ok, Geometry.D₀]),
    geo 128#usize 32#usize 32#usize (by simp [Valid, Geometry.Ok, Geometry.D₀]), ?_, ?_⟩
  · obtain ⟨X, h, -⟩ := (streamed w).2 O (fun _ _ _ => 0) ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
    exact ⟨X, h⟩
  · obtain ⟨x, -, h⟩ := WP.spec_imp_exists (((checks w).2.2.1 16 1 (2 ^ 28)).1 16#usize 268435456#usize false (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp))
    exact ⟨x, h⟩
  · obtain ⟨x, -, h⟩ := WP.spec_imp_exists (((checks w).2.2.1 16 0 16).1 16#usize 16#usize true (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp))
    exact ⟨x, h⟩
end Witness
end Refine.GyreHelpedBatch
