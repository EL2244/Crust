import Refine.GlazeSamples.Proof.Plan
import Refine.GlazeLasting.Proof.Setup.Engine
/-! # The lattice engine meets the premises on the program -/
namespace Refine.GlazeSamples.Plan
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open GlazeLasting.Setup (Ask Weighs)
open MoulinUnaided.Wire (Box Engine Seat Wide)

/-- Some shape is in range, and at each shape in range and each place the code of the lattice engine meets Box on its layout and reads what Weighs gives. -/
theorem met [glaze_lasting_samples.Ext] (w : Wide) : (∃ s a, ShapeIs s a) ∧ ∀ s a, ShapeIs s a → ∀ place < a.N,
    ∃ (ε ω : Type) (En : Engine ε ω) (L : _) (read : List (Moulin.Engine.Form × Moulin.Fp) → ω) (B : Box moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine L En ⟨a.indices, place, some a.seed⟩),
      s.layout = ok L ∧ ∀ p seen, Weighs a p seen → B.Weighed p (read seen) := by
  refine ⟨⟨new 2#usize 4#usize, ⟨[], 2, 4⟩, rfl, rfl, rfl, by simp [Ask.Fits]⟩, ?_⟩
  rintro ⟨f, T, N⟩ a ⟨rfl, h⟩ place hp
  have hs : GlazeLasting.Setup.ShapeIs (old T N) a := ⟨rfl, h⟩
  obtain ⟨L, e, -⟩ := spec_imp_exists (GlazeLasting.Setup.layout_spec hs)
  obtain ⟨G, D, j, S⟩ := GlazeLasting.Setup.Engine.claim.1 a ⟨a.indices, place, some a.seed⟩ h.2.2 rfl hp
  obtain ⟨B, -, -, -, weighs⟩ := GlazeLasting.Setup.boxed w _ a L hs e G D j _ S
  exact ⟨_, _, _, L, _, B, (layout_eq T N).trans e, weighs⟩
end Refine.GlazeSamples.Plan
