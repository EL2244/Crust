import Refine.GlazeSamples.Proof.Setup.Desk
import Refine.GlazeSamples.Witness.Plan
/-! # The code holds a coordinator of a set-up -/
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open GlazeLasting.Setup (Ask)
open MoulinUnaided.Wire (Engine Wide)

/-- Some request is in range, and on each one the code starts a coordinator on the lattice engine, which reads as the start of the text. -/
theorem Desk.met [Ext] [GlazeLasting.Arith.Laws] (w : Wide) : (∃ q a, RequestIs q a) ∧ ∀ q a, RequestIs q a →
    ∃ (ε ω : Type) (En : Engine ε ω) (L : _) (c : _) (y : _),
      setup.coordinator.Coordinator.new moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine q = ok (c, y) ∧ DeskIs En L c (start En a).1 := by
  refine ⟨⟨⟨Array.repeat 64#usize 0#u8, params.Form.SAMPLES, 2#usize, 4#usize⟩, ⟨_, 2, 4⟩, ⟨rfl, rfl, rfl, by simp [Ask.Fits]⟩, rfl⟩, fun q a h => ?_⟩
  obtain ⟨_, _, En, L, _, B, e, -⟩ := (Plan.met w).2 _ a h.1 0 (by have := h.1.2.2.2.2.2.1; omega)
  obtain ⟨⟨c, y⟩, e', g, -⟩ := spec_imp_exists (Board.new_spec w B h e rfl)
  exact ⟨_, _, En, L, c, y, e', g⟩
end Refine.GlazeSamples.Setup
