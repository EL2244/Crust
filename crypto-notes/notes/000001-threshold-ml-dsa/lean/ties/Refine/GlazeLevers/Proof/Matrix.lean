import Refine.GlazeLevers.Proof.Matrix.Short
import Refine.GlazeLevers.Proof.Matrix.Read
import Refine.GlazeLevers.Proof.Matrix.Times
/-! # The claims on the matrix of a class -/
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP

theorem claim : Claim := fun {_ _} => ⟨read_runs, fun r h hr => spec_mono (row_spec h r hr) fun s ⟨a, b, _, d⟩ =>
  List.ext_getElem (by rw [List.length_map, b]; exact a) fun i h1 h2 => by
    have := (d i (b ▸ h2)).1
    rw [getElem!_pos s.val i (by simpa using h1), getElem!_pos _ i h2] at this
    simpa using this, short_spec, times_spec, back_spec⟩
end Refine.GlazeLevers.Matrix
