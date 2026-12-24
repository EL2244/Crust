import Refine.Ogive.Proof.Circuit.New
import Refine.Ogive.Proof.Circuit.Reads
/-! # The calls on a program -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ogive
open Common hiding fixed
variable [X : ogive.Ext] {ρ : Row} {x : circuit.Program} {c : Program}

omit X in
theorem program_sound (h : ρ ∈ rows) (h3 : ρ.n ≠ 0) : ρ.program.Sound := Circ.sound_full h h3
theorem program_new_spec {r : params.Row} (h : IsRow r ρ) (h3 : ρ.n ≠ 0) : circuit.Program.new r ⦃ x => IsProgram x ρ.program ⦄ :=
  Circ.new_full h h3
end Refine.Ogive
