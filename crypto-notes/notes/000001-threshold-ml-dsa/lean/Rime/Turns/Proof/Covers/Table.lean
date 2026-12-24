import Rime.Turns.Proof.Covers.Affine
import Rime.Turns.Proof.Covers.Planes
import Rime.Turns.Proof.Covers.Six
/-! # Rime in turns: Table 1 -/
namespace Rime.Turns.Covers
theorem table : Table := ⟨line_four, line_fano, line_affine, line_six, ⟨by decide +kernel, line_planes⟩, fun _ => line_points⟩
end Rime.Turns.Covers
