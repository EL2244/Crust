import SeedEngine.Specified.Statement.Work
import Common.Tools.Prog
/-! The simulator does not see private values, entries, stored wires and results. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Setting

theorem blind : Blind := by
  intro G _ Y S X I C F M τ g s p₀ e₀
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun i n y e e' => ?_, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  simp only [simulator, inward, intake, serve_seq, via_map, via_bind]
  rfl

end SeedEngine.Specified.Proof
