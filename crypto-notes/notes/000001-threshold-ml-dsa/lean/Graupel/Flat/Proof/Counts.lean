import Common.Threshold.Main
import Graupel.Flat.Statement.Counts
/-! # Flat Graupel: the public counts come no later than the release -/
noncomputable section
namespace Graupel.Flat
open Classical Common Common.Threshold
theorem publicCounts : PublicCounts := fun _ F T N C A => by
  have a : (model F T N).adv (.random Oracle.dist) C ((model F T N).unreleased 4) A ≤ forge F T N C A :=
    Prog.Le.pr _ ((model F T N).game_le (fun f g => Prog.Le.bind fun v => Prog.Le.ret fun ⟨h, n⟩ => ⟨h, fun y _ => n y⟩) A)
  have h := (hierarchy _ _ _ _ (model F T N) (.random Oracle.dist) C A
    ⟨fun _ _ _ _ => pure ⟨0, ∅, [], ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0, 0, 0⟩, Eq⟩ fun _ _ h => h).2.2 4
  exact ⟨a, h.2.1.trans a, h.1.trans (h.2.1.trans a)⟩
end Graupel.Flat
