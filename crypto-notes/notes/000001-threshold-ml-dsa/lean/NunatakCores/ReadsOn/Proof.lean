import NunatakCores.ReadsOn.Statement
import NunatakCores.Wire.All.Proof.Top
import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace NunatakCores.ReadsOn
open Common _root_.ReadsOn Wire Wire.All
open MoulinCores (costs_iff)

theorem step : Step := fun p Γ R e C' Q K A h m hl hr => by
  refine within_pr (costs_iff.1 ?_) le_rfl
  rw [All.signingMany_eq]
  intro d _
  show MoulinCores.Costs _ (A.serve (All.anyHost e C' Q d) _ >>= _) _
  refine MoulinCores.Costs.bind (a := 1 * h + 4 * m) (b := 4) (MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr 1 4) _) (fun r => ?_) (by simp)
  · rintro (x | x) st
    exacts [(MoulinCores.Costs.call le_rfl).map, (All.costs_move e C' Q _ _ _ _).map.map]
  · exact MoulinCores.Costs.bind (b := 0) (.of_calls (Prog.Calls.accepts Prog.Calls.call_one ..)) (fun _ => trivial) le_rfl
theorem lead_of (l : All.Unforgeable) : Lead := fun p Γ R e C' Q K _ A h m ε a b c d f hl hr =>
  (step p Γ R e C' Q K A h m hl hr).mono (add_le_add (l p Γ R e C' Q K A h m ε a b c d f hl hr) le_rfl)
end NunatakCores.ReadsOn
