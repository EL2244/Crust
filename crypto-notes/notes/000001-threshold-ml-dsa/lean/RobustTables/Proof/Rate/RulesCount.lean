import RobustTables.Proof.Rate.Plan
import MoulinTables.Proof.Counts
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The calls of the base game on the hash and the vault -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (Costs costs_iff)
open MoulinTables.Counted (Short act_kept serve_kept leaves_map)
open MoulinTables.Wire.Ends (leaves_via leaves_bind)

theorem counted : Counted := fun p C C' Q α A h m hh hm => by
  refine costs_iff.1 ((serve_kept (I := fun s : (Spare × Ends.Told) × Book p => Short s.2) ?_ (Costs.two hh hm 1 600) _ fun _ _ _ e => by cases e).le (by omega))
  rintro (z | x | y | n) ⟨⟨U, said⟩, B⟩ i
  · exact ⟨(Costs.call le_rfl).map, leaves_map fun _ => i⟩
  · have step : Costs (fun _ => 1) (Book.step C C' Q x B) 600 ∧ Leaves (Short ·.2) (Book.step C C' Q x B) := by
      unfold Book.step
      split
      · exact act_kept (j := 1) (a := 1) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => by omega) (by omega) _ x i
      · split
        · split_ifs; exacts [⟨trivial, i⟩, ⟨(Costs.call (by omega)).map, leaves_map fun _ => i⟩]
        · exact ⟨trivial, i⟩
    simp only [baseAct]
    split_ifs
    · refine ⟨Costs.map (Costs.via ?_ step.1), leaves_bind (f := fun _ => pure _) (leaves_via _ step.2) fun _ e => e⟩
      rintro (z | z) <;> exact Costs.call le_rfl
    · exact ⟨trivial, i⟩
  · simp only [baseAct]
    split_ifs
    · exact ⟨(Costs.call (by simp)).map, leaves_map fun _ => i⟩
    · exact ⟨trivial, i⟩
  · exact ⟨trivial, i⟩

end RobustTables.Rate
