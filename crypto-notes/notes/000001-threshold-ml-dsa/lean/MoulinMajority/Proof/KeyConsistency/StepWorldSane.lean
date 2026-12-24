import MoulinMajority.Proof.FlowBase
import MoulinMajority.Proof.KeyConsistency.AboveFam
noncomputable section
namespace MoulinMajority.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem sane_passed {w : World G} (L : List (SessionId G × (Party G → OutputShares))) (e : L.map (·.1) = w.committed.map (·.1))
    (h : w.Sane Task.plan) : ({ w with committed := L } : World G).Sane Task.plan := by
  obtain ⟨⟨runs, count, tables, tags, passed⟩, seen⟩ := h
  refine ⟨⟨fun c a hc => ?_, count, tables, tags, by simpa only [e] using passed⟩, seen⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := runs c a hc
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
theorem plant_passed_fst (z : Upst G) (n : ℕ → Omega) : (z.plant n).1.committed.map (·.1) = z.1.committed.map (·.1) := by
  simp only [Upst.plant, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 z.1.committed, List.map_map]
  rfl
theorem sane_plant (z : Upst G) (n : ℕ → Omega) (h : z.1.Sane Task.plan) : (z.plant n).1.Sane Task.plan :=
  sane_passed _ (plant_passed_fst z n) h
end MoulinMajority.Key.SW
