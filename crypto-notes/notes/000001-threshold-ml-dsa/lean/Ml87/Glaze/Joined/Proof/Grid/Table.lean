import Ml87.Glaze.Joined.Proof.Grid.Rows
/-! # The figures of the map, key by key -/
namespace Glaze.Game.Joined
open Finset Classical

theorem wide0 : Sharp keys[0] 1 0.9995 16383 0.005 ∧ Sharp keys[0] 0.663 0.6622 16383 0.039 := by unfold Sharp; decide +kernel
theorem wide1 : Sharp keys[1] 1 0.9995 16383 0.005 ∧ Sharp keys[1] 0.663 0.6622 16383 0.039 := by unfold Sharp; decide +kernel
theorem wide2 : Sharp keys[2] 1 0.9995 16383 0.005 ∧ Sharp keys[2] 0.663 0.6622 16383 0.039 := by unfold Sharp; decide +kernel
theorem wide3 : Sharp keys[3] 1 0.9995 16383 0.005 ∧ Sharp keys[3] 0.663 0.6622 16383 0.039 := by unfold Sharp; decide +kernel
theorem wide4 : Sharp keys[4] 1 0.9995 16383 0.005 ∧ Sharp keys[4] 0.663 0.6622 16383 0.039 := by unfold Sharp; decide +kernel
theorem wide5 : Sharp keys[5] 1 0.9995 16383 0.005 ∧ Sharp keys[5] 0.663 0.6622 16383 0.039 := by unfold Sharp; decide +kernel
theorem narrow12 : Sharp keys[12] 0.7 0.6995 1023 0.0005 ∧ Sharp keys[12] 0.45 0.4498 1023 0.1059 := by unfold Sharp; decide +kernel
theorem narrow13 : Sharp keys[13] 0.7 0.6995 1023 0.0005 ∧ Sharp keys[13] 0.45 0.4498 1023 0.1059 := by unfold Sharp; decide +kernel
theorem narrow14 : Sharp keys[14] 0.7 0.6995 1023 0.0005 ∧ Sharp keys[14] 0.45 0.4498 1023 0.1059 := by unfold Sharp; decide +kernel
theorem narrow15 : Sharp keys[15] 0.7 0.6995 1023 0.0005 ∧ Sharp keys[15] 0.45 0.4498 1023 0.1059 := by unfold Sharp; decide +kernel
theorem narrow16 : Sharp keys[16] 0.7 0.6995 1023 0.0005 ∧ Sharp keys[16] 0.45 0.4498 1023 0.1059 := by unfold Sharp; decide +kernel
theorem narrow17 : Sharp keys[17] 0.7 0.6995 1023 0.0005 ∧ Sharp keys[17] 0.45 0.4498 1023 0.1059 := by unfold Sharp; decide +kernel
theorem keys_sharp : ∀ ρ ∈ keys, ρ.T < ρ.N → ρ.N ≤ 25 ∧ if Narrow ρ then Sharp ρ ρ.width.1 0.6995 1023 0.0005 ∧ Sharp ρ ρ.width.2 0.4498 1023 0.1059
    else Sharp ρ ρ.width.1 0.9995 16383 0.005 ∧ Sharp ρ ρ.width.2 0.6622 16383 0.039 := fun ρ h lt => by
  obtain ⟨n, e⟩ := (by decide +kernel : ∀ ρ ∈ keys, ρ.T < ρ.N → ρ.N ≤ 25 ∧
    ((ρ.width = (1, 0.663) ∧ ∃ σ ∈ [keys[0], keys[1], keys[2], keys[3], keys[4], keys[5]], ρ.T = σ.T ∧ ρ.N = σ.N ∧ ρ.α = σ.α ∧ ρ.α₀ = σ.α₀ ∧ ρ.groups = σ.groups ∧ ρ.fixed = σ.fixed) ∨
      ρ.width = (0.7, 0.45) ∧ ∃ σ ∈ [keys[12], keys[13], keys[14], keys[15], keys[16], keys[17]], ρ.T = σ.T ∧ ρ.N = σ.N ∧ ρ.α = σ.α ∧ ρ.α₀ = σ.α₀ ∧ ρ.groups = σ.groups ∧ ρ.fixed = σ.fixed)) ρ h lt
  refine ⟨n, ?_⟩
  rcases e with ⟨w, σ, hσ, e⟩ | ⟨w, σ, hσ, e⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  · rw [if_neg (by unfold Narrow; rw [w]; norm_num), w]
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [wide0.imp (·.congr e) (·.congr e), wide1.imp (·.congr e) (·.congr e), wide2.imp (·.congr e) (·.congr e), wide3.imp (·.congr e) (·.congr e),
      wide4.imp (·.congr e) (·.congr e), wide5.imp (·.congr e) (·.congr e)]
  · rw [if_pos (by unfold Narrow; rw [w]; norm_num), w]
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [narrow12.imp (·.congr e) (·.congr e), narrow13.imp (·.congr e) (·.congr e), narrow14.imp (·.congr e) (·.congr e), narrow15.imp (·.congr e) (·.congr e),
      narrow16.imp (·.congr e) (·.congr e), narrow17.imp (·.congr e) (·.congr e)]

end Glaze.Game.Joined
