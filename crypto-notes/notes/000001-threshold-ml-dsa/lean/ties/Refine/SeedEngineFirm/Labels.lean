import Refine.SeedEngineFirm.Statement.Labels
import Refine.SeedEngine.Labels
/-! # The claims on labels -/
namespace Refine.SeedEngineFirm.Labels
open Refine.SeedEngine Refine.SeedEngine.Labels

def uses : List Use :=
  [.name, .tally, .commit, .root, .lock, .coins, .spot, .rows, .statement, .account, .accountCoins, .summary, .wordName, .padName]
theorem listed (u : Use) : u ∈ uses := by cases u <;> simp [uses]
theorem nodup : (uses.map fun u => text u.label).Nodup := by decide +kernel
theorem outside : ∀ u ∈ uses, ∀ i, text u.label ≠ text (SeedEngine.Labels.asks i).label := by decide +kernel

theorem apart : Apart := by
  refine ⟨fun u u' => ?_, fun u c => ?_, fun nm g j e nm' g' j' e' a a' b b' c c' h => ?_⟩
  · exact List.inj_on_of_nodup_map nodup (listed u) (listed u')
  · exact ask_rank c ▸ outside u (listed u) _
  · simp only [committed, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := List.append_inj h (a.trans a'.symm)
    obtain ⟨rfl, h₂⟩ := List.append_inj h₁ (b.trans b'.symm)
    exact ⟨rfl, rfl, front (n := 1) c c' h₂⟩

theorem made : Made := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

end Refine.SeedEngineFirm.Labels
