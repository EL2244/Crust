import MoulinMajority.Witness.Controls.RunShowLockPlan
import MoulinMajority.Witness.Controls.RunShowWalkDet
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem drew_skip (j : Party G3) (w : World G3) : DrewSeat j (skipW w) ↔ DrewSeat j w := by
  simp only [DrewSeat, skipW, List.mem_map]
  constructor
  · rintro ⟨b, ⟨b', hb', rfl⟩, h⟩; exact ⟨b', hb', h⟩
  · rintro ⟨b, hb, h⟩; exact ⟨skipRun b, ⟨b, hb, rfl⟩, h⟩

theorem copy_first (T : Table G3) (δ : Party G3 → ℕ → Pair) (v : World G3) (b : PrepRun G3) (κ : PrepResult G3) :
    (copyMode T δ).firstCommit (skipW v) b κ = (copyMode T δ).firstCommit v b κ := by
  simp [fixedMode, fixDith, Mode.fixT, mode']

theorem copy_table (T : Table G3) (δ : Party G3 → ℕ → Pair) (v : World G3) :
    (copyMode T δ).table (skipW v) = (copyMode T δ).table v := by
  simp [fixedMode, fixDith, Mode.fixT, mode', skipW]

theorem copy_dith (T : Table G3) (δ : Party G3 → ℕ → Pair) (v : World G3) (b : PrepRun G3) :
    (copyMode T δ).dither (skipW v) b = (copyMode T δ).dither v b := by
  simp [fixedMode, fixDith, Mode.fixT, mode', drew_skip]
end MoulinMajority.Ablation.Game
