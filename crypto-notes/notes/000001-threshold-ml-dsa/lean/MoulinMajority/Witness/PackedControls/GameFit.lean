import MoulinMajority.Witness.PackedControls.GameFitRare2
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
theorem losesOn : ∃ A Bad, LosesOn A Bad := ⟨A5, Bad5, loses_at, rare5⟩
theorem fitBeats : FitBeats := fitBeats_of ok5 small5 keeps5 (loses5_of losesOn.choose_spec.choose_spec)
end MoulinMajority.Packed.Ablation.Game.Fit
