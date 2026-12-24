import ExactSeeds.Shares.Witness.ControlsPlay
import ExactSeeds.Shares.Witness.Engine
/-! # The short program at the sizes of the design -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Common Engine

/-- **The premises of the claims hold together with a run that reaches Top.** Among three holders with holder 0 corrupt there is an engine at
the sizes of the design that meets all premises. On it the short program keeps to small counts, both honest holders send Top, and the
message is marked as signed with nothing released, in every world and for every key. -/
theorem play_met : ∃ (G : Engine (three design)) (a₀ : Fin G.most), G.Fits {0} (q ^ 11) ∧ G.Sized ∧
    ∀ (ρ : Rule) (x : Choices G ρ) (W : World) (a : Rho × Mat) (s : Pair),
      Counts.Bound ⟨1, 2, 1, 0, 0⟩ (x.play W a₀ (a, image a.2 s)) ∧
      Leaves (fun y => y.1 ≠ none ∧ y.2 = ([x.msg], [])) (G.onShares ρ W {0} 1 a s (x.play W a₀ (a, image a.2 s))) :=
  have h := by_pairs (three_valid design) ⟨{0}, rfl⟩ rfl rfl
  ⟨_, ⟨0, Nat.two_pow_pos 16⟩, ⟨three_valid _, h.valid, subset_rfl, by norm_num, least_K⟩, h.sized, fun _ x W a s =>
    ⟨x.play_counts .., x.play_signs W a s h.valid subset_rfl _ le_rfl⟩⟩
end ExactSeeds.Shares.Witness
