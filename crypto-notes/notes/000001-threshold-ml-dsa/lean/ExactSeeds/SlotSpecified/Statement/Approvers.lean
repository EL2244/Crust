import ExactSeeds.SlotSpecified.Statement.Met
import ExactSeeds.SlotBatch.Statement.Approvers
/-! # The instance on the engine as specified, with 17 approvers among 25 holders -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Common
open SlotRuns (Engine)
open SeedEngine.Specified (Sizes)

/-- **All premises hold together with 17 approvers,** as in `Met`. -/
def ApprovingMet : Prop := ∀ lever brief again : Bool, ∃ Γ : Profile, Approving Γ 17 ∧
  ∀ (aes : Bool) (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (z : Sizes) (β : ℕ) (P : SeedEngine.Setup.Setting),
    Z.Instance expandA C z β aes lever brief again P
end ExactSeeds.SlotBatch.Joined.Specified
