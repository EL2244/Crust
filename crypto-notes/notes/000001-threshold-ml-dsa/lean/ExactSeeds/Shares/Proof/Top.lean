import ExactSeeds.Shares.Proof.Box
import ExactSeeds.Shares.Proof.StepPlain
import ExactSeeds.Shares.Proof.StepStart
import ExactSeeds.Shares.Proof.StepReply
import ExactSeeds.Shares.Proof.Luck
import ExactSeeds.Shares.Proof.TopJoin
import ExactSeeds.Shares.Statement.Completes
/-! The hops joined. -/
noncomputable section
namespace ExactSeeds.Shares.Proof
open Classical Finset Function Common Engine Setup

theorem step : Step := fun X μ x => by
  rcases x with (y | z) | x
  · exact y.elim
  · exact step_hash X μ z
  cases x
  exacts [step_fix X μ _ _, step_plain X μ _, step_offer X μ _, step_go X μ _, step_verdict X μ _ _ _ _, step_start X μ _ _,
    step_approved X μ _ _ _, step_reply X μ _ _ _ _]
theorem realizes_of (h₁ : HopBox) (h₂ : HopMid) (h₃ : HopVault) : Realizes := joined h₁ h₂ h₃
theorem realizes : Realizes := realizes_of hopBox (hopMid_of step) hopVault
end ExactSeeds.Shares.Proof
