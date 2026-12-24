import ExactSeeds.Robust.Proof.Accounts
import ExactSeeds.Robust.Proof.Box
import ExactSeeds.Robust.Proof.StepStart
import ExactSeeds.Robust.Proof.StepReply
import ExactSeeds.Robust.Proof.Luck
import ExactSeeds.Robust.Proof.Vault
import ExactSeeds.Robust.Proof.TopStandard
import RobustTools.Proof.Words
import RobustTools.Proof.TalliesTop
import RobustTools.Proof.Accounts
/-! The hops joined. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup

theorem steps : Steps := fun X μ x => by
  rcases x with (y | z) | x
  · exact y.elim
  · exact step_hash X μ z
  cases x
  exacts [step_fix X μ _ _, step_plain X μ _, step_offer X μ _, step_go X μ _, step_verdict X μ _ _ _ _, step_start X μ _ _ _,
    step_audit X μ _ _, step_reply X μ _ _ _ _ _ _, step_account X μ _ _, step_answer X μ _ _]
theorem realizes_from (words : RobustTools.Words) (tallies : RobustTools.Tallies) (accounts : RobustTools.Accounts) : Realizes :=
  realizes_of (hopAccounts_of accounts) (hopBox_of words tallies) (hopMid_of steps) hopVault
theorem realizes : Realizes := realizes_from RobustTools.Proof.words RobustTools.Proof.tallies RobustTools.Proof.accounts
theorem toValues : ToValues := toValues_of realizes
theorem onPoints : OnPoints := onPoints_of toValues
theorem pointsAsWritten : AsWritten := pointsAsWritten_of toValues
theorem pointsAtDesign : AtDesign := pointsAtDesign_of toValues
end ExactSeeds.Robust.Proof
