import Rime.Mldsa87.Proof.Adaptive.GuessKey
import Rime.Mldsa87.Proof.Adaptive.GuessLast
import Rime.Mldsa87.Proof.Adaptive.GuessOpen
import Rime.Mldsa87.Proof.Adaptive.GuessSess
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)

theorem step_all (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (g : (z : Φ.Z) → Φ.V z) : ∀ y, StepAt Φ tr x g y
  | .inl o => step_ora Φ tr x g o
  | .inr (.corrupt i) => step_corrupt Φ tr x g i
  | .inr (.move (.name p)) => step_name Φ tr x g p
  | .inr (.move (.start j)) => step_start x htr g j
  | .inr (.move (.deliver m r)) => step_deliver x htr g m r
  | .inr (.move (.recover j r)) => step_recover Φ tr x htr g j r
  | .inr (.move (.ack j gid)) => step_ack Φ tr x htr g j gid
  | .inr (.move (.request m y)) => step_request Φ tr x htr g m y
theorem within_le_guess (hst : Φ.Steady) (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (c : ℕ) (k : Counts) (least : Prop)
    (weak : Bool) (A : Player Φ (Output ρ W)) :
    within Φ x c k least weak W.C A ≤ Model.chance x Φ k least weak (guess tr x A) := by
  have : ∀ z, Countable (Φ.V z) := hst.1
  exact within_le_of Φ tr x c k least weak (first_at Φ tr x htr hst.2.2) (step_all Φ tr x htr) (last_at Φ · c k least weak)
    (stays Φ x) (lost Φ c k least weak) A
theorem typed_runs (W : World ρ.n) (z : Ora (signer ρ W)) :
    (call z : Prog (typed (signer ρ W)).O (typed (signer ρ W)).Rep z.Ans).via (typed (signer ρ W)).shown = (typed (signer ρ W)).text z := rfl
end Rime.Mldsa87.MaskedForm.Model.Adaptive
