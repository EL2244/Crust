import Pingo.Refused.Ramp.Statement
import Pingo.Refused.Proof
/-! # The three bounds at the adversary behind the swap -/
noncomputable section
namespace Pingo.Refused.Ramp.Proof
open Common Common.Threshold Common.Threshold.Refused Refused.Proof
theorem whole_eq {Γ : Family} (κ : Arith Γ) (C A) : strictAtApproval κ C A = κ.forgery C ((whole κ).swap.run A) :=
  swap_exact _ _ _ _ _ _ (deafWhole κ) ..
theorem middle : Middle := fun Γ C h s deal A N L α a u b c =>
  (strict_eq C A).trans_le (Pingo.middle Γ C h s deal _ N L α a (holds u) b c)
theorem rampSized : RampSized := fun ρ h shape C U s R N a b c d e κ A f u =>
  (congrArg (fun x => N.relayed.Figures ρ _ (x - 1 / 2 ^ 122) _) (whole_eq κ C A)).mpr
    (Pingo.rampSized ρ h shape C U s R N a b c d e κ _ f (Refused.Proof.covers u))
theorem rampLooped : RampLooped := fun ρ h shape C U s R N k n a b c d e κ A f u =>
  (congrArg (fun x => N.relayed.Figures ρ _ (x - 1 / 2 ^ 122) _) (whole_eq κ C A)).mpr
    (Pingo.rampLooped ρ h shape C U s R N k n a b c d e κ _ f (Refused.Proof.covers u))
end Pingo.Refused.Ramp.Proof
