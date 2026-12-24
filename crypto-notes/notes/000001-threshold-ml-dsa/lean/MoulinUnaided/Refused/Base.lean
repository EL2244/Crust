import MoulinUnaided.Refused.Main
/-! # The claims of Refused/Statement in the forms that the higher forms use -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Moulin
def ToCoreBorn : Prop := ∀ Q C A, Q.names = 1 → Refused.forgery Q C A ≤ (Core.game Q).chance (toCore Q C A)
def OnlineBorn : Prop := ∀ Q C A, Q.names = 1 →
  Refused.forgery Q C A ≤ (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks
def ComposesBorn : Prop := IdealSigner.Classical → Refused.Secure
theorem toCore_holdsBorn : ToCoreBorn := fun Q C A h => ((Refused.online Q C A).2 h).1
theorem onlineBorn : OnlineBorn := fun Q C A h => ((Refused.online Q C A).2 h).2
theorem composesBorn : ComposesBorn := Refused.Proof.secure
end MoulinUnaided
