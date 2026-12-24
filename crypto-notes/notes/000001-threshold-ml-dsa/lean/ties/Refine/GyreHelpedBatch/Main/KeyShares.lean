import Refine.GyreHelpedBatch.Proof.KeyShares
import Refine.GyreHelpedBatch.Proof.KeyAgree
/-! # Top theorems on the secret shares, the names and the take of key generation -/
namespace Refine.GyreHelpedBatch

theorem secretsTrue : SecretsTrue := KeyJoin.secretsTrue_holds
theorem keyNamed : KeyNamed := KeyJoin.keyNamed_holds
theorem entered : Entered := KeyJoin.entered_holds
theorem keptShare : KeptShare := KeyJoin.keptShare_holds
theorem formsTrue : FormsTrue := KeyJoin.formsTrue_holds
theorem formsAgree : FormsAgree := KeyJoin.formsAgree_holds
theorem takesForms : TakesForms := KeyJoin.takesForms_holds
end Refine.GyreHelpedBatch
