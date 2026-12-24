import Moulin.Proof.Signer.U.GEndKeep
import Moulin.Proof.Signer.U.GEndWin
noncomputable section
namespace Moulin.Proof.FirmUp.End

theorem steps : Steps :=
  ⟨fun _ _ t => Inv t, fun G _ => inv_init G, fun _ _ _ x _ F I r hr => keeps F I x r hr,
    fun _ _ _ o n _ F I => ends F I o n⟩
end Moulin.Proof.FirmUp.End
