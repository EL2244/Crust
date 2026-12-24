import Rime.Mldsa87.Proof.BoxLateAsk
import Rime.Mldsa87.Proof.BoxLateTop
namespace Rime.Mldsa87.Box
theorem lates : Lates := Late.lates_of_steps fun _ _ _ _ _ _ _ _ => ⟨Late.step_commit, Late.step_off, Late.step_ask⟩
end Rime.Mldsa87.Box
