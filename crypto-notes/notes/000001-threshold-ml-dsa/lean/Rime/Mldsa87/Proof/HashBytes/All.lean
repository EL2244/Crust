import Rime.Mldsa87.Proof.HashBytes.Facts
import Rime.Mldsa87.Proof.HashBytes.FactsCtl
import Rime.Mldsa87.Proof.HashBytes.Idle
import Rime.Mldsa87.Proof.HashBytes.Live
import Rime.Mldsa87.Proof.HashBytes.Small
import Rime.Mldsa87.Proof.HashBytes.WideWit
namespace Rime.Mldsa87.Joined
theorem claims : Claims := claims_from Streamed.facts
theorem small : Small := small_of claims.2.2.1 lines
theorem witnessed : Witnessed := ⟨⟨runs, met, idle⟩, shorts, needsShare, needsColumns, balds,
  Wide.tied, Wide.needed, Wide.shared, Wide.needsSizes, Wide.halves⟩
theorem all : Claims ∧ Small ∧ Witnessed := ⟨claims, small, witnessed⟩
end Rime.Mldsa87.Joined
