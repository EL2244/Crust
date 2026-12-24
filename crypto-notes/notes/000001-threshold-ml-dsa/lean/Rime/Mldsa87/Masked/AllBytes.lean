import Rime.Mldsa87.Masked.Proof.HashBytes.Idle
import Rime.Mldsa87.Masked.Proof.HashBytes.Live
import Rime.Mldsa87.Masked.Proof.HashBytes.Small
import Rime.Mldsa87.Masked.Proof.HashBytes.Top
import Rime.Mldsa87.Masked.Proof.NumTop
import Rime.Mldsa87.Proof.HashBytes.WideWit
/-! # The masked form at ML-DSA-87: the claims on the inner game on both hashes, with their witnesses -/
namespace Rime.Mldsa87.MaskedForm.Joined
theorem small : Small := small_of quantum_of Num.claims.2
theorem witnessed : Witnessed := ⟨⟨runs, met, idle⟩, balds, Wide.tied, Wide.needed, Wide.shared, Wide.needsSizes, Wide.halves⟩
/-- The claims of Rime.Mldsa87.Masked.Statement.Bytes and Rime.Mldsa87.Masked.Statement.BytesNumber. -/
theorem all : Claims ∧ Small ∧ Witnessed := ⟨claims, small, witnessed⟩
end Rime.Mldsa87.MaskedForm.Joined
