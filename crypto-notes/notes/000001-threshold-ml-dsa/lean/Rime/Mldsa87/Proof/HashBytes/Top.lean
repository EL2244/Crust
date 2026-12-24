import Rime.Mldsa87.Proof.Bound.Join
import Rime.Mldsa87.Proof.BoxTop
import Rime.Mldsa87.Proof.HashBytes.TopRow
import Rime.Mldsa87.Proof.ToolPairTop
namespace Rime.Mldsa87.Joined
theorem lines : Lines := by unfold Lines Streamed.Bases; decide +kernel
theorem claims_given (box : Box.Bound) (F : Streamed.Facts) : Claims :=
  have H := Bound.layers box
  ⟨bound H F, counted_of H F, quantum_of H F meetsPaired, Wide.host,
    rows_of tools Common.Hop.lasts Share.shape (Box.shape given) Keygen.claims (Tokens.shape given) (Ideal.shape given),
    sides_of tools (Box.shape given) Keygen.claims (Tokens.shape given) (Ideal.shape given), codes, Wide.facts, F, same, lines⟩
theorem claims_from (F : Streamed.Facts) : Claims := claims_given Box.bound_holds F
end Rime.Mldsa87.Joined
