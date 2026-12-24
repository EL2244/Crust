import Rime.Mldsa87.Masked.Proof.Bound.Bound
import Rime.Mldsa87.Masked.Proof.Bound.Names
import Rime.Mldsa87.Masked.Proof.Bound.Row
import Rime.Mldsa87.Masked.Proof.Bound.RowSide
import Rime.Mldsa87.Masked.Proof.Box.Top
import Rime.Mldsa87.Masked.Proof.Figures.Join
import Rime.Mldsa87.Masked.Proof.Msis
import Rime.Mldsa87.Masked.Proof.Recorded.Zero
import Rime.Mldsa87.Masked.Proof.Sessions.All
import Rime.Mldsa87.Proof.KeyGeneration.Top
import Rime.Mldsa87.Proof.ToolLookTop
namespace Rime.Mldsa87.MaskedForm.Bound
theorem claims_of (key : Keygen.Claims) (masked : Share.Sessions) : Claims :=
  have H : Layers := ⟨tools, key.1, key.2.1, key.2.2.1, Sess.twice tools, masked, Share.shape, Core.boundMasked tools,
    Numbers.holdsMasked, Constants.rows_fine, Recorded.masked, meetsLooks⟩
  ⟨bound H, counted_of H, quantum_of H, host, rows_of tools Common.Hop.lasts key.2.2.2.2.1 key.2.2.2.2.2, names,
    sides_of tools key.2.2.2.2.1 key.2.2.2.2.2⟩
theorem claims : Claims := claims_of Keygen.claims (Share.sessions tools)
end Rime.Mldsa87.MaskedForm.Bound
