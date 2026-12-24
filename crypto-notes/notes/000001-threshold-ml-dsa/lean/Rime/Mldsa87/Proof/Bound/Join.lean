import Rime.Mldsa87.Proof.Bound.Row
import Rime.Mldsa87.Proof.BoxBuilt
import Rime.Mldsa87.Proof.BoxTopGiven
import Rime.Mldsa87.Proof.CommitmentBox.Built
import Rime.Mldsa87.Proof.EndBuilt
import Rime.Mldsa87.Proof.KeyGeneration.Top
import Rime.Mldsa87.Proof.MarkPolyTop
import Rime.Mldsa87.Proof.MarkTop
import Rime.Mldsa87.Proof.Stamped.Top
import Rime.Mldsa87.Proof.ToolLookTop
import Rime.Mldsa87.Proof.ViaZero
open Rime.Lemmas.OneRound
namespace Rime.Mldsa87.Bound
theorem layers (box : Box.Bound) : Layers := ⟨tools, Keygen.claims, Share.sessions, Share.shape, box, Stamped.order,
  Mark.counted, Mark.markRule, Mark.numbers, Mark.grid, Mark.bound, More.meets, meetsLooks⟩
theorem claims_of (box : Box.Bound) : Claims :=
  have H := layers box
  ⟨bound H, counted_of H, quantum_of H, host,
    rows_of tools Common.Hop.lasts Share.shape (Box.shape given) Keygen.claims (Tokens.shape given) (Ideal.shape given), unrolled tools,
    sides_of tools (Box.shape given) Keygen.claims (Tokens.shape given) (Ideal.shape given), weights H⟩
end Rime.Mldsa87.Bound
