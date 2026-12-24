import Rime.Mldsa87.Masked.Statement.Bytes
import Rime.Mldsa87.Proof.End.Faces.Spec
/-! # The masked form at ML-DSA-87: the reductions of the end at key-only forgery, on both hashes

The four reductions of Four, in the form Behind, which has no clause on the usual model of quantum calls. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Mldsa87.MaskedForm.Bound (Choice Written Four)
variable {ρ : Row} {W : World ρ.n}
/-- The four rows in run r, behind toWide and below planted. -/
def EndAt (w : Wire (Masked.setting ρ W)) (whole : Bool) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let s := Share.work ρ; let k := width (Masked.setting ρ W)
  let n := atop (Masked.setting ρ W) s 2 (2 * s + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5)))
  Four (Core.Many.frame ρ W x.tries) (planted (Masked.signer ρ W) C' ld r) (Share.toSums C') (Core.Many.toIdeal C') stored (·.cells)
    (·.1.Fits ld) (Bound.Cells W.qC) (fun X o' G d f => Behind (code w) whole X o' G d f k n)
    fun X o' G d f => Behind (code w) whole X o' G d f k n
/-- The four rows at each row of parameters, encoding, kind of adversary and run. -/
def EndRows : Prop := Each fun _ _ w whole C' ld x => ∀ r, EndAt w whole C' ld x r
end Rime.Mldsa87.MaskedForm.Joined
