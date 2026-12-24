import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Masked.Statement.Bytes
import Rime.Proof.LateKeys.Base
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
/-! # Rime at ML-DSA-87: the row of the distinguisher of ML-KEM-1024 that draws keys late -/
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Tool.Hyb
variable {G : Setting} {T : Signer G}
/-- The row of IND-CCA in run r, for the distinguisher that draws keys late. -/
def RowKemLate (C : Whole.Coding T) (whole : Bool) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let M := toMat T; let U := upper C' ld T r; let n := work G w * (work G w + 2)
  ∀ c j i, Behind C whole (M.comp ((U.comp (toKem T c C' ld)).comp (toPairLate G.W.kem (G.n ^ 2) j i))) (fun _ => false)
    (fun A => (toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run (M.run A)))) (fun _ => ((), (), ()))
    (fun _ => True) 2 (4 * n + 3)
end Rime.Mldsa87.Wide
namespace Rime.Mldsa87.MaskedForm
/-- This distinguisher as a quantum program around the adversary on both hashes. A slot makes at most two calls of private
random functions, which are taken as given, or three for whole streams. -/
def LateRows : Prop := Joined.Each fun ρ _ w whole C' ld _ => ∀ r, Wide.RowKemLate (Joined.code w) whole (Share.work ρ) C' ld r
end Rime.Mldsa87.MaskedForm
