import Rime.Proof.LateKeys.Wide
import Rime.Statement.Reductions
/-! # Rime: the distinguisher of ML-KEM-1024 that draws keys late -/
noncomputable section
namespace Rime
open Classical Shared.Games Shared.GamesRime Common Rime.Model Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}
/-- The distinguisher for ML-KEM-1024 of Rime.Statement.Reductions, but it draws the seed of a run's key when a call first
needs it, and not the seeds of all runs up to the cap. -/
def kemDistinguisherLate (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r j : ℕ) (i : Fin W.qRun) (B : Inner ρ W) :=
  (Tool.Hyb.toPairLate (setting ρ W).W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) (Model.claim weak) U dl).run (runStage U dl r B))
/-- This distinguisher as a quantum program around the adversary. A slot makes at most two calls of private random
functions, which are taken as given, and the program makes about 2^36 calls of its own for each move. -/
def LateRows : Prop := EachMasked fun ρ W U dl _ => ∀ r, Wide.RowKemLate (Masked.signer ρ W) (Share.work ρ) U dl r
end Rime
