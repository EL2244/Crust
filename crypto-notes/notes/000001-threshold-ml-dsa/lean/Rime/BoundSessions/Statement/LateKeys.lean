import Rime.BoundSessions.Proof.LateKeys.PairWide
import Rime.BoundSessions.Statement.Reductions
/-! # Bound sessions: the distinguisher of ML-KEM-1024 that draws keys late -/
noncomputable section
namespace Rime.BoundSessions
open Classical Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}
/-- The distinguisher for ML-KEM-1024 of Rime.BoundSessions.Statement.Reductions, but it draws the seed of a run's key
when a call first needs it, and not the seeds of all runs up to the cap. -/
def kemDistinguisherLate (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r j : ℕ) (i : Fin W.qRun) (B : Inner ρ W) :=
  (Tool.Hyb.toPairLate (setting ρ W).W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) (Model.claim weak) U dl).run (runStage U dl r B))
/-- This distinguisher as a quantum program around the adversary, on both functions. A slot makes at most two calls of
private random functions, which are taken as given. -/
def LateRows : Prop := EachMasked fun ρ W U dl _ => ∀ r, Wide.RowKemLate (Sg ρ W) (Share.work ρ) U dl r
end Rime.BoundSessions
