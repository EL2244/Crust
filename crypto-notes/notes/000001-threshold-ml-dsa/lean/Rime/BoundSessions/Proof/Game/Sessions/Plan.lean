import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Proof.Game.Sessions.Down
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

abbrev strict : Tests := ⟨true, true⟩

abbrev offers (l : Log ρ W) : ℕ := l.countP (·.2.2 matches .offer)
structure Logs (l l' : Log ρ W) : Prop where
  same : l'.filter (fun y => !(y.2.2 matches .offer)) = l.filter fun y => !(y.2.2 matches .offer)
  twice : offers l' ≤ 2 * offers l
def Links.first : Links := ()

def Fits (k : Counts) (l : Log ρ W) : Prop := offers l ≤ k.qOff ∧ ∀ gid,
  (under (G := setting ρ W) l gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) l gid)) ≤ k.qS

namespace Plan
def Logged : Prop := ∀ (ρ : Row) (W : World ρ.n) (l l' : Log ρ W), Logs l l' → (∀ n : Log ρ W, Logs (n ++ l) (n ++ l')) ∧
  (∀ (n : Log ρ W) gid j, 1 ≤ offers n → Logs (n ++ l) ((gid, j, .offer) :: (n ++ l'))) ∧
  ∀ gid j x, ¬ (x matches .offer) → ((j, x) ∈ under (G := setting ρ W) l' gid ↔ (j, x) ∈ under (G := setting ρ W) l gid)
end Plan
end Rime.BoundSessions.Model
