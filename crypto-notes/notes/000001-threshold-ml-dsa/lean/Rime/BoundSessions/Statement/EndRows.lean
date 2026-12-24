import Rime.BoundSessions.Proof.End.ByteSpec
import Rime.BoundSessions.Proof.Sessions.ForgeRowSpec
import Rime.BoundSessions.Statement.Inner
/-! # Bound sessions: the key-only forgers as quantum programs -/
open Rime.Bound
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (points)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice EachMasked Four OnRow SolverAt Written atop mark)
export Common.Hop (Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (With atop of read)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.End
open Rime.Bound (Choice OnRow SolverAt Written atop)
open Common.Hop (Solver)
variable {ρ : Row} {W : World ρ.n}
/-- The key-only forger and the solvers beside it as quantum programs, on typed oracles. -/
def Bound.EndRows : Prop := EachMasked fun ρ W C' ld x => ∀ r,
  let k := width (Masked.setting ρ W); let n := atop (Masked.setting ρ W) (Share.work ρ) 2 (below ρ x)
  Recorded C' x (toDealt (Sg ρ W) C' ld r) (·.2.1.data) (·.Fits ld) (fun X o' G d f => SolverAt 2 X Call.isOra o' G d f k n)
    fun X o' G d f => Solver X Call.isOra o' G d f k n True
/-- The same on bytes, for both readings of the streams. -/
def Whole.EndRows : Prop := EachMasked fun ρ W C' ld x => ∀ r (C : Whole.Coding (Sg ρ W)) whole,
  let P := @Whole.Past _ _ C whole (width (Masked.setting ρ W)) (atop (Masked.setting ρ W) (Share.work ρ) 2 (below ρ x))
  Recorded C' x (toDealt (Sg ρ W) C' ld r) (·.2.1.data) (·.Fits ld) @P @P
/-- The same with SHAKE128 under ExpandA. -/
def Wide.EndRows : Prop := EachMasked fun ρ W C' ld x => ∀ r,
  let k := width (Masked.setting ρ W); let n := Rime.Wide.atop (Masked.setting ρ W) (Share.work ρ) 2 (below ρ x)
  Recorded C' x (Wide.planted (Sg ρ W) C' ld r) Wide.stored (·.1.Fits ld)
    (fun X o' G d f => SolverAt 2 X Wide.mark o' G d f k n) fun X o' G d f => Solver X Wide.mark o' G d f k n True
/-- The rows on the three faces. -/
def ForgeRows : Prop := Bound.EndRows ∧ Whole.EndRows ∧ Wide.EndRows
end Rime.BoundSessions
