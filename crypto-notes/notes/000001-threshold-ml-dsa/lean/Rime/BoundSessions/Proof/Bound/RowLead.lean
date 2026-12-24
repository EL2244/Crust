import Common.Hops.Proof.SolverShape
import Rime.BoundSessions.Proof.Bound.Statement.Rows
import Rime.BoundSessions.Proof.KeyGeneration.EndCode
import Rime.BoundSessions.Proof.KeyGeneration.EndShapeTop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit)
export Common.Hop (ShapedAbove)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
variable (tl : Tools)
include tl in
theorem leads_dealt {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) (adds : Prop) :
    ShapedAbove (toDealt T C' ld r) Call.isOra Dealt.Call.isOra (·.2.1.data) (·.Fits ld) (max · (width G))
      (work G w * (work G w + width G + 1)) 1 (width G) adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Shape.profiled tl G T C' ld w r h
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨Sort.coded T C' ld le_rfl, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.ora (.s x), rfl, rfl⟩
  | f y => exact ⟨.ora (.f y), rfl, rfl⟩
  | _ => cases hy
end Rime.BoundSessions.Bound
