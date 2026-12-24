import Gyre.Async.Proof.Keys.CircTrue
import Gyre.Async.Proof.Keys.GoodFits
import Gyre.Async.Proof.Keys.Run
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game.Sg.Sign Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}

theorem signAt (E : Env L) (ω : Ω I) {s : Sd L} (hs : s.hd.kind = .sign) :
    SignAt (E.c ω) E.p ω.H (E.p.keyAt E.u s) s where
  mode := funext fun _ => funext fun _ => if_pos hs
  forms := rfl
  prods := funext fun _ => funext fun _ => funext fun _ => if_pos hs
  reads := funext fun _ => funext fun _ => if_pos hs
  npre := funext fun _ => if_pos hs
  nattempts := funext fun η => tau_eq E.p s η
  runs := by
    funext η vals st
    show (decide (Plan.Allowed s η) && Plan.mayRun E.p.counts E.p.roots s vals st &&
        (if s.hd.kind = .sign then _ else _)) =
      (decide (Plan.Allowed s η) && Plan.mayRun E.p.sizes E.p.ways s vals st && _)
    rw [if_pos hs, Plan.mayRun, Plan.mayRun, if_pos hs, if_pos hs]
end Gyre.Async.Coupling
