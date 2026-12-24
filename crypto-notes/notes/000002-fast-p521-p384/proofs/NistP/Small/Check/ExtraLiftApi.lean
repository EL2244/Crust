import NistP.Small.Check.Api
/-! # lift for one point, as the calls of public.h use it (not trusted: Small/Extra/LiftApi.lean) -/
namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ : Type} (S : Sig α δ) (K : Consts)

/-- The point whose compressed form has these bytes; go gets the bytes of x and y. -/
def lifting (byte same : Nat → δ) (bad : RTree δ) (go : List δ → RTree δ) : RTree δ :=
  let t := Lift.treeOn S K.size K.bits K.halfY (S.num K.b) (fun _ => same) 1
  .fork [] (f S "below" [Lift.abscissa S K.size (fun _ => byte) 0, S.num K.p]) (.fork (needs t) (nth S (vals t) 0) bad (go (vals t).tail)) bad
end NistP.Small.Expect
