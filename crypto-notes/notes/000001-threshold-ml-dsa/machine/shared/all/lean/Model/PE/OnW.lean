import Model.Pack
/-! The values on W as a function of the parts of the parameters that they read. -/
namespace E2E.PE
open Lean.Grind MM Fields

def onWf (src : Nat → Option Nat) (T : Index.Task) (pl S : List Id) (f w : Nat) (v : View) (i : Id) (tr : List Reply) (n : Nat) : FP :=
  match src n with
  | some m => pshare ptP pl S f T.wd T.n1 (v.s.p (.point true)) (tr.headD .nil).prv.gW.p i m
  | none => (returned S w f (tr.getD 4 .nil).prv.gW.p i).getD (n - Packed.Lay.baseW T) 0
theorem onW_eq (R : Par) : R.onW = onWf (Packed.Layout.srcWN R.task) R.task R.places R.S R.f (R.toW 6) := rfl
theorem onWf_some {src T pl S f w v i tr n m} (e : src n = some m) : onWf src T pl S f w v i tr n =
    pshare ptP pl S f T.wd T.n1 (v.s.p (.point true)) (tr.headD .nil).prv.gW.p i m := by simp only [onWf, e]
theorem onWf_none {src T pl S f w v i tr n} (e : src n = none) : onWf src T pl S f w v i tr n =
    (returned S w f (tr.getD 4 .nil).prv.gW.p i).getD (n - Packed.Lay.baseW T) 0 := by simp only [onWf, e]
theorem onW_some {R : Par} {v i tr n m} (e : Packed.Layout.srcWN R.task n = some m) : R.onW v i tr n =
    pshare ptP R.places R.S R.f R.task.wd R.task.n1 (v.s.p (.point true)) (tr.headD .nil).prv.gW.p i m := by
  rw [onW_eq]; exact onWf_some e
theorem onW_none {R : Par} {v i tr n} (e : Packed.Layout.srcWN R.task n = none) : R.onW v i tr n =
    (returned R.S (R.toW 6) R.f (tr.getD 4 .nil).prv.gW.p i).getD (n - Packed.Lay.baseW R.task) 0 := by
  rw [onW_eq]; exact onWf_none e
theorem onW_same {R : Par} {v v' : View} {i} {tr tr' : List Reply} (a : v'.s.p (.point true) = v.s.p (.point true))
    (b : tr'.headD .nil = tr.headD .nil) (c : tr'.getD 4 .nil = tr.getD 4 .nil) : R.onW v' i tr' = R.onW v i tr := funext fun n => by
  cases e : Packed.Layout.srcWN R.task n with
  | none => rw [onW_none e, onW_none e, c]
  | some m => rw [onW_some e, onW_some e, a, b]

end E2E.PE
