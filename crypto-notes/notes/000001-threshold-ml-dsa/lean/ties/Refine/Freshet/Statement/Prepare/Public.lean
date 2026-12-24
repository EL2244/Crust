import Refine.Freshet.Statement.Prepare.Game
import Rust.FreshetStored.Funs
/-! # The game from Hello on, on the public calls

A party of Prepare.Game loads its holding by the inner load at its vouch. Here it calls seal and then load with its own number, once. The game of the views
has an ideal dealer, which gives no value to seal, and has no such form. -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys (A32 A64)
open freshet.prepare
open Refine.Nilas.Code (value)

/-- The calls of a party, with seal and load in place of the inner load. -/
def runPub [Ext] (grp : shape.Group) (sh : shape.Shape) (me : Usize) (seed : A64) (lasting : A32) : Proc → Ask → Result (Proc × Told)
  | .opened x, .vouch req columns => onward .gone (x.vouch grp req columns seed lasting) fun y =>
      onward .gone (stored.«seal» y >>= fun z => stored.load y.table me z.val.deref) fun h =>
        tellSigned grp me (.voter y.table h) [bytes y.table.bytes.val] y.body
  | p, c => run grp sh me seed lasting p c

variable [Lock] {Y : Setting} (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)
def hostPub : (x : Move Y) → State Y → Play (x.Reply × State Y)
  | .ask κ l c, s => match s.group with
    | some grp => if l ∈ Y.C ∨ ¬ c.Fits then pure ((none, none), s) else do
      let R ← sample (Fresh.law Y)
      let p := s.hall.enter Proc.read .idle .gone κ l c; let g := groupOf Y a grp
      (value (@runPub (Y.X (oraclesFor g T a s κ l R p.read c)) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c)).elim
        (pure ((none, none), { s with broke := True })) fun y => closes g T a k s κ l c R p y.1 y.2
    | none => pure ((none, none), s)
  | x, s => host T a k x s
/-- **The two hosts are one.** From the start they serve each program of moves alike, with the same output and last state. So each claim
on the runs of the game from Hello on holds for parties that seal and load once. -/
def OnPublic : Prop := ∀ (Y : Setting) (T : Y.Table) a k (α : Type) (p : Prog (Move Y) Move.Reply α), Y.Ok →
  p.serve (hostPub T a k) .start = p.serve (host T a k) .start

end Refine.Freshet.Whole
