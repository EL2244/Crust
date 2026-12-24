import NistP.Small.Check.ExtraA64
import NistP.Small.Check.ReturnA64
/-! # The end of the further runs on AArch64 (checks; proved in Small/Extra/ArmEnds.lean) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64

/-- As `stacked`, but for the cells that the run names as results too (part of the statements). -/
def stackedBut (g : Call) (nD : Nat) (c : Contract) : Bool := c.post.all fun
  | (.cell b k, v) => if b = nD then tame g v else b == nD + 2 && (slot 19 ≤ k && k < slot 19 + 9 || g.memOut.contains k)
  | (.reg l, v) => tame g v || l == xLoc 0 || (scratch (aapcs 0) false).contains l

def stacksBut (p : Program) (d : Done) (x : Body) (g : Call) (dit : W) : Bool :=
  let nD := p.data.length
  let j := lean g (aapcs dit) nD x.words true 0 d.uses.reverse
  foundOk (fun _ => (stepsUntil p j (.inp g.nArg)).getD 0) fun n => (check p { j with steps := n }).any fun r =>
    d.calls r.2 && g.returns (aapcs dit) nD r.1 && stackedBut g nD r.1

/-- As `arrivePasses`, for the run that reads eight digests of l bytes -/
def eightEnds (p pq pc : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (l : Nat) : Bool :=
  let (d, E) := (d.plain, D.strided l)
  foundOk (fun _ => (findBody p U d false ((forMode E (ms.headD default).1).run 98) (ms.headD default).2).toOption.getD default) fun x =>
    (check pq { x.job with uses := d.uses.reverse }).any fun r => d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      ms.all fun m => let g := call p U.F ((forMode E m.1).run 98); arrives pc p (extend d r) false x g m.2 && stacksBut p (extend d r) x g m.2

def furtherKind (D : Dump) (i : Nat) : Kind := if lifts.contains i then handing else kind D i

end NistP.Small.A64
