import NistP.Small.Check.SettleA64
import NistP.Small.Check.Wipe
/-! # The way to the return, and what the run that reads the digest leaves on the stack, on AArch64 (checks; proved in Small/A64/Returned.lean) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64

/-- Constants, addresses, and the return address and registers of the caller (part of the statements). -/
def tame (g : Call) : Val → Bool | .c _ | .ptr .. | .code _ => true | .inp i => g.nArg ≤ i | _ => false
/-- All that is written is tame, but T2, the status and the registers that calls on secrets clear (part of the statements). -/
def stacked (g : Call) (nD : Nat) (c : Contract) : Bool := c.post.all fun
  | (.cell b k, v) => if b = nD then tame g v else b == nD + 2 && slot 19 ≤ k && k < slot 19 + 9
  | (.reg l, v) => tame g v || l == xLoc 0 || (scratch (aapcs 0) false).contains l

/-- On the program pc with the trap, the call reaches it with the return address in x30 and the caller's sp. -/
def arrives (pc p : Program) (d : Done) (over : Bool) (x : Body) (g : Call) (dit : W) : Bool :=
  let nD := pc.data.length
  let j := lean g (aapcs dit) nD x.words true 0 d.uses.reverse
  foundOk (fun _ => ((stepsUntil pc j (.code (store p))).getD 0, (stepsUntil pc j (.code (authAt p))).getD 0)) fun n =>
    (if over then check2 pc j (nD + 6) [nD + 4, nD + 5] n.1 (n.2 - n.1) else check pc { j with steps := n.2 }).any fun r => d.calls r.2 && r.1.exit == .code (authAt p) &&
      r.1.post.lookup (.reg (xLoc 30)) == some (.inp g.nArg) && r.1.post.lookup (.reg spLoc) == some (.ptr nD (.ofNat 64 g.stack))

def stacksOk (p : Program) (d : Done) (x : Body) (g : Call) (dit : W) : Bool :=
  let nD := p.data.length
  let j := lean g (aapcs dit) nD x.words true 0 d.uses.reverse
  foundOk (fun _ => (stepsUntil p j (.inp g.nArg)).getD 0) fun n => (check p { j with steps := n }).any fun r =>
    d.calls r.2 && g.returns (aapcs dit) nD r.1 && keeps dit r.1 && stacked g nD r.1

/-- pq has the quiet instructions only.  What lies between entry and end is checked once, on pq. -/
def arrivePasses (p pq pc : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (k : Kind) (run : Dump → Run) : Bool :=
  let d := k.units d
  foundOk (fun _ => (findBody p U d k.over (run (forMode D (ms.headD default).1)) (ms.headD default).2).toOption.getD default) fun x =>
    (check pq { x.job with uses := d.uses.reverse }).any fun r => d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      ms.all fun m => let g := call p U.F (run (forMode D m.1)); arrives pc p (extend d r) k.over x g m.2 && (!k.unwritten || stacksOk p (extend d r) x g m.2)

/-- Programs 0 to 18, END 1 alone (99), and digests of n bytes (100 + n) -/
def numbered (D : Dump) (i : Nat) : Kind × (Dump → Run) :=
  if i < 19 then (kind D i, (·.run i)) else if i < 100 then (wiping, wipeRun) else (digest, fun E => { digestRun E (i - 100) with keeps := [] })
def numbers' (D : Dump) : List Nat := List.range 19 ++ List.range' 99 (D.form.size + 2)

end NistP.Small.A64
