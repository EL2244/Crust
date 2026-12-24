import NistP.Small.Check.ReturnA64
/-! # The frame after a run that clears, on AArch64 (checks; proved in Sound.lean) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64
set_option maxRecDepth 100000

/-- The whole call leaves zeros in all of its stack but the 160 bytes with the caller's registers. -/
def frameOk (p : Program) (d : Done) (ks : List Nat) (g : Call) (dit : W) : Bool :=
  let nD := p.data.length
  let j := lean g (aapcs dit) nD ks true 0 d.uses.reverse
  foundOk (fun _ => (stepsUntil p j (.inp g.nArg)).getD 0) fun n => (check p { j with steps := n }).any fun r =>
    d.calls r.2 && r.1.exit == .inp g.nArg && g.stack == 8 * ((g.stack - 160) / 8) + 160 && g.wipes (aapcs dit) nD (g.stack - 160) r.1

def framePasses (p pq : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (k : Kind) (run : Dump → Run) : Bool :=
  let d := k.units d
  foundOk (fun _ => (findBody p U d k.over (run (forMode D (ms.headD default).1)) (ms.headD default).2).toOption.getD default) fun x =>
    (check pq { x.job with uses := d.uses.reverse }).any fun r => d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      ms.all fun m => frameOk p (extend d r) x.words (call p U.F (run (forMode D m.1))) m.2

end NistP.Small.A64
