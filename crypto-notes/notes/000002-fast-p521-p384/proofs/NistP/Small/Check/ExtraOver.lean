import NistP.Small.Check.ExtraUnits
/-! # Runs on public data whose output may lie on their inputs (not trusted: Small/Extra/Over.lean) -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

/-- As `leaves`, cut after n steps. -/
def Done.leavesOver (d : Done) (p : Program) (A : Abi) (g : Call) (l : List Nat) (n steps : Nat) (f : Fn) : Bool :=
  let nD := p.data.length
  (check2 p { g.job A nD 0 d.uses.reverse with outs := g.outs A nD ++ l.map (.cell (nD + 2)) } (nD + 6) [nD + 4, nD + 5] n (steps - n)).any fun r =>
    r.2 = f && d.calls r.2 && g.opens A nD r.1 && g.returns A nD r.1 && r.2.nIn == g.nArg && g.settles nD r.1

namespace X86
def outputOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  foundOk (fun _ => leftOf p d (call p F ((D.paced (x.1.headD 0)).run x.2))) fun f =>
    D.judged x.2 le d.means f.2 (F.lanes == 0) && (F.tried x.1).all fun v => let g := call p F ((D.paced v).run x.2)
      foundOk (fun _ => (d.reach p sysV g ((p.labels.lookup "Lu_store").getD 0), stepsIn p d g)) fun n => d.leavesOver p sysV g f.1 n.1 n.2 f.2
end X86
end NistP.Small
