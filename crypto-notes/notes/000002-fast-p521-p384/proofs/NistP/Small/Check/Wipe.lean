import NistP.Small.Check.Over
import Isa.Found
/-! # END 1 alone: what the shims take of it (spares, scratch and zeroed are part of the statements; the check is not trusted: Small/Served/Wiped.lean) -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

/-- Each word of the memory from FIELD_AT on is as it was. -/
def Call.spares (g : Call) (nD : Nat) (c : Contract) : Bool :=
  c.post.all fun | (.cell b k, v) => b != nD + 2 || k < fieldAt || v == .inp (g.atControl + 1 + k) && (g.known.get k).isNone | _ => true

/-- The registers that a call need not keep: with AVX-512, without, and on AArch64. -/
def scratch (A : Abi) (wide : Bool) : List Loc :=
  if A.link.isNone then [1, 2, 6, 7, 8, 9, 10, 11] ++ List.range' (Loc.v 0 0) (8 * 16) ++ (if wide then List.range' 24 8 ++ List.range' (Loc.v 16 0) (8 * 16) else [])
  else (List.range' 1 17).map (Loc.v · 7) ++ ((List.range 32).flatMap fun n => (List.range 4).map (Loc.v n)).filter (!A.saved.contains ·)
def zeroed (l : List Loc) (c : Contract) : Bool := l.all fun r => c.post.lookup (.reg r) == some (.c 0)

/-- With units that give no results. -/
def cleansOk (p : Program) (A : Abi) (g : Call) (wide : Bool) (us : List Use) : Bool :=
  let nD := p.data.length
  foundOk (fun _ => (stepsUntil p (g.job A nD 0 us) (.inp g.nArg)).getD 0) fun n => (check p (g.job A nD n us)).any fun r =>
    r.2.body.all (fun | .assert _ => false | _ => true) && r.2.outs == [.c 0] && g.opens A nD r.1 && g.returns A nD r.1 && g.wipes A nD 16384 r.1 && (g.spares nD r.1 && zeroed (scratch A wide) r.1)

end NistP.Small
