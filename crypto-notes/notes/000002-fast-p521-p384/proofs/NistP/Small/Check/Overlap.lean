import Isa.Sym.Exec
/-! # Runs whose output may overlap their inputs (check; proved in Small/Overlap.lean) -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

def apartFrom (l : List Nat) (rs : List Region) : List Region := rs.filter (!l.contains ·.base)
def inBase (l : List Nat) : Place × Val → Bool
  | (.cell b _, _) => l.contains b
  | _ => false

def declare (n : Nat) : List (Place × Val) → SMem → Option SMem
  | [], m => some m
  | (.cell b k, v) :: r, m => (preVal n v).bind fun w => declare n r (m.setCell b k w)
  | _, _ => none

/-- n steps without the base out, then m steps without the bases ins. -/
def check2 (p : Program) (j : Job) (out : Nat) (ins : List Nat) (n m : Nat) : Option (Contract × Fn) := do
  let a := { j with regions := apartFrom [out] j.regions, pre := j.pre.filter (!inBase [out] ·) }
  let b := { j with regions := apartFrom ins j.regions }
  let S ← a.init p
  let x ← runG (a.cfg p) n S (.init a S)
  let mem ← declare j.nArg (j.pre.filter (inBase [out])) x.1.mem
  let y ← runG (b.cfg p) m { x.1 with mem } x.2
  let r ← j.finish y.1 (y.2.hide y.1)
  if j.regions.all (fun r => Nat.ble p.data.length r.base && (!r.w || !ins.contains r.base)) && !ins.contains out && (x.1.mem.cells.get out).isNone &&
    small p r.1 && r.1.post.all (!inBase ins ·) then some r else none

end NistP.Small
