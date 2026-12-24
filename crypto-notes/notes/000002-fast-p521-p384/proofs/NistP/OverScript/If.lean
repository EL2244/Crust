import NistP.OverScript.Text
/-! # Scripts with premises about the results -/
namespace NistP.OverScript
open FPoly Sched

/-- As `check`; the facts `hyps` about the results of the program follow those that are given. -/
def checkIf (m n : Nat) (a b : Int) (s : Slp) (ghost : List Expr) (more : List Nat) (given hyps claims : List Fact)
    (script : List Cmd) : Bool :=
  let ds : List (FPoly m) := (s.lines ++ ghost).map poly
  Nat.blt 0 m && triangular s.nIn ds && s.outs.all (fun i => Nat.blt i (s.nIn + s.lines.length)) &&
  match run ⟨n, a, b, vars m 0 s.nIn ++ ds⟩ script
      (hyps.reverse.map (·.rename fun i => match s.outs[i]? with | some v => .var v | none => .const 0) ++
        given.reverse.map (·.rename fun i => bif Nat.blt i s.nIn then .var i else .const 0)) (given.length + hyps.length) with
  | some fs => claims.all fun c =>
      fs.any (Fact.follows n (c.rename fun i => match (s.outs ++ more)[i]? with | some v => .var v | none => .const 0))
  | none => false

def Script.provesIf (s : Script) (m n : Nat) (a b : Int) (t : Chain) (given hyps claims : List Fact) : Bool :=
  match flat t with
  | some f => checkIf m n a b f s.ghost s.more given hyps claims s.cmds
  | none => false

end NistP.OverScript
