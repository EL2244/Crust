import Lang.LinkDef
/-! The linked program over an oracle. -/
namespace MlDsa.Lang

/-- The question to the oracle d on the arrays 0 to k - 1, with the answer in array k. -/
def question (d : Dom) (k : Nat) : Stmt := .xof d (whole k) ((List.range k).map whole)
/-- As link, with one statement more at the end of each hash function: its output is overwritten by the answer of the oracle. -/
def Stmt.over : Stmt → Stmt
  | .seq a b => .seq a.over b.over
  | .ite c a b => .ite c a.over b.over
  | .for i lo hi b => .for i lo hi b.over
  | .call h b res x args arrs => .call h b.over res x args arrs
  | .xof d dst parts =>
    let p := hasher d parts.length
    .call p.head (.seq p.body (question d parts.length)) p.res none [] (parts ++ [dst])
  | c => c
def Proc.over (p : Proc) : Proc := { p with body := p.body.over }

end MlDsa.Lang
