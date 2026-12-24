import NistP.Edge.Sym.Check
/-! # The part of a program that units need (not trusted: Small/Text/Extends.lean) -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym

/-- The parts of a piece of code, before r. -/
def inside : Code → List Code → List Code
  | .set _ a, r | .cast _ _ a, r | .span a, r | .toInt a, r | .toPtr a, r | .load _ a, r | .probe _ a, r | .alloca a, r | .ret a, r => a :: inside a r
  | .bin _ _ a b, r | .step _ _ a b, r | .narrow a b, r | .store _ a b, r | .seq a b, r | .loop a b, r | .call a b, r | .arg a b, r | .scope _ a _ b, r => a :: b :: inside a (inside b r)
  | .copy _ a b c, r | .fill a b c, r | .ite a b c, r => a :: b :: c :: inside a (inside b (inside c r))
  | .apart a b c d, r => a :: b :: c :: d :: inside a (inside b (inside c (inside d r)))
  | _, r => r
/-- The functions that the jobs name, with those that they name, and the data up to the last that these name (a choice). -/
def core (P : Program) (jobs : List Job) : Program :=
  let more (l : List String) := (l ++ l.flatMap fun f => (((P.funcs.lookup f).map (inside ·.body [])).getD []).filterMap fun | .fn g => some g | _ => none).eraseDups
  let l := P.funcs.foldl (fun l _ => more l) (jobs.map (·.sum.name))
  let fs := P.funcs.filter (l.contains ·.1)
  ⟨fs, P.data.take ((fs.map fun f => ((inside f.2.body []).map fun | .glob g => g + 1 | _ => 0).foldl max 0).foldl max 0)⟩

end NistP.Small.Text
