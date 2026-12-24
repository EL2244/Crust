import NistP.Small.Check.Expect
import NistP.Kernel.Written
/-! # Controls: the programs on combs of several points and the lifts on the machine of tapeFn, and faults in them -/
namespace NistP.Small.Extra.Halves
set_option maxRecDepth 100000
def a := Dump.parse (include_str "../Dump/mulx384.txt")
def b := Dump.parse (include_str "../Dump/ifma521.txt")
/-- With the place d, a or b of word k of stored program j moved by one element -/
def moved (D : Dump) (j k shift : Nat) : Dump := { D with extras := D.extras.modify j (·.modify k (· + D.form.unit * 2 ^ shift)) }

#control passing : [a, b].all (fun D => ([23, 24, 25, 26, 46, 97, 38, 39, 44, 45] ++ List.range' 27 11).all D.tapeOk) = true
/-- a changed place in BASES, HALVES_SUM, EQUAL, a piece or a lift is refused. -/
#control places : [(23, 1, 1, 32), (23, 1, 9, 16), (23, 1, 40, 32), (25, 3, 4, 32), (25, 3, 30, 16), (26, 4, 2, 32), (26, 4, 4, 48), (27, 23, 0, 32), (28, 24, 1, 16), (33, 29, 2, 32), (38, 19, 12, 32)].all
  (fun (i, j, k, s) => !(moved a j k s).tapeOk i) = true
/-- the piece for another count or point is refused. -/
#control pieces : [(27, 25), (28, 26), (30, 27), (33, 30)].all (fun (i, j) => !{ a with extras := a.extras.set (i - 4) (a.extras.getD j []) }.tapeOk i) = true

end NistP.Small.Extra.Halves
