import NistP.Small.Check.Expect
import NistP.Word.Norm
import NistP.Kernel.Written
/-! # Controls: faults in the programs on eight -/
namespace NistP.Small.Extra
def dump (text : String) : Dump := (Dump.parse text).strided 33
/-- The words of instructions on numbers and bytes, and every step-th other, each with one field changed: those that pass and change the function on words -/
def missed (D : Dump) (i j step : Nat) : List (Nat × Nat × String) :=
  let p := D.extras.getD j []
  let t := tapeFn D.form (D.run i)
  ((List.range p.length).filter fun k => (k % step == 0 || [1, 2, 3, 4, 5, 6, 7].contains (p.getD k 0 % 256) && k % 11 == 0) && ![18, 23, 24].contains (p.getD (k - 1) 0 % 256)).flatMap fun k =>
    let w := p.getD k 0
    [("d", w + D.form.unit * 2 ^ 16), ("a", w + D.form.unit * 2 ^ 32), ("b", (w + D.form.unit * 2 ^ 48) % 2 ^ 64)].filterMap fun (name, v) =>
      let E := { D with extras := D.extras.set j (p.set k v) }
      if E.tapeOk i && !(let s := tapeFn E.form (E.run i); s.2 == t.2 && NistP.Word.sameFn .nil 0 s.1 t.1) then some (k, w, name) else none
def without (D : Dump) (j code n : Nat) : Dump :=
  let p := D.extras.getD j []
  { D with extras := D.extras.set j (p.eraseIdx (((List.range p.length).filter fun k => p.getD k 0 % 256 == code && ![18, 23, 24].contains (p.getD (k - 1) 0 % 256)).getD n 0)) }
def a := dump (include_str "../Dump/mulx384.txt")
def b := dump (include_str "../Dump/ifma521.txt")

#control passing : [a, b].all (fun D => [20, 21, 22, 98].all D.tapeOk) = true
/-- a changed place is refused, or has no effect. -/
#control places : (missed a 21 5 997 ++ missed a 22 6 997).isEmpty = true
/-- a CHECK left out is refused. -/
#control checks : ([0, 7, 8].all (fun n => !(without a 5 1 n).tapeOk 21) && [3, 8, 9, 10, 11, 30, 31, 32].all fun n => !(without a 6 1 n).tapeOk 22) = true

end NistP.Small.Extra
