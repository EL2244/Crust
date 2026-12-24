import NistP.Small.Check.Expect
import NistP.Word.Norm
/-! Controls: one field of one instruction is changed, and the check has to refuse. Of the changes that it accepts, those that leave the function on words as it is
(the field is not read, or the value is dead) are counted; the others have to be of a kind that was looked at. -/
open NistP.Small
/-- MULBY of one element is MUL, SQR of one with b = a is MULBY, and to add zero (element 0) is to subtract it. WMUL and INVERT mean the same for all n here
(the machines are checked with each n). SET is lost without harm for zero where only the clearing reads it (which the theorems on calls check). -/
def seen (i : Nat) (x : Ins) (field : String) : Bool :=
  field == "code" && (x.code == 12 && x.n == 1 || x.code == 13 && x.n == 1 && x.a == x.b || [14, 15].contains x.code && x.b == fieldAt ||
    x.code == 9 && x.a == slot 11 && [0, 1, 2, 12].contains i) || field == "n" && (x.code == 6 || x.code == 7)
/-- Every step-th instruction, and all of STEP, DIGITS, WADD and SCAN, which place the start. -/
def faults (D : Dump) (step : Nat) (skip : List Nat := []) : IO Unit := do
  let u := D.form.unit
  for i in (List.range 15).filter (!skip.contains ·) do
    let c := Dump.cNumber i
    let p := D.programs.getD c []
    let t := tapeFn D.form (D.run i)
    let mut (all, same, kept) := (0, 0, ([] : List (Nat × Nat × String)))
    for k in (List.range p.length).filter (fun k => k % step == 0 || [4, 8, 18, 22].contains (p.getD k 0 % 256)) do
      let w := p.getD k 0
      if k > 0 ∧ p.getD (k - 1) 0 % 256 = 18 then continue
      for (name, v) in [("code", if w % 256 = 14 then w + 1 else w - 1), ("n", w - 256), ("d", w + u * 2 ^ 16), ("a", w + u * 2 ^ 32), ("b", (w + u * 2 ^ 48) % 2 ^ 64)] do
        if name = "code" ∧ [0, 18, 19].contains (w % 256) ∨ name = "n" ∧ w / 256 % 256 = 0 then continue
        all := all + 1
        let E := { D with programs := D.programs.set c (p.set k v) }
        if E.tapeOk i then
          let s := tapeFn E.form (E.run i)
          if s.2 == t.2 && NistP.Word.sameFn .nil 0 s.1 t.1 then same := same + 1 else kept := kept ++ [(k, w, name)]
    IO.println s!"program {i}: {all} changes, {same} without effect, {kept.length} seen"
    for (k, w, name) in kept do
      unless seen i (decode w) name do throw (IO.userError s!"accepted: program {i} at {k}: {repr (decode w)} {name}")
-- In the loops of 87 turns a change can make monomials that double with each turn; the same loop is in the other programs.
#eval faults (.parse (include_str "portable521.txt")) 13 [1, 6, 14]
#eval faults (.parse (include_str "ifma384.txt")) 13
#eval faults (.parse (include_str "mulx521.txt")) 29
