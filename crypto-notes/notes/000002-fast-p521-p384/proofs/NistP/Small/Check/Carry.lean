import NistP.Small.Check.Llvm
/-! # Intrinsics with overflow in the statements on time (part of the statements) -/
namespace NistP.Small.Llvm

/-- The parser takes an intrinsic with overflow to be stuck if it overflows.  Here it is written out: the operation at twice the width, and for the flag the carry or a comparison.
Other forms of it are not read.  The text is marked loud (Llvm.Module).
A byte that is an extended bit, or a choice among such, is cut to a bit without the test that nothing is lost. -/
def carried (text : String) : String := Id.run do
  let mut (out, bits) := (#[], [])
  for (l, i) in (text.splitOn "\n").zipIdx do
    let ts := tokens l
    if ts.head? == some "define" then bits := []
    if let [x, "=", "zext", "i1", _, "to", "i8"] := ts then bits := x :: bits
    if let x :: "=" :: "phi" :: "i8" :: r := ts then if (r.zip r.tail).all fun y => y.1 != "[" || (["0", "1"] ++ bits).contains y.2 then bits := x :: bits
    out := out.push <| match ts with
      | [x, "=", "call", "{", t, ",", "i1", "}", f, "(", _, a, ",", _, b, ")"] => match f.splitOn "." with
        | ["@llvm", o, "with", "overflow", _] =>
          let (e, n, v) := (if o.front == 's' then "sext" else "zext", (t.drop 1).toNat!, s!"%.carried{i}")
          let w := s!"i{2 * n}"
          s!"  {v}a = {e} {t} {a} to {w}\n  {v}b = {e} {t} {b} to {w}\n  {v}c = {o.drop 1} {w} {v}a, {v}b\n  {v}d = trunc {w} {v}c to {t}\n" ++
            (if ["uadd", "usub"].contains o then s!"  {v}e = lshr {w} {v}c, {n}\n  {v}f = trunc {w} {v}e to i1\n" else s!"  {v}e = {e} {t} {v}d to {w}\n  {v}f = icmp ne {w} {v}c, {v}e\n") ++
            s!"  {v}g = insertvalue \{ {t}, i1 } undef, {t} {v}d, 0\n  {x} = insertvalue \{ {t}, i1 } {v}g, i1 {v}f, 1"
        | _ => l
      | [x, "=", "trunc", "nuw", "i8", a, "to", "i1"] => if bits.contains a then s!"  {x} = trunc i8 {a} to i1" else l
      | _ => l.replace ".with.overflow." ".unread."
  return "\n".intercalate (out.push "!loud = !{}").toList

end NistP.Small.Llvm
