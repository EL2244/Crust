import NistP.GoSmall.Asm.EvalAvx2
import NistP.GoSmall.Check.FindStrips
/-! # The units of pairs on runs, as they are found -/
namespace NistP.GoSmall.Asm.Runs.Pairs
open Isa

/-- A product by a single element keeps what it has written to the scratch before the place to which later blocks jump. -/
def find (name : String) (planes kind flag : Nat) (single guard : Bool) (lane : Fn) : Strip :=
  let given (kept : List Nat) := Strip.find avx2 name planes 4 kind flag single guard guard (if kind = 2 then 6 else 2) (10 * 1032, if guard then 272 else 0) lane kept
  if single && guard then
    let V := given [0]
    given ((ran avx2 (fun k => { V.body avx2.data.length false false false k with outs := [] }) (.code V.again)).1.post.filterMap fun
      | (Place.cell b k, _) => if b == avx2.data.length + 4 then some k else none
      | _ => none)
  else given []

end NistP.GoSmall.Asm.Runs.Pairs
