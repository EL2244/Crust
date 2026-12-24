import NistP.Arith.Link
import NistP.Word.NormSound
/-! # From a routine as a sequence of parts to the function that was extracted from the code -/
namespace NistP.Cores.A64P384
open Isa Isa.Sym NistP.Word NistP.Arith

/-- Operations and concatenations only. -/
def plain (f : Fn) : Bool := f.body.all fun | .op .. | .cat _ => true | _ => false

theorem pre_of_plain {F : Calls} {f : Fn} (h : plain f = true) (x : List W) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s <;> first | trivial | cases this

theorem refines_of_same {F : Calls} {t : Table} {f g : Fn} {m i o r} (I : Implements F t) (p : plain f = true)
    (s : sameFn (pickTable (· < 64) t 0) 5 f g = true) (h : Refines m i o (g.eval F) (g.Pre F) r) :
    Refines m i o (f.eval F) (f.Pre F) r := fun x hx => by
  rw [sameFn_sound (I.inlines _) s]
  exact ⟨pre_of_plain p x, (h x hx).2⟩

end NistP.Cores.A64P384
