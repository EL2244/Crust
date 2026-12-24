import NistP.Small.Check.Tape
/-! # A dump under another layout of the combs that are kept -/
namespace NistP.Small

def unlessEmpty {α : Type} (a b : List (List α)) : List (List α) := List.zipWith (fun x y => if y.isEmpty then x else y) a b

/-- E has the constants and shapes, and those programs and writers that differ. -/
def Dump.laid (D E : Dump) : Dump :=
  { D with top := E.top, constants := E.constants, choice := E.choice, combs := E.combs, programs := unlessEmpty D.programs E.programs, writers := unlessEmpty D.writers E.writers }

end NistP.Small
