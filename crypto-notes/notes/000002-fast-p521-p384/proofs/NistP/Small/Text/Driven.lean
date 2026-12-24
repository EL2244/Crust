import NistP.Small.Text.Whole
import NistP.Small.Check.Over
/-! # The stored programs on the portable machine (statement) -/
namespace NistP.Small.Text
variable [rt : Routines]
open NistP.Edge NistP.SmallBase.Words

/-- The function that the driver has for run i ends, keeps to its two arrays, and keeps the promise of program i, for the 15 programs that need no routine. -/
def Driven (C : Curve) (D : Dump) (X : Format C.p) (P : Program) : Prop := ∀ i ∈ List.range 15, Acts P (whole (D.run i) i 0) (Promise C D X i)

/-- The runs on secrets, and behind all programs the run that reads a digest -/
def hidden (D : Dump) : List Sym.Sum := (secrets D).map (fun i => whole (D.run i) i 0) ++ [whole (digestRun D D.form.size) D.programs.length 0]

end NistP.Small.Text
