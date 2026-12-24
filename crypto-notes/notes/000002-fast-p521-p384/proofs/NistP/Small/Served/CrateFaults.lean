import NistP.Small.Aeneas.Join.Fitting
import NistP.Small.Dump.Data
import NistP.Kernel.Written
/-! # Controls: the check on which the join of the crate rests refuses dumps that do not fit -/
namespace NistP.Small.CrateFaults
open Isa Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def shape (D : Dump) (i : ℕ) (f : SmallBase.Shape → SmallBase.Shape) : Dump := { D with combs := D.combs.modify i fun c => { c with shape := f c.shape } }

#control passes : (Aeneas.Join.fit P384 (2 ^ 384) mulx384 false && Aeneas.Join.fit P521 (2 ^ 576) mulx521 true) = true

/-- another curve, another factor, another b, another n, the other width of elements, a comb with a column fewer. -/
#control crate : [Aeneas.Join.fit P521 (2 ^ 384) mulx384 false, Aeneas.Join.fit P384 (2 ^ 383) mulx384 false, Aeneas.Join.fit P384 (2 ^ 384) { mulx384 with b := mulx384.b + 1 } false,
    Aeneas.Join.fit P384 (2 ^ 384) { mulx384 with constants := mulx384.constants.modify 40 (· + 1) } false, Aeneas.Join.fit P384 (2 ^ 384) mulx384 true,
    Aeneas.Join.fit P384 (2 ^ 384) (shape mulx384 1 fun s => { s with columns := s.columns - 1 }) false].any id = false

end NistP.Small.CrateFaults
