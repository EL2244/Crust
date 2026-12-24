import Refine.StatelessKeygen.Proof.Base
/-! # Vectors of four parties -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)

abbrev RustVectors := Std.Array (Option (alloc.vec.Vec U32)) 4#usize
/-- The vector of each party that gave one. -/
def toVectors (a : RustVectors) : ℕ → Option (List Fq) := fun i => a.val[i]?.join.map (vals ·.val)
def LowVectors (a : RustVectors) : Prop := ∀ v, some v ∈ a.val → Low v.val
/-- The ends at place k of the line through x and y meet at the point of h. -/
def EndsMeet (a : ℕ) (x : List Fq) (b : ℕ) (y : List Fq) (h k : ℕ) : Prop :=
  let e := element ((line a x b y (point h))[·]!)
  e (3 * k) * e (3 * k + 1) = e (3 * k + 2)
/-- The provers whose ends do not meet on the fitted line, if a line fits and has the length of the ends. -/
def failedOf (hs : List ℕ) (v : ℕ → Option (List Fq)) : Option (List ℕ) :=
  (fitted v).bind fun p => (v p.1).bind fun x => (v p.2).bind fun y =>
    if hs.length ≤ 4 ∧ x.length = 48 * hs.length ∧ y.length = x.length then
      some ((hs.zipIdx.filter fun h => ¬ EndsMeet p.1 x p.2 y h.1 h.2).map (·.1)) else none

end Refine.StatelessKeygen
