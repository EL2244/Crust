import Refine.GlazeJoined.Statement.Rows
import Refine.Glaze.Statement.Parts.Listed
/-! # The key check with the test on the length of a rest (section 3 of specs/glaze-joined.md) -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Fips204 (R)
open Mldsa (par)
open Glaze (ip setOf)
open Glaze.Listed (verdict)

variable (r : rows.Row)
/-- The variance of a rest in thousandths of the squared widths. -/
def restVariance : ℤ := if 0 < groupSize r then (ints r.groups.val)[1]! else match r.core.t.val, r.core.n.val, r.core.signers.val with
  | 7, 10, 7 => 1856 | 13, 19, 13 => 2246 | 13, 19, 19 => 389 | 17, 25, 17 => 2402 | 17, 25, 25 => 353 | _, _, _ => 1000
/-- A part of the rest x on the scale D is shorter than half of its mean. -/
def Thin (x : List R) (D : ℤ) : Prop := let P := par (setOf r.core.format)
  let under (y : List R) (j : ℕ) (w : ℤ) := Glaze.sq (y.flatMap (·.toList)) < 256 * j * (w * D) ^ 2 * restVariance r / 10 ^ 9 / 2
  under (x.take P.l) P.l (ints r.core.widths.val)[0]! ∨ under (x.drop P.l) P.k (ints r.core.widths.val)[1]!
/-- KeyCheck on the numbers d, and then the test on the length. -/
def passed (d : glaze.params.Derived) (rest : glaze.key.Rest) : Except glaze.key.KeyCheck R := do
  let y ← verdict d rest
  if Thin r (rest.x.val.map ip) rest.scale.val then .error .Length else pure y.1

end Refine.GlazeJoined
