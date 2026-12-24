import Gyre.Async.Statement.Model.Outputs
import Gyre.Async.Statement.Model.Values
/-! # The shared arithmetic: the values of steps, boxes K and M and resharing as functions

This module defines, as functions, the values that the protocol computes on shared data. These are the values that a
step opens, the checks of box K, the columns, masks and proof values of box M, and the share and openings that
resharing sends.

Each function reads a source `pt` of points, as in `Gyre.Async.Statement.Model.Values`. A member's own points give its
point of each result. The values at 0 of the dealt polynomials give the result itself. -/

namespace Gyre.Async

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Ctx

variable (c : Ctx K A P)

/-- The shape of DEAL 1 among the DEALs that `pub` names. This shape fixes the circuit (rule X3). -/
def shapeOn (F : Faults) (s : Sid P A) (pub : Pub P A) : Shape := .first (c.shapes F s pub.deals)

/-- The wires under the public values that a step reads, computed from the points `pt`. -/
def wires (F : Faults) (s : Sid P A) (pub : Pub P A) (pt : ℕ → Header P A → Val → A) : Wire → A :=
  c.wire F s (c.shapes F s pub.deals) (countedAll F s pub.deals) pt

/-- The values that the step `st` opens, on the points `pt`. Step `.pre k` takes its values from `preVals`. Step `.give`
opens no values. Steps `.coms`, `.rho` and `.pub` take their values from `reshareVals`. Every other step evaluates its
forms on the wires. -/
def stepVals (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (pt : ℕ → Header P A → Val → A) : List A :=
  let x := c.wires F s pub pt
  match st with
  | .pre k => c.preVals s (c.shapeOn F s pub) pub.vals k x
  | .give => []
  | .coms | .rho | .pub => c.reshareVals F s (c.shapeOn F s pub) pub st x
  | st => (c.circ.forms s (c.shapeOn F s pub) pub.msg pub.vals st).map fun φ => φ.ev x

/-- The way in which the step `st` opens its values under the DEAL 1 that `pub` names. -/
def modeOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) : Mode := c.mode s (c.shapeOn F s pub) st

/-- Rule K5: the point U_j of member `j` under the digest `dg`, computed from its points `pt`. -/
def chkOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ) (dg : Digest P A)
    (pt : ℕ → Header P A → Val → A) : A :=
  c.chkPoint s (c.shapeOn F s pub) st j dg (c.stepVals F s pub st pt) (c.wires F s pub pt)

/-- Rules K5 and K6: the check of member `j` under the digest `dg`, computed from its points `pt`. -/
def checkOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ) (dg : Digest P A)
    (pt : ℕ → Header P A → Val → A) : Proof P A :=
  c.mkCheck s (c.shapeOn F s pub) pub st j dg (c.chkOn F s pub st j dg pt) (c.wires F s pub pt)

/-- Rule M1: the columns of prover `j`, with their zeros, computed from its points `pt`. -/
def colsOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ) (pt : ℕ → Header P A → Val → A) :
    List (List A) :=
  c.mulCols s (c.shapes F s pub.deals) st j (c.stepVals F s pub st pt) (c.wires F s pub pt)

/-- Rule M1: the masks μ_g of prover `j`, computed from its points `pt`. -/
def masksOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ) (pt : ℕ → Header P A → Val → A) : List A :=
  c.mulMasks s (c.shapes F s pub.deals) st j (c.wires F s pub pt)

/-- Rule M1: the vector that prover `j` sends to king `k`. The function computes it from the columns and masks that the
points `pt` give at step `st`. -/
def mulVals (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j k : ℕ) (pt : ℕ → Header P A → Val → A) :
    List A :=
  vecFor (c.colsOn F s pub st j pt) (c.masksOn F s pub st j pt) k

/-- Rule M2: the proof of prover `j` at step `st`. The function builds it from the points `pt` and from the fresh bytes
`salts` of the prover. -/
def proofOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ) (pt : ℕ → Header P A → Val → A)
    (salts : List ℕ) : Proof P A :=
  c.mkProof s (c.shapes F s pub.deals) pub st j (c.colsOn F s pub st j pt) (c.masksOn F s pub st j pt)
    (c.wires F s pub pt) salts

/-- Rule P3: the values F′, G′ and S′ of the proof `pf` of prover `j`, on the points `pt`. Run 1 gives them for the proof
of rule K6. Any other run gives them for the proof of rule M2. -/
def endsOn (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (run j : ℕ) (pf : Proof P A)
    (pt : ℕ → Header P A → Val → A) : List A :=
  if run = 1 then c.chkEnds s (c.shapeOn F s pub) pub st j pf (c.wires F s pub pt)
  else c.endVals s (c.shapes F s pub.deals) pub st j pf (c.wires F s pub pt)

/-- Rule M3: the weighted sum of `xs` without its last value, plus that last value, equals the sum of k^g U_g, that is,
the proof's `ts` evaluated at `k`. Call 0 on the DEALs `D` and the proof's hashes give the weights. -/
def sumMeets (s : Sid P A) (D : List (Stmts P A)) (st : Step) (j k : ℕ) (pf : Proof P A) (xs : List A) : Prop :=
  weighted (c.weight s D st j pf.hashes) xs.dropLast + xs.getLastD 0 = evalCol pf.ts k

/-- The share and openings that go toward position `j` of the target committee, on the points `pt`. This is step 2 of
resharing in the specification. -/
def giveVals (F : Faults) (s : Sid P A) (pub : Pub P A) (j : ℕ) (pt : ℕ → Header P A → Val → A) : Share A :=
  c.newShare s (c.shapeOn F s pub) pub.vals (c.shareWires F s (c.shapeOn F s pub) (c.wires F s pub pt)) j

/-- Rule R9: checks that the vector of each sender in `js` has `m` entries. It also checks that, in every coordinate,
these entries lie on a polynomial of degree at most `f`. The polynomial is the one that interpolates the first `f + 1`
senders in `js`. -/
def onDeg (f m : ℕ) (js : List ℕ) (vec : ℕ → List A) : Bool :=
  js.all fun j => decide ((vec j).length = m) && (List.range m).all fun k =>
    decide ((vec j).getD k 0 = c.I.interp (js.take (f + 1)) (fun h => (vec h).getD k 0) j)

/-- The values at 0 of these polynomials, one for each of the `m` coordinates. Each polynomial interpolates the first `f +
1` senders in `js`. -/
def atZero (f m : ℕ) (js : List ℕ) (vec : ℕ → List A) : List A :=
  (List.range m).map fun k => c.I.interp (js.take (f + 1)) (fun h => (vec h).getD k 0) 0

/-- The values at position `j` of these polynomials, one for each of the `m` coordinates. Each polynomial interpolates the
first `f + 1` senders in `js`. -/
def atPosition (f m : ℕ) (js : List ℕ) (vec : ℕ → List A) (j : ℕ) : List A :=
  (List.range m).map fun k => c.I.interp (js.take (f + 1)) (fun h => (vec h).getD k 0) j

end Ctx

end Gyre.Async
