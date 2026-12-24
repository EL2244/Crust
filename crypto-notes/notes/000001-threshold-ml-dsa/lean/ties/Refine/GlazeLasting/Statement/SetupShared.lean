import Refine.GlazeLasting.Statement.SetupSteps
import Mathlib.Algebra.Polynomial.Eval.Degree
/-! # The sums of steps 1 to 3 of a set-up, in the text

π holds the keys of all N parties, equal at both ends of each pair. The claims speak of runs in which each draw ends. -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Finset
open Common (Bytes)
open Glaze (F)
open MoulinUnaided.Wire (readMod)
variable (a : Ask)

/-- The part of the bytes y of party i in step 1 that is summed for h. The parts stand by rising receiver. -/
def Ask.piece (i h : ℕ) (y : Bytes) : Bytes := (y.drop (((List.range h).erase i).map (a.summed 10)).sum).take (a.summed 10 h)
/-- The value K of the grower j whose products with the holder h fill place t of the vector for h, and 0 at other places. -/
def Ask.given (key : ℕ → Bytes) (h t : ℕ) : F := ∑ j ∈ range a.N with j ≠ h ∧ ¬ Grows h j ∧ offset h j + 216 ≤ t ∧ t < offset h j + 1296,
  ((keyFor (key j) h).getD [])[t - (offset h j + 216)]!
/-- The sum of the masks w that the dealers of value x hold for it. -/
def Ask.masks (w : ℕ → List ℤ) (x : ℕ) : ℤ := ∑ d ∈ range a.N with a.Near x d, (w d)[(a.dealtBy d).idxOf x]!
/-- The part of the bytes y of dealer d that goes to h. The parts stand by rising receiver and have one length. -/
def Ask.part (d h : ℕ) (y : Bytes) : Bytes := let n := (132 * (a.dealtBy d).length + 7) / 8
  (y.drop (n * ((List.range h).filter (¬ a.Near d ·)).length)).take n
/-- The coordinator's sums for h in step 3. -/
def Ask.summedFor (out : ℕ → Bytes) (h : ℕ) : List ZQ := ((List.range a.N).filter (¬ a.Near · h)).foldl
  (fun v d => addAt v (a.dealtBy d) ((unpackZ (a.dealtBy d).length (a.part d h (out d))).getD [])) (.replicate a.sums 0)

/-- **Hand over.** The parts for h and what h keeps add up to the sum of all shares for h and the growers' K: covers and pads cancel. -/
def Handed : Prop := ∀ (a : Ask) π (key : ℕ → Bytes) dg (x : ℕ → List (List F)) (out : ℕ → Bytes) (rest : ℕ → List F), Pairs.Joined π (List.range a.N) →
  (∀ i < a.N, (x i).map List.length = (List.range a.N).map a.handed ∧ handOver a (π i) (key i) dg (x i) = some (out i, rest i)) →
  ∀ h < a.N, ∀ t < a.handed h, ∑ i ∈ (range a.N).erase h, (readMod Moulin.P (a.piece i h (out i)))[t]! + (rest h)[t]! =
    ∑ i ∈ range a.N, ((x i)[h]!)[t]! + a.given key h t
/-- **Lift.** The opened sum of value x is the sum of the shares of v and the masks of its dealers, modulo P. -/
def Lifted : Prop := ∀ [moulin_core.Ext] (a : Ask) π (key : ℕ → Bytes) dg (v : ℕ → List F) (y : ℕ → Bytes) (w : ℕ → List ℤ), Pairs.Joined π (List.range a.N) →
  (∀ i < a.N, (v i).length = 143360 ∧ lift a (π i) (key i) dg (v i) = some (y i, w i)) →
  (∀ i < a.N, (w i).length = (a.dealtBy i).length) ∧
    ∀ x < 143360, ∑ i ∈ range a.N, (readMod Moulin.P (y i))[x]! = ∑ i ∈ range a.N, (v i)[x]! + (a.masks w x : F)
/-- **Deal.** Each party takes the coordinator's sums, and the shares of value x lie on one polynomial of degree below T, party h at the point h + 1. Its value
at 0 is the centred opened value less the masks of the dealers. -/
def Dealt : Prop := ∀ (a : Ask) π dg (o : List F) (w : ℕ → List ℤ) (out : ℕ → Bytes) (share : ℕ → List ZQ), a.Fits → Pairs.Joined π (List.range a.N) →
  o.length = 143360 → (∀ i < a.N, (w i).length = (a.dealtBy i).length ∧ deal a (π i) dg o (w i) = some (out i, share i)) →
  ∃ final : ℕ → List ZQ, (∀ h < a.N, dealt a (share h) (packZ (a.summedFor out h)) = .ok (final h)) ∧
    ∀ x < 143360, ∃ p : Polynomial ZQ, p.degree < a.T ∧ p.eval 0 = (o[x]!.valMinAbs - a.masks w x : ℤ) ∧ ∀ h < a.N, (final h)[x]! = p.eval ((h + 1 : ℕ) : ZQ)
def Shared.Claim : Prop := Handed ∧ Lifted ∧ Dealt
end Refine.GlazeLasting.Setup
