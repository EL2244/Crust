import SelfTarget.OneOracle
import Quantum.Count.Base
/-! A stream of SampleInBall for a given challenge. -/
namespace Threshold.Target
open Skel Quant
open Cnt (Key Str)
open E2E (bytesOf)
def first : Ball := ⟨fun j => if j.val < 60 then 1 else 0, by decide +kernel⟩
/-- The places of the coefficients that are not 0. -/
def places (c : Nat → Int) : List Nat := (List.range 256).filter (c · ≠ 0)
/-- The loop of SampleInBall on the bytes l, from place i and state c, and beside it, backwards, a loop that ends in d: its bytes,
its signs and its state at place i. An accepted byte keeps its rank among the places of the state after its step. -/
def rerun (sign : Nat → Bool) (d : Nat → Int) : List Nat → Nat → (Nat → Int) → List Nat × (Nat → Bool) × (Nat → Int)
  | [], _, _ => ([], sign, d)
  | j :: l, i, c =>
    if 256 ≤ i then (j :: l, sign, d)
    else if i < j then let r := rerun sign d l i c; (j :: r.1, r.2)
    else
      let c' := Sig.sibStep c i j (sign (i + 60 - 256))
      let r := rerun sign d l (i + 1) c'
      let k := (places r.2.2).getD ((places c').idxOf j) 0
      (k :: r.1, setAt r.2.1 (i + 60 - 256) (r.2.2 k = -1), fun n => if n = i then 0 else if n = k then r.2.2 i else r.2.2 n)
def byte (bit : Nat → Bool) : Nat := ((List.range 8).map fun t => if bit t then 2 ^ t else 0).sum
/-- The stream s with its accepted bytes and signs changed so that SampleInBall gives c. A stream that runs out stays. -/
def replant (s : Str) (c : Ball) : Str :=
  let sign := fun t => ((bytesOf s).getD (t / 8) 0).testBit (t % 8)
  if (Sig.sibLoop sign ((bytesOf s).drop 8) 196 fun _ => 0).2 < 256 then s else
  let r := rerun sign (fun n => if h : n < 256 then c.coef ⟨n, h⟩ else 0) ((bytesOf s).drop 8) 196 fun _ => 0
  fun i => .ofNat 256 (if i.val < 8 then byte fun t => r.2.1 (8 * i + t) else r.1.getD (i - 8) 0)
end Threshold.Target
