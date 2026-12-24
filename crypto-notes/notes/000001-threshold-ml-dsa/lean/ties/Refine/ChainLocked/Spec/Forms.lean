import Refine.Freshet.Statement.Gather
import Refine.Chain.Statement
import Refine.Maps.Map
/-! # Freshet on a chain of terms: votes, certificates and their short forms

Section 7 of specs/freshet-bytes.md, as functions on byte strings. A map with numbers as keys is a list of entries with
rising keys, or a function where no rule reads its order. -/
noncomputable section
namespace Refine.ChainLocked.Spec
open Common Rust Classical
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys.Spec (cut zeros)

instance : Refine.Maps.Keyed ℕ ℕ := ⟨id, fun _ _ h => h⟩

/-- The number of zeros at the end. -/
def lastZeros (x : Bytes) : ℕ := (x.reverse.takeWhile (· = 0)).length
/-- A vote is kept without its last zeros. -/
def trim (x : Bytes) : Bytes := x.take (x.length - lastZeros x)
def vote (form : ℕ) (content : Bytes) : Bytes := trim (le 1 form ++ content)
def form (v : Bytes) : ℕ := (v.headD 0).val
/-- The n bytes behind the form, if only zeros follow them. -/
def content (v : Bytes) (n : ℕ) : Option Bytes :=
  if v.tail.length ≤ n then some (v.tail ++ zeros (n - v.tail.length)) else none

/-- A list, a list with the opened polynomial, or a finalization. -/
inductive Cert | list (l : Bytes) | salted (l poly : Bytes) | signed (fin : Bytes)
def Cert.bytes : Cert → Bytes
  | list l => 0 :: l
  | salted l p => 1 :: (l ++ p ++ zeros (3309 - p.length))
  | signed x => 2 :: x
def openedSize (n : ℕ) : ℕ := 26 * (Consensus.faults n + 1)
/-- The size of the polynomial in a part of 3,309 bytes, if all that follows it is zero. -/
def unpadded (n : ℕ) (x : Bytes) : Option ℕ :=
  if openedSize n ≤ 3309 ∧ ∀ b ∈ x.drop (openedSize n), b = 0 then some (openedSize n) else none

/-- On the wire, up to 5,756 last zeros travel as their number in two bytes. -/
def shorten (m : Bytes) : Bytes := m.take (m.length - min 5756 (lastZeros m)) ++ be 2 (min 5756 (lastZeros m))
def restore (x : Bytes) : Option Bytes :=
  let count := numberAt x (x.length - 2) 2
  if 2 ≤ x.length ∧ count ≤ 5756 then some (x.take (x.length - 2) ++ zeros count) else none

/-- How the relay rebuilds a certificate: the signer of each part, the bytes of a part, and those before and behind the parts. -/
structure Shape where (signers : List ℕ) (part head tail : ℕ)
/-- The relay's own cut of a list behind one byte. -/
structure Relay where (frame : ℕ → Bytes → Option Bytes) (shape : ℕ → Bytes → Option Shape)
/-- The signer of a part that no vote holds. -/
def nobody : ℕ := 2 ^ 32 - 1
/-- Form 2 is one part, form 1 a list with one more part, and all else is cut as a list. -/
def Relay.frameOf (R : Relay) (n : ℕ) (body : Bytes) : Option Bytes :=
  if body = [] then none else if form body = 2 then some [2]
  else if form body = 1 then if body.length < 3309 then none else R.frame n (body.take (body.length - 3309))
  else R.frame n body
def Relay.shapeOf (R : Relay) (n : ℕ) (frame : Bytes) : Option Shape :=
  if frame = [] then none else if form frame = 0 then R.shape n frame
  else if form frame = 1 then (R.shape n frame).map fun x => { x with signers := x.signers ++ [nobody] }
  else if frame = [2] then some ⟨[nobody], 3357, 1, 0⟩ else none
/-- The signature in a vote of form 0 or 1, or of no known form. -/
def part (v : Bytes) : Option Bytes :=
  if 3309 < v.length ∧ v.length ≤ 5758 ∧ form v ≠ 2 then some (cut v 1 3309) else none

end Refine.ChainLocked.Spec
