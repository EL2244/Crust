import Gyre.Async.Witness.Control.SecondMasked
import Gyre.Async.Witness.Control.SecondProof

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def perWeight (σ : St) (j : ℕ) (v : Proof ℕ Z → Z) : Z :=
  (((proofsFrom σ j).head?.bind fun p => (proofsFrom σ j).getLast?.map fun q =>
    (v p - v q) * (callZero (dealsP σ) j p.hashes - callZero (dealsP σ) j q.hashes) ^ 99).getD 0)

def twicePt (σ : St) (j : ℕ) : Z := perWeight σ j (·.ts.getD 0 0)

def twiceRow (σ : St) (j : ℕ) (pf : Proof ℕ Z) : Z × Z × Z :=
  let x := ptP σ 4 (.a 1 0 0)
  let y := ptP σ 4 (.a 1 0 1)
  let e := (j : Z) - 4
  let ζ := callLast (dealsP σ) j pf
  let g := ((endsSeen σ j j).getD []).getD 1 0
  (e * ((2 - ζ) * y - g), e * (2 - ζ) * x,
    51 * perWeight σ j (·.masked.getD 1 0) * (1 - ζ) - (2 - ζ) * (x * y + e ^ 2 * 51 * top (twicePt σ)) + g * x)

def fromTwice (σ : St) : Option (Z × Z) :=
  (proofsFrom σ 1).head?.bind fun p => (proofsFrom σ 2).head?.map fun q =>
    let u := twiceRow σ 1 p
    let v := twiceRow σ 2 q
    let i := (u.1 * v.2.1 - v.1 * u.2.1) ^ 99
    (ptP σ 4 (.a 1 0 0) - 4 * (u.2.2 * v.2.1 - v.2.2 * u.2.1) * i,
      ptP σ 4 (.a 1 0 1) - 4 * (u.1 * v.2.2 - v.1 * u.2.2) * i)

def sendAgain (k : ℕ) : St → List Ac :=
  fun _ => each fun a => [ar a (.mulSend late (.pre k) [a + 2, a + 6, a + 10, a + 14])]

theorem key_needs_oneProof : ctxP.Fails (Faults.only .proveTwice) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := upToTwo ++ sendAll ++ endsUp [1, 2] ++ [sendAgain 0])
    (t := fun σ => twiceTest 1 σ &&
      ([1, 2, 3].all (fun j => decide (twicePt σ j = prodPt ctxP σ j)) && isKey σ (fromTwice σ)))
    (by decide +kernel) fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

def towardFour (σ : St) (k a : ℕ) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, a', _, _, _, .mulVec st xs _⟩ | .frame ⟨s, a', _, _, _, .toKing st xs⟩ =>
      if y.x.1 = 3 ∧ s = late ∧ a' = a ∧ st = .pre k then xs.head? else none
    | _ => none

def readsSteps (σ : St) : Bool :=
  [1, 2, 3].all (fun a => (towardFour σ 0 a).isSome && (towardFour σ 1 a).isSome) &&
    readsTop ctxP σ fun a => (towardFour σ 0 a).getD 0 - (towardFour σ 1 a).getD 0

theorem key_needs_mulOnly : ctxP.Fails (Faults.only .secondRunAnyStep) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := upToTwo ++ sendAll ++ [sendAgain 1])
    (t := fun σ => offTest ctxP (isFrame 12 1 4) σ && readsSteps σ) (by decide +kernel)
    fun _ h => (off_fails preFreeP (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
