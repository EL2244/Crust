import Faest.Spec.IdealCipher
/-! # Key search against A0 and A1 in the ideal-cipher model. The proofs are in `Faest/Proof/IdealSearch.lean`. -/
namespace Faest
open Prog hiding pure bind

/-- For a program that makes the calls `cs` and returns the keys `o`, the budgets of `IdealOW` and `IdealPRG` count the
calls under one key, and the keys that occur. -/
def BudgetsCount : Prop := ∀ κ n (cs : List (CipherQ κ n)) (o : List (BitVec κ)) k p,
  let B := (mapList (fun c => ask (S := Sig.empty.cipher κ n) (.inr c)) cs).bind fun _ => .pure o
  (B.CallsAt k p ↔ cs.countP (·.key == k) ≤ p) ∧
  (B.Keys id p ↔ ∃ l : List (BitVec κ), l.length ≤ p ∧ ∀ k ∈ o ++ cs.map (·.key), k ∈ l)

/-- Trying `p` of the allowed keys inverts the public key with probability `p / |K|`, and tells it from a random one up to
`p / |Y|`. -/
def KeySearch : Prop := ForSets fun s C => ∀ p : Nat, 0 < p → 4 * p ≤ 3 * 2 ^ C.P.lam →
  let Within {α : Type} (A : C.PkAdv α) (out : α → List C.Key) :=
    ∀ pk, if C.P.em then (A pk).CallsAt (pk.x.setWidth _) p else (A pk).Keys out p
  let K : Rat := 3 / 4 * 2 ^ C.P.lam
  let Y : Rat := if C.P.em ∨ C.P.lam = 128 then 2 ^ C.P.lam else 2 ^ 128 * (2 ^ 128 - 1)
  (∃ I, Within I ([·]) ∧ p / K ≤ C.owCipher s.owf.beta I) ∧
  (∃ B, Within B (fun _ => []) ∧ p / K - p / Y ≤ C.prgGap s.owf.beta B)

end Faest
