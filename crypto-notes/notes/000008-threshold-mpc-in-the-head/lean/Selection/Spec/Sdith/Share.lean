import Selection.Spec.Search
import Selection.Spec.Sdith.Statements
/-! # The share of admissible index vectors, and the work and failure of `sel` for random indices -/
namespace Selection.Sdith
open Faest
open Faest.Prog hiding pure bind

def ShareBound : Prop :=
  0.229 ≤ share .fast ∧ 0.229 ≤ share .fastCipher ∧ 0.246 ≤ share .short ∧ 0.246 ≤ share .shortCipher

/-- The hypothesis on `sel` in the bounds for an ideal cipher holds if the indices are random. -/
def SelCallsRandom : Prop := ∀ P (H : Hashes P), (randomIndices H).expect selCalls ≤ 2 ^ 14

/-- The probability that `sel` tries more than `n` counters. For `n = 2³²` it fails. -/
def SelWork : Prop := ∀ P (H : Hashes P) R (n : Nat), n ≤ 2 ^ 32 →
  let more := mean (randomIndices H) fun f => (scheme P).probOthers f do pure ((← (scheme P).sel R).all (n ≤ ·.1.toNat))
  if P.cipher then more ≤ (1 - share P * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) ^ n else more = (1 - share P / 2 ^ P.wPow) ^ n

/-- With random indices and an ideal cipher. -/
def Signs : Prop := ∀ P (H : Hashes P),
  (scheme P).RarelyFails (do pure ((cipherIn (← randomIndices H)).fns (← idealCipher 128 128))) (1 / 2 ^ 1000)

end Selection.Sdith
