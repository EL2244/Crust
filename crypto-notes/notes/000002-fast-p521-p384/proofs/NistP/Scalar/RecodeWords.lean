import NistP.Scalar.Recode
import NistP.Scalar.TableScan

/-!
# Recoding on 64-bit words (definitions)

A scalar is a list of 64-bit words, the lowest first.  The theorems are in `RecodeWordsThm`.
-/
namespace NistP

/-- The number that the words stand for. -/
def wordsVal : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * wordsVal xs

/-- The `w ≤ 64` bits from bit `p` on, from two neighbouring words:
`(k[i] >> s | k[i+1] << (64 - s)) & (2^w - 1)` with `i = p / 64`, `s = p % 64`.  (A shift by 64 gives zero here;
code omits the second word where `s + w ≤ 64`, see `wordBitsLow`.) -/
def wordBits (k : List (BitVec 64)) (p w : Nat) : BitVec 64 :=
  ((k.getD (p / 64) 0 >>> (p % 64)) ||| (k.getD (p / 64 + 1) 0 <<< (64 - p % 64))) &&&
    BitVec.ofNat 64 (2 ^ w - 1)

/-- The same from one word. -/
def wordBitsLow (k : List (BitVec 64)) (p w : Nat) : BitVec 64 :=
  (k.getD (p / 64) 0 >>> (p % 64)) &&& BitVec.ofNat 64 (2 ^ w - 1)

/-- A shift to the right by one bit, with `top` as the word above the highest:
`k[i] >> 1 | k[i+1] << 63`. -/
def wordsHalf (top : BitVec 64) : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | x :: xs => ((x >>> 1) ||| (xs.headD top <<< 63)) :: wordsHalf top xs

/-- A shift to the left by `s ≤ 64` bits within the same number of words, with `below` as the word below the
lowest: `k[i] << s | k[i-1] >> (64 - s)`. -/
def wordsShl (s : Nat) : BitVec 64 → List (BitVec 64) → List (BitVec 64)
  | _, [] => []
  | below, x :: xs => ((x <<< s) ||| (below >>> (64 - s))) :: wordsShl s x xs

/-- Index and sign mask of the digit whose `w` signs are the highest bits of the word `top`:
`neg = ~mask(bit 63)` and `((top ^ neg) >> (64 - w)) & (2^(w-1) - 1)`. -/
def topDigit (w : Nat) (top : BitVec 64) : BitVec 64 × BitVec 64 :=
  let neg := ~~~(top.sshiftRight 63)
  (((top ^^^ neg) >>> (64 - w)) &&& ((1#64 <<< (w - 1)) - 1#64), neg)

/-- Subtraction with a chain of borrows: the words of the difference and the last borrow. -/
def wordsSub : List (BitVec 64) → List (BitVec 64) → Bool → List (BitVec 64) × Bool
  | x :: xs, y :: ys, b =>
    let r := wordsSub xs ys (decide (x.toNat < y.toNat + b.toNat))
    ((x - y - BitVec.ofNat 64 b.toNat) :: r.1, r.2)
  | _, _, b => ([], b)

/-- `makeOdd` on words: `n - k` is selected under the mask "`k` is even", which is returned too. -/
def wordsOdd (n k : List (BitVec 64)) : List (BitVec 64) × BitVec 64 :=
  let even := ~~~(maskOf 64 ((k.headD 0).getLsbD 0))
  (List.zipWith (fun a d => selectOr a d even) k (wordsSub n k false).1, even)

/-- The OR of the exclusive ors of the words: zero exactly if the numbers are equal. -/
def wordsDiff : List (BitVec 64) → List (BitVec 64) → BitVec 64
  | x :: xs, y :: ys => (x ^^^ y) ||| wordsDiff xs ys
  | _, _ => 0

end NistP
