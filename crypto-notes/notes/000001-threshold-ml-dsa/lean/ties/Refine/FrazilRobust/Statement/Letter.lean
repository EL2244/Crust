import Refine.SeedEngine.Statement.Readings
import Rust.FrazilRobust.Funs.Letter
/-! # Letters and joined strings

The paragraph on letters in section 6 of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Classical
open frazil_robust.letter (Reader)
open Common (Bytes)

/-- A part of a letter: its kind and its body. -/
abbrev Part := ℕ × Bytes
def partsIn (l : List (U8 × alloc.vec.Vec U8)) : List Part := l.map fun x => (x.1.val, bytes x.2.val)
/-- Parts of the kinds 5 to 7 and 10 to 12 have no answer. -/
def Answered (kind : ℕ) : Prop := kind ∉ [5, 6, 7, 10, 11, 12]
/-- Each string but the last goes after its length in three bytes. -/
def joinUp : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: l => le 3 x.length ++ x ++ joinUp l
/-- A letter. The top bit of a kind says that more parts follow. -/
def sealUp : List Part → Bytes
  | [] => []
  | [x] => le 1 x.1 ++ x.2
  | x :: l => le 1 (x.1 + 128) ++ le 3 x.2.length ++ x.2 ++ sealUp l
/-- The string after its length, and the bytes that follow it. -/
def nextPart (b : Bytes) : Option (Bytes × Bytes) :=
  let n := number (b.take 3)
  if 3 + n ≤ b.length then some ((b.drop 3).take n, b.drop (3 + n)) else none
/-- count strings that fill the bytes. -/
def splitUp : ℕ → Bytes → Option (List Bytes)
  | 0, b => if b = [] then some [] else none
  | 1, b => some [b]
  | n + 2, b => (nextPart b).bind fun x => (splitUp (n + 1) x.2).map (x.1 :: ·)
/-- At most n parts that fill the bytes. -/
def partsOf : ℕ → Bytes → Option (List Part)
  | n + 1, k :: b => if k.val < 128 then some [(k.val, b)] else (nextPart b).bind fun x => (partsOf n x.2).map ((k.val - 128, x.1) :: ·)
  | _, _ => none
/-- The parts of a letter: 256 at most, of which two at most have an answer. -/
def openUp (b : Bytes) : Option (List Part) := (partsOf 256 b).filter fun l => l.countP (Answered ·.1) ≤ 2

/-- **A reader** that stands inside the bytes takes len more or refuses, and then stays. -/
def Readers : Prop := Words64 → ∀ (r : Reader) (b : Slice U8), r.val ≤ b.val.length → let rest := (bytes b.val).drop r.val
  Reader.rest r b ⦃ x => bytes x.val = rest ⦄ ∧ Reader.end r b ⦃ x => x = if rest = [] then .Ok () else .Err .Malformed ⦄ ∧
  (∀ len : Usize, Reader.take r b len ⦃ x r' => if len.val ≤ rest.length then
      (∃ y, x = .Ok y ∧ bytes y.val = rest.take len.val) ∧ r'.val = r.val + len.val else x = .Err .Malformed ∧ r' = r ⦄ ∧
    (len.val ≤ 8 → Reader.number r b len ⦃ x r' => if len.val ≤ rest.length then
      (∃ y, x = .Ok y ∧ y.val = number (rest.take len.val)) ∧ r'.val = r.val + len.val else x = .Err .Malformed ∧ r' = r ⦄)) ∧
  Reader.digest r b ⦃ x r' => if 64 ≤ rest.length then (∃ y, x = .Ok y ∧ bytes y.val = rest.take 64) ∧ r'.val = r.val + 64
    else x = .Err .Malformed ∧ r' = r ⦄

/-- **Letters.** open and split return on all bytes, for counts up to 2^16. seal and join take kinds under 128 and under 2^60 bytes in all. -/
def Letters : Prop := Words64 →
  (∀ k : U8, letter.answered k ⦃ r => (r = true ↔ Answered k.val) ⦄) ∧
  (∀ b : Slice U8, letter.open b ⦃ r => Matches (partsIn ·.val = ·) r (orElse .Malformed (openUp (bytes b.val))) ⦄ ∧
    ∀ n : Usize, n.val ≤ 2 ^ 16 → letter.split b n ⦃ r => Matches (owned ·.val = ·) r (orElse .Malformed (splitUp n.val (bytes b.val))) ⦄) ∧
  (∀ l : Slice (U8 × alloc.vec.Vec U8), (∀ x ∈ l.val, x.1.val < 128) → (sealUp (partsIn l.val)).length < 2 ^ 60 →
    letter.seal l ⦃ r => bytes r.val = sealUp (partsIn l.val) ⦄) ∧
  ∀ l : Slice (alloc.vec.Vec U8), (joinUp (owned l.val)).length < 2 ^ 60 → letter.join l ⦃ r => bytes r.val = joinUp (owned l.val) ⦄

/-- **A holder reads what was written,** if each string but the last has under 2^24 bytes and a letter has 1 to 256 parts of kinds under 128, two at most with an answer. -/
def Rereads : Prop :=
  (∀ l : List Bytes, (∀ x ∈ l.dropLast, x.length < 2 ^ 24) → splitUp l.length (joinUp l) = some l) ∧
  ∀ l : List Part, l ≠ [] → l.length ≤ 256 → l.countP (Answered ·.1) ≤ 2 → (∀ x ∈ l, x.1 < 128) →
    (∀ x ∈ l.dropLast, x.2.length < 2 ^ 24) → openUp (sealUp l) = some l

end Refine.FrazilRobust
