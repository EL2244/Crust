import Aggregate.Outer.Statement.MessageClaim
open Aggregate.Iop.MessageClaim

/-! # The packed form of a list of messages -/

open Finset Aggregate.Iop.MessageClaim
namespace Refine.Aggregate.Codes
/-- The count of words that hold len bytes. -/
def nw (len : ℕ) : ℕ := (len + 7) / 8
/-- Word i of M' filled with zeros. -/
def bodyW (m : List Aggregate.Iop.MessageClaim.Octet) (i : ℕ) : W := (chunks8 m).getD i 0
end Refine.Aggregate.Codes

open Aggregate.Iop.MessageClaim
namespace Refine.Aggregate.Codes
/-- The count of messages, the code with the place of each run, the most words of a message, and whether lengths differ. -/
structure PackedList where
  count : ℕ
  code : List W
  starts : List ℕ
  most : ℕ
  mixed : Bool
/-- A run of the message m starts at place s of the code. -/
structure RunAt (code : List W) (s : ℕ) (m : List Aggregate.Iop.MessageClaim.Octet) : Prop where
  fits : s + 1 + nw m.length ≤ code.length
  len : (code.getD s 0 >>> 16).toNat = m.length
  body : ∀ i < nw m.length, code.getD (s + 1 + i) 0 = bodyW m i
/-- The list l holds the messages R. -/
structure PackedList.Ok (l : PackedList) (R : MsgList) : Prop where
  fits : Fits R
  count : l.count = R.length
  code : l.code = Aggregate.Iop.MessageClaim.code R
  starts : l.starts = [] ∨ l.starts.length = R.length
  run : ∀ i < R.length, RunAt l.code (l.starts.getD i 0) (R.getD i [])
  first : l.starts.getD 0 0 = 0
  most_ge : ∀ m ∈ R, nw m.length ≤ l.most
  most_le : l.most ≤ 26
  mixed : l.mixed = false → ∀ m ∈ R, m.length = (R.getD 0 []).length
end Refine.Aggregate.Codes
