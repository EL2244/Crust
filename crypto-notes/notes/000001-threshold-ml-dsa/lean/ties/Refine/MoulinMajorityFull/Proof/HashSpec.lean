import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.StreamKept
import Rust.MoulinMajorityFull.Models.Hash
/-! # How the values of hash.rs are read

A label is read as a string, a stream as the bytes that it gives from now on, and a span as the bytes that lie in it.
The streams here are those of the main translation, whose sponge is a model. -/
open MoulinMajority
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std moulin_majority_full Refine.MoulinMajorityFull.Code Finset
open Common (Bytes)

/-- The Rust string l has the bytes of s, one for each character. -/
def Spells (l : Str) (s : String) : Prop := hash.spelled l = text s
/-- The stream s gives the bytes t from now on: first what it holds from its place on, and then the bytes of its sponge.
Its place lies within the held bytes, of which there are at least 8. -/
structure StreamIs (s : hash.Stream) (t : Xof) : Prop where
  le : s.at.val ≤ s.held.val.length
  room : 8 ≤ s.held.val.length
  eq : ahead s.held.val s.at.val s.sponge.out = t
/-- The stream s has just been opened, has blocks of 136 bytes and gives the bytes t. Such streams can be joined. -/
def Unread (s : hash.Stream) (t : Xof) : Prop := s = hash.opened 136#usize t
/-- The stream s is unread and gives the game's stream g, as far as the 2^25 bytes of g go. -/
def Opens (s : hash.Stream) (g : MoulinMajority.Stream) : Prop := ∃ t, Unread s t ∧ t.Reads g 0
/-- The stream s gives the game's stream g from the place start on. -/
def ReadsAt (s : hash.Stream) (g : MoulinMajority.Stream) (start : ℕ) : Prop := ∃ t, StreamIs s t ∧ t.Reads g start
/-- The four lanes of f give the bytes t 0 to t 3. -/
def FourIs (f : hash.Four) (t : ℕ → Xof) : Prop := ∀ l < 4, f.lanes l = t l
/-- The two parts that hash_long hashes. The first holds the first 64 bytes of SHAKE256 on each of four lanes, word by
word, and the second the bytes after the last whole group of four blocks. -/
def Tables.longParts (X : Tables) (y : Bytes) : List Bytes := let rounds := y.length / 544
  [(List.range 32).flatMap fun j => le 8 (wordOfFour (fun l => X.shake256 (laneInput y rounds l)) j), y.drop (544 * rounds)]
/-- What the streams 0 to n - 1 add at place i, mod m. Stream l adds its draw number i - starts l, or subtracts it if adds
l is false, where i lies among the count places from starts l on. -/
noncomputable def drawnAt (m n count : ℕ) (g : ℕ → MoulinMajority.Stream) (starts : ℕ → ℕ) (adds : ℕ → Bool) (i : ℕ) : ZMod m :=
  ∑ l ∈ range n, if starts l ≤ i ∧ i < starts l + count then
    (if adds l then 1 else -1) * ((g l).draw m (i - starts l) : ZMod m) else 0

/-- The capacity that encode sets aside: the sum of the lengths of the parts, with 9 bytes more for each. -/
def Code.roomOf (p : List Bytes) : ℕ := (p.map fun s => s.length + 9).sum
/-- The span a lies within the bytes y and holds s there. -/
def SpanIs (y : Bytes) (a : hash.Span) (s : Bytes) : Prop :=
  a.start.val ≤ a.end.val ∧ a.end.val ≤ y.length ∧ between y a.start.val a.end.val = s
/-- The spans l hold the parts p in y, one for one. -/
def Parts (y : Bytes) (l : List hash.Span) (p : List Bytes) : Prop := List.Forall₂ (SpanIs y) l p
/-- What a decoder gives on y. A list of spans holds parts below 2^61 bytes that meet P and have the encoding y, and none
means that no such parts exist. -/
def Decodes (P : List Bytes → Prop) (y : Bytes) (r : Option (alloc.vec.Vec hash.Span)) : Prop :=
  r.elim (∀ p, ShortParts p → P p → encode p ≠ y) fun l => ∃ p, Parts y l.val p ∧ ShortParts p ∧ P p ∧ encode p = y
end Refine.MoulinMajorityFull
