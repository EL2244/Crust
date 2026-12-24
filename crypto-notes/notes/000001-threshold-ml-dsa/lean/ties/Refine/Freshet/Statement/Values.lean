import Refine.RangeKeys.Statement.Coordinator
import Refine.QuorumLock.Statement
import Fips204.Statement.Derived
import Common.Tools.RingSlots
import Rust.Freshet.Types
/-!
# Freshet on bytes: oracles, sizes, the lock's field, members, terms and tables

The specification of the crate's parts, as functions on byte strings, on values mod q and on elements of the lock's field.
Parties are numbered from 1, and a list with one entry for each party holds party i at place i - 1. A read x[i]! past the end
of a list gives zero or the empty list, where the code would panic; the claims show that it does not. Tests come in the order of
the code.
-/
noncomputable section
namespace Refine.Freshet
open Common Rust Classical
open Refine.QuorumLock (Root Reduced elem elemBytes)

/-- The lock's field: it has characteristic q and a root U of U^9 = 10, and each element has nine words. So it has q^9
elements. -/
class Lock where
  (F : Type) [field : Field F] [finite : Fintype F] (U : F) (root : Root U) (onto : ∀ y, ∃ a, Reduced a ∧ elem U a = y)
attribute [instance_reducible, instance] Lock.field Lock.finite
export Lock (F U)

namespace Spec
open Refine.Nilas (label first field)
open Refine.RangeKeys.Spec (Vals cut zeros lagrange points numbers Expands)

/-- The oracles of range keys, and the score of one row of a steered commitment, on lists of 16-bit numbers. They are any functions.
The claim Joins shows that the standards' hashes, ML-DSA at the crate's bounds on loops and the crate's own score are such oracles, beside any ML-KEM that
returns with its lengths, if cSHAKE256 never runs out of values below q. -/
structure Oracles extends toRange : Refine.RangeKeys.Spec.Oracles where (score : List ℕ → List ℕ → ℕ)
abbrev Abort := freshet.Abort
variable (O : Oracles)

/-- The first n bytes of G under a label. -/
def bytesG (lab : String) (x : Bytes) (n : ℕ) : Bytes := first (O.g (label lab) x) n
/-- n values mod q of G under a label, after a head of bytes. -/
def valsG (lab : String) (x : Bytes) (head n : ℕ) : Vals := (List.range n).map (O.values (label lab) x head)
/-- The n low bytes of k, high end first, and the number in the n bytes from place a. -/
def be (n k : ℕ) : Bytes := (le n k).reverse
def numberAt (x : Bytes) (a n : ℕ) : ℕ := number (cut x a n).reverse

/-! ## Sizes -/

/-- All sizes follow from the number of parties. -/
structure Setting where (n : ℕ)
namespace Setting
variable (s : Setting)
def Ok : Prop := 4 ≤ s.n ∧ s.n ≤ 128
def f : ℕ := (s.n - 1) / 3
def t : ℕ := s.n - s.f
def slots : ℕ := if 4 ≤ s.f then 5 else if s.f = 1 then 2 else 3
def degree : ℕ := s.f + s.slots - 1
def groups : ℕ := (5 + s.slots - 1) / s.slots
def bits : ℕ := if s.f ≤ 8 then 13 else 14
def span : ℕ := if s.f ≤ 12 then 1024 else if s.f ≤ 21 then 512 else 256
/-- The last weight of the second part of a nonce lot. -/
def last : ℕ := if s.f ≤ 12 then 160 else if s.f ≤ 21 then 119 else 89
def parties : List ℕ := List.range' 1 s.n
def Rising (S : List ℕ) : Prop := Refine.Nilas.Rising s.n S
/-- The values in a share of five ring elements. -/
def width : ℕ := 256 * s.groups
def rowLen : ℕ := 26 * (s.f + 1)
def shareLen : ℕ := 736 * s.groups
def firstLen : ℕ := 48 + s.rowLen + 10 * s.n
def secondLen : ℕ := 40 + s.rowLen + 10 * s.n + s.shareLen
def listLen (count : ℕ) : ℕ := 2 + (s.n + 7) / 8 + 3309 * count
def claimLen : ℕ := 64 + s.rowLen
def recordLen : ℕ := 104 * (s.n + 1) + s.shareLen
end Setting
/-- The point of slot u. -/
def slot (u : ℕ) : Fq := -((u + 1 : ℕ) : Fq)

/-! ## The lock's field -/
section Field
variable [Lock]
instance : Inhabited F := ⟨0⟩
/-- The element whose nine words stand in v from place a on. -/
def ofVals (v : Vals) (a : ℕ) : F := ∑ k ∈ Finset.range 9, (v[a + k]!.val : F) * U ^ k
/-- The 26 bytes of an element, and elements one after the other. -/
def enc (y : F) : Bytes := elemBytes [(Lock.onto y).choose]
def encs (l : List F) : Bytes := l.flatMap enc
/-- The n elements that the bytes from place a on encode, if they encode any. -/
def readElems (x : Bytes) (a n : ℕ) : Except Abort (List F) :=
  if h : ∃ l : List F, l.length = n ∧ encs l = cut x a (26 * n) then .ok h.choose else .error .Malformed
/-- The value at party i of the polynomial with the coefficients p, lowest first. -/
def valueAt (p : List F) (i : ℕ) : F := ∑ e ∈ Finset.range p.length, p[e]! * (i : F) ^ e
/-- The weighted sum of elements, under weights mod q. -/
def carry (v : List F) (w : Vals) : F := ∑ b ∈ Finset.range w.length, v[b]! * (w[b]!.val : F)
end Field

/-! ## Members and lists -/

/-- The bytes that stand before each signed body, the identity keys, and their hash. -/
structure Members where (frame keys hash : Bytes)
def keyAt (keys : Bytes) (k : ℕ) : Bytes := cut keys (1952 * k) 1952
def newMembers (s : Setting) (frame keys : Bytes) : Except Abort Members :=
  if keys.length ≠ 1952 * s.n then .error .Malformed
  else if ((List.range s.n).map (keyAt keys)).Nodup then
    .ok ⟨frame, keys, bytesG O "freshet/members" (le 1 s.n ++ keys ++ frame) 64⟩
  else .error .Members
/-- What member i signs for a body: the frame, i - 1 in four bytes and the body. -/
def Members.message (m : Members) (i : ℕ) (body : Bytes) : Bytes := m.frame ++ be 4 (i + 2 ^ 32 - 1) ++ body
/-- The outside call of Verify at ML-DSA-65 takes σ from member i on the body, under the empty context. -/
def Members.Signed (m : Members) (i : ℕ) (body σ : Bytes) : Prop :=
  1 ≤ i ∧ i ≤ m.keys.length / 1952 ∧ O.verify 65 (keyAt m.keys (i - 1)) (Nilas.formatted [] (m.message i body)) σ = true
/-- The numbers whose bit is set in the bitmap of a list. -/
def marked (s : Setting) (list : Bytes) : List ℕ :=
  ((List.range (8 * ((s.n + 7) / 8))).filter fun i => list[2 + i / 8]!.val.testBit (i % 8)).map (· + 1)
/-- The signers, if this is a list of exactly count signatures. -/
def signers (s : Setting) (count : ℕ) (list : Bytes) : Option (List ℕ) :=
  if count ≤ s.n ∧ list.length = s.listLen count ∧ list[0]! = 0 ∧ list[1]!.val = s.n ∧ (marked s list).length = count ∧
    ∀ i ∈ marked s list, i ≤ s.n then some (marked s list) else none
def signature (s : Setting) (list : Bytes) (j : ℕ) : Bytes := cut list (s.listLen j) 3309
/-- The list holds signatures of exactly count members on one body, and count is above f. -/
def Members.Check (m : Members) (s : Setting) (body : Bytes) (count : ℕ) (list : Bytes) : Prop :=
  ∃ who ∈ signers s count list, s.f < count ∧ ∀ j < count, m.Signed O who[j]! body (signature s list j)
/-- The bytes of a list before its signatures. -/
def listHead (s : Setting) (who : List ℕ) : Bytes := [0] ++ le 1 s.n ++ (List.range ((s.n + 7) / 8)).map fun b =>
  .ofNat 256 (∑ k ∈ Finset.range 8, if 8 * b + k + 1 ∈ who then 2 ^ k else 0)

/-! ## Terms and tables -/

/-- The views of a session and their keys. Key k serves the span views from first + k span on. -/
structure Terms where (note : Bytes) (first views span : ℕ) (keys : Bytes)
/-- The number of keys, if the numbers fit. -/
def keyCount (s : Setting) (first views span : ℕ) : Except Abort ℕ :=
  if views = 0 ∨ span = 0 ∨ s.span < span ∨ 16 * span < views ∨ 2 ^ 64 ≤ first + views then .error .Malformed
  else .ok ((views + span - 1) / span)
/-- Terms from place a, and the place after them. -/
def readTerms (s : Setting) (x : Bytes) (a : ℕ) : Except Abort (Terms × ℕ) :=
  let b := a + 1 + x[a]!.val
  if x.length ≤ a ∨ x[a]! = 0 ∨ x.length < b + 14 then .error .Malformed else do
    let k ← keyCount s (numberAt x b 8) (numberAt x (b + 8) 4) (numberAt x (b + 12) 2)
    let e := b + 14 + 1952 * k
    if x.length < e then .error .Malformed
    else pure (⟨cut x (a + 1) x[a]!.val, numberAt x b 8, numberAt x (b + 8) 4, numberAt x (b + 12) 2, cut x (b + 14) (1952 * k)⟩, e)
namespace Terms
variable (τ : Terms)
def bytes : Bytes := le 1 τ.note.length ++ τ.note ++ be 8 τ.first ++ be 4 τ.views ++ be 2 τ.span ++ τ.keys
def count : ℕ := τ.keys.length / 1952
/-- The terms are of the form that a reader gives. -/
def Ok (s : Setting) : Prop :=
  1 ≤ τ.note.length ∧ τ.note.length ≤ 255 ∧ keyCount s τ.first τ.views τ.span = .ok τ.count ∧ τ.keys.length = 1952 * τ.count
/-- The place of a view among the views of the session. -/
def place (view : ℕ) : Except Abort ℕ :=
  if view < τ.first ∨ τ.first + τ.views ≤ view then .error .View else .ok (view - τ.first)
/-- The view of a message, which begins with the view, the length of the note and the note. -/
def viewOf (M : Bytes) : Except Abort ℕ :=
  if M.length < 9 + τ.note.length ∨ M[8]!.val ≠ τ.note.length ∨ cut M 9 τ.note.length ≠ τ.note then .error .Message
  else .ok (numberAt M 0 8)
/-- The key of the view at place p. -/
def keyFor (p : ℕ) : Bytes := keyAt τ.keys (p / τ.span)
/-- ExpandA ends within the bound of the code on the seed of each key. -/
def Expand : Prop := ∀ k < τ.count, Expands (keyAt τ.keys k)
end Terms

/-- The number that marks a view with no nonce. -/
def noNonce : ℕ := 2 ^ 32 - 1
/-- The number of the nonce, the shift and the high bits of the commitment. -/
structure Entry where (nonce shift : ℕ) (w1 : Vec 6 (ZMod 16))
def Entry.bytes (e : Entry) : Bytes := be 4 e.nonce ++ be 2 e.shift ++ w1Encode e.w1
/-- Entry p of entries that begin at place a. -/
def entryAt (x : Bytes) (a p : ℕ) : Entry :=
  ⟨numberAt x (a + 774 * p) 4, numberAt x (a + 774 * p + 4) 2, fun i => (field 4 (x.drop (a + 774 * p + 6)) i : ZMod 16)⟩
/-- The numbers of the nonces rise, each lies in the block of its key, and each shift is in range. -/
def EntriesFit (τ : Terms) (x : Bytes) (a : ℕ) : Prop := ∀ p < τ.views, (entryAt x a p).nonce ≠ noNonce →
  (entryAt x a p).nonce / τ.span = p / τ.span ∧ (entryAt x a p).shift < 8192 ∧
    ∀ u < p, (entryAt x a u).nonce ≠ noNonce → (entryAt x a u).nonce < (entryAt x a p).nonce

/-- A table with its digest, terms and base, and the place of its entries. -/
structure Table where (s : Setting) (tab : Bytes) (terms : Terms) (base : List ℕ) (bytes : Bytes) (entries : ℕ)
def readTable (s : Setting) (x : Bytes) : Except Abort Table := do
  let (τ, a) ← readTerms s x 64
  let base := numbers (cut x a s.t)
  if x.length ≠ a + s.t + 774 * τ.views ∨ ¬ s.Rising base then .error .Malformed
  else if ¬ EntriesFit τ x (a + s.t) then .error .Nonces
  else if ¬ τ.Expand then .error .Malformed
  else pure ⟨s, bytesG O "freshet/table" (le 1 s.n ++ x) 64, τ, base, x, a + s.t⟩
namespace Table
variable (T : Table)
def entry (p : ℕ) : Entry := entryAt T.bytes T.entries p
/-- The place of a view that has a nonce. -/
def place (view : ℕ) : Except Abort ℕ := do
  let p ← T.terms.place view
  if (T.entry p).nonce = noNonce then .error .View else pure p
/-- The place of the view that a message names. -/
def placeOf (M : Bytes) : Except Abort ℕ := T.terms.viewOf M >>= T.place
/-- The value at x of the polynomial of degree below T with the values c at the base. -/
def across [Lock] (c : List F) (x : ℕ) : F := carry c (lagrange (points T.base) x)
end Table

end Refine.Freshet.Spec
