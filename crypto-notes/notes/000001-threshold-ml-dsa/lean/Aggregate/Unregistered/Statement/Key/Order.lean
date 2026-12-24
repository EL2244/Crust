import Aggregate.Unregistered.Statement.Key.WideDefs
/-! # Records, their order, the lists and the list digest

This module belongs to the form for unregistered keys. It defines the words of a key and of a record, the order of
records, the lists that the bitmaps of an aggregate select, and the digests `kd` and `dg`, where `dg` is the md of the
specification. These follow section 3 and steps 4, 5 and 7 of VerifyAny in section 7 of specs/unregistered-keys.md. A record is a list of 252 words. The module
states two claims: each record has a slot in some inner
proof, and the digest fixes a list up to a collision of the hash. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

/-- The 244 words of the key `pk`. Word i is `keyWord pk i`. -/
def keyWords (pk : List Octet) : List W := (List.range 244).map (keyWord pk)
/-- The record of the key `pk` and the message hash `mu`, as 252 words. Word i is `rowOf pk mu i`. -/
def rowWords (pk mu : List Octet) : List W := (List.range 252).map (rowOf pk mu)

/-- The list of numbers by which records are ordered. It holds the words of `row` from position 244 on (the words of mu),
then the first 244 words (the key's words). Each word is read as an unsigned number. -/
def sortKey (row : List W) : List ℕ := (row.drop 244 ++ row.take 244).map BitVec.toNat

/-- `S` is the list of records `R` in sorted order. It is a permutation of `R`, and each earlier record has a `sortKey` at
most that of each later record, in the lexicographic order. -/
def SortedFrom (R S : List (List W)) : Prop := S.Perm R ∧ S.Pairwise fun a b => sortKey a ≤ sortKey b

/-- The places below `len` that the bitmap `bm` sets, in rising order. -/
def placesOf (len : ℕ) (bm : ℕ → Bool) : List ℕ := (List.range len).filter bm

/-- The tests on the `k` bitmaps `bm c` of an aggregate whose inner proofs have 2^`n` slots, as in steps 4 and 5 of
VerifyAny. Each bitmap sets at least one place below `len`, and 16 plus the count of such places is at most 2^`n`. The
union of the bitmaps sets `len` places below `len`, and bits from `len` on are not tested. -/
def Covers (n k len : ℕ) (bm : ℕ → ℕ → Bool) : Prop :=
  (∀ c < k, 1 ≤ (placesOf len (bm c)).length ∧ 16 + (placesOf len (bm c)).length ≤ 2 ^ n) ∧
  (placesOf len fun i => (List.range k).any fun c => bm c i).length = len

/-- The list of one inner proof. It holds the records of `S` at the places that the bitmap `bm` sets, in rising order of
place. -/
def listOf (S : List (List W)) (bm : ℕ → Bool) : List (List W) := (placesOf S.length bm).map (S.getD · [])

/-- Each record has a slot. First, if `R` and `R'` are permutations of each other and each record of `R` has 252 words,
then any sorted form of `R` equals any sorted form of `R'`. Second, let `S` be a sorted form of `R` and let the `k`
bitmaps satisfy `Covers n k S.length bm`. Then each record of `R` stands at some rank `i` in the list of some `c < k`,
its slot 16 + `i` lies below 16 plus the length of that list, and this sum is at most 2^`n`. Also each record in the
list of any `c < k` is a record of `R`. -/
def Indexed : Prop :=
  (∀ R R' S S', R.Perm R' → SortedFrom R S → SortedFrom R' S' → (∀ r ∈ R, r.length = 252) → S = S') ∧
  ∀ (n k : ℕ) (R S : List (List W)) (bm : ℕ → ℕ → Bool), SortedFrom R S → Covers n k S.length bm →
    (∀ r ∈ R, ∃ c < k, ∃ i, (listOf S (bm c))[i]? = some r ∧ 16 + i < 16 + (listOf S (bm c)).length ∧
      16 + (listOf S (bm c)).length ≤ 2 ^ n) ∧
    ∀ c < k, ∀ r ∈ listOf S (bm c), r ∈ R

/-- The digest of a record's key under a hash `h` that takes a domain and an input. It hashes the first 244 words of `row`
in the domain `0x2b`. -/
def kd (h : ℕ → List W → List W) (row : List W) : List W := h 0x2b (row.take 244)
/-- The input of the list digest. For each record of `L` in order, it holds the record's `kd` and then the record's words
from position 244 on (the words of mu). -/
def dgInput (h : ℕ → List W → List W) (L : List (List W)) : List W := L.flatMap fun row => kd h row ++ row.drop 244
/-- The digest of the list `L`, which is md in section 3 of specs/unregistered-keys.md. It hashes `dgInput h
L` with `h` in the domain `0x2a`. -/
def dg (h : ℕ → List W → List W) (L : List (List W)) : List W := h 0x2a (dgInput h L)

/-- The words fix the bytes, and the digest fixes the list up to a collision. Two keys of 1,952 bytes with equal
`keyWords` are equal. For keys of 1,952 bytes and message hashes of 64 bytes, the first 244 words of `rowWords pk mu`
are `keyWords pk`, and equal records have equal keys and equal message hashes. If every output of `h` has 7 words and
every record of `L` and `L'` has 252 words, then `dgInput h L` has 15 words for each record of `L`. Under the same
hypotheses, `dg h L = dg h L'` implies that the lists are equal, or that their inputs `dgInput` differ, or that a
record of `L` and a record of `L'` differ in their first 244 words and share `kd`. -/
def Coded : Prop :=
  (∀ pk pk' : List Octet, pk.length = 1952 → pk'.length = 1952 → keyWords pk = keyWords pk' → pk = pk') ∧
  (∀ pk pk' mu mu' : List Octet, pk.length = 1952 → pk'.length = 1952 → mu.length = 64 → mu'.length = 64 →
    (rowWords pk mu).take 244 = keyWords pk ∧ (rowWords pk mu = rowWords pk' mu' → pk = pk' ∧ mu = mu')) ∧
  ∀ (h : ℕ → List W → List W) (L L' : List (List W)), (∀ d x, (h d x).length = 7) → (∀ r ∈ L ++ L', r.length = 252) →
    (dgInput h L).length = 15 * L.length ∧
    (dg h L = dg h L' → L = L' ∨ dgInput h L ≠ dgInput h L' ∨
      ∃ r ∈ L, ∃ r' ∈ L', r.take 244 ≠ r'.take 244 ∧ kd h r = kd h r')

/-- The claim of this module. Both `Indexed` and `Coded` hold. -/
def OrderStmt : Prop := Indexed ∧ Coded

end Aggregate.Circuit.Unregistered
