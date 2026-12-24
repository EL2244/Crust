import Aggregate.Inner.Statement.Unpack
import Aggregate.Outer.Statement.Layout
/-! # Indices, pair lists and the counting steps of the security proof

This module defines the size classes of a key list for the ring digest (section 1 of specs/two-layer-variants.md), the
map from an index to its shard, offset and place, and the key table of each shard. It defines the entries and calls of
an aggregate, checks from steps 1, 4 and 5 of the verifier (section 9 of specs/moraine-two-layer.md), the message list of each entry,
and the pairs that an accepting call returns. It states, without proof,
that each list of at most 16,320 keys fits its size class
(`ClassStmt`), and that each accepted pair
is named, with its message, by some entry
(`PairsStmt`). No
statement reads the inner hash or the outer hash. -/

open Finset Aggregate.Iop.Decode
open scoped Classical

namespace Aggregate.Iop.Entries

/-- Keys, messages and signatures are lists of bytes. -/
abbrev Bytes : Type := List (Fin 256)

open Aggregate.Circuit Aggregate.Circuit.Compact in
/-- A function that stands in for FIPS 204's ExpandA. It maps a byte string, a row index below 6 and a column index below
5 to an element of `Ring.V`. -/
abbrev Expand : Type := Bytes → Fin 6 → Fin 5 → Ring.V

/-- A size class, given by two exponents. `lc` is the base-2 logarithm of the number of places over all shards, and `ln`
is that of the places in one shard. So the class has 2^(lc - ln) shards of 2^ln places each. -/
structure Shape where (lc ln : ℕ)

/-- The size class `(lc, ln)` of a list of `n` keys is (8, 8) up to 256 keys, (10, 10) up to 1,024 keys and (14, 12) for
every larger `n`. Here `ln` is the specification's nu, and `lc - ln` is the height ht of the tree of shards. -/
def classOf (n : ℕ) : Shape := if n ≤ 256 then ⟨8, 8⟩ else if n ≤ 1024 then ⟨10, 10⟩ else ⟨14, 12⟩

namespace Shape
variable (s : Shape)

/-- The number of shards is 2^(lc - ln). -/
def shards : ℕ := 2 ^ (s.lc - s.ln)
/-- The most keys that one shard holds. It is 2^ln - 16 if ln < lc, and 2^ln otherwise, as in section 1 of specs/two-layer-variants.md. -/
def H : ℕ := if s.ln < s.lc then 2 ^ s.ln - 16 else 2 ^ s.ln
/-- The most signers that one inner proof holds, 2^ln - 16. This is Hmax for the ring digest, which has 16 spare slots. -/
def H' : ℕ := 2 ^ s.ln - 16
/-- Index `i` lies in shard i div H. -/
def shard (i : ℕ) : ℕ := i / s.H
/-- Index `i` has the offset i mod H in its shard. -/
def offset (i : ℕ) : ℕ := i % s.H
/-- The place of index `i` is 2^ln times its shard plus its offset. It is the position of the index in a bitmap that gives
each shard 2^ln bits. -/
def place (i : ℕ) : ℕ := 2 ^ s.ln * s.shard i + s.offset i
/-- The number of keys in shard `t` of a list of `n` keys is min(H, n - H t). It is zero if n <= H t. -/
def indices (n t : ℕ) : ℕ := min s.H (n - s.H * t)
/-- The index at offset `o` of shard `t` is H t + o. -/
def index (t o : ℕ) : ℕ := s.H * t + o

/-- The size class can hold a list of `n` keys. It requires 6 <= ln, so that a shard's bitmap fills whole words, and ln <=
lc. It also requires that `n` is at most `H` times the number of shards. -/
def Holds (n : ℕ) : Prop := 6 ≤ s.ln ∧ s.ln ≤ s.lc ∧ n ≤ s.H * s.shards

end Shape

/-- A key list with one matrix for each index, which for the ring digest is two ring elements. The field `n` is the number
of keys, `pk i` holds the bytes of key `i`, and `a i`, `b i` give the integer coefficients of the two elements of its
matrix. The field `absent` holds the bytes of the absent key. -/
structure Roster where
  n : ℕ
  pk : ℕ → Bytes
  (a b : ℕ → ℕ → ℤ)
  absent : Bytes

/-- The contents of the key table of shard `t`, whose count of keys is `s.indices C.n t`. An offset `o` below that count
holds the key and the matrix of index H t + o. Each later offset holds the absent key with a zero matrix. -/
def Roster.reg (C : Roster) (s : Shape) (t : ℕ) : Shard where
  nKeys := s.indices C.n t
  pk o := if o < s.indices C.n t then C.pk (s.index t o) else C.absent
  absent := C.absent
  a o := if o < s.indices C.n t then C.a (s.index t o) else 0
  b o := if o < s.indices C.n t then C.b (s.index t o) else 0

/-- For every `n` up to 16,320, the size class `classOf n` holds `n` keys, has ln <= 12 and has at most four shards. The
three size classes have `H` equal to 256, 1,024 and 4,080. The further shape (14, 10) has `H` equal to 1,008 and holds
16,128 keys. -/
def ClassStmt : Prop :=
  (∀ n ≤ 16320, (classOf n).Holds n ∧ (classOf n).ln ≤ 12 ∧ (classOf n).shards ≤ 4) ∧
  (classOf 1).H = 256 ∧ (classOf 257).H = 1024 ∧ (classOf 1025).H = 4080 ∧
  (⟨14, 10⟩ : Shape).H = 1008 ∧ (⟨14, 10⟩ : Shape).Holds 16128

/-- The sum of the `k` largest values of `f` on `I`. The code defines it as the largest sum of `f` over a subset of `I`
with at most `k` elements. -/
def largest {ι : Type} (k : ℕ) (I : Finset ι) (f : ι → ℕ) : ℕ :=
  {J ∈ I.powerset | #J ≤ k}.sup fun J => ∑ x ∈ J, f x

section Words
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The bitwise OR of two words, computed as a + b + (a AND b). A word is an element of `K`, and its bits are its
coordinates in the basis `β`. -/
noncomputable def wordOr (a b : K) : K :=
  a + b + β.equivFun.symm fun z => bit β a z * bit β b z

/-- The value `orOver β f k` is the bitwise OR of the words `f c` over c < k. It is zero for k = 0. -/
noncomputable def orOver (f : ℕ → K) : ℕ → K
  | 0 => 0
  | c + 1 => wordOr β (orOver f c) (f c)

/-- The set of positions p < `m` whose bit is set in the string of words `words`. Position p is bit p mod 64 of word p /
64, rounded down. The bits of a word in `K` are its coordinates in the basis `β`. -/
noncomputable def setBits (words : ℕ → K) (m : ℕ) : Finset ℕ :=
  {p ∈ range m | bit β (words (p / 64)) (Fin.ofNat 64 p) = 1}

end Words

/-- The part of an outer witness that the statements on bitmaps read. The field `k` counts the inner proofs, and `digit c
l` is the digit at level `l` of the path from the shard of proof `c`. The value `bm c i` is word `i` of that proof's
bitmap, and `clear c` holds its digest words. -/
structure Wit (K : Type) where
  k : ℕ
  (digit bm : ℕ → ℕ → K)
  clear : ℕ → ℕ → ℕ → BitVec 64

namespace Wit
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (w : Wit K)
  (β : Module.Basis (Fin 64) (ZMod 2) K) (s : Shape)

/-- Each of the lc - ln path digits of each inner proof c < k equals its own square, so it is 0 or 1. A node of the tree
of shards has two children, so a digit is one bit. -/
def Boolean : Prop := ∀ c < w.k, ∀ l < s.lc - s.ln, w.digit c l * w.digit c l = w.digit c l

/-- The shard number of inner proof `c`, read from its lc - ln digits with the lowest first. A digit at level l adds 2^l
if it equals 1, and nothing otherwise. -/
noncomputable def t (c : ℕ) : ℕ :=
  ∑ l ∈ range (s.lc - s.ln), if w.digit c l = 1 then 2 ^ l else 0

/-- The product over the levels l < lc - ln of (digit l of proof `c`) + (bit l of `u`) + 1. If the digits are 0 or 1, it
is 1 when they are the low lc - ln bits of `u` and 0 otherwise. It is 1 if there is one shard. -/
noncomputable def sel (c u : ℕ) : K :=
  ∏ l ∈ range (s.lc - s.ln), (w.digit c l + (if u.testBit l then 1 else 0) + 1)

/-- The string `bits` is the union of the inner proofs' bitmaps, shard by shard. For each shard `u` and each i < 2^ln /
64, word u (2^ln / 64) + i of `bits` is the OR over c < k of `w.sel s c u` times word `i` of the bitmap of proof `c`. -/
def W3 (bits : ℕ → K) : Prop :=
  ∀ u < s.shards, ∀ i < 2 ^ s.ln / 64,
    bits (u * (2 ^ s.ln / 64) + i) = orOver β (fun c => w.sel s c u * w.bm c i) w.k

/-- The set offsets of inner proof `c`. These are the set bits among the first 2^ln bits of its bitmap. -/
noncomputable def offsets (c : ℕ) : Finset ℕ := setBits β (w.bm c) (2 ^ s.ln)

/-- Inner proof `c` sets the place `p`. Its bitmap, with each word multiplied by `sel` at the shard p div 2^ln, has bit p
mod 2^ln set. -/
def Sets (c p : ℕ) : Prop :=
  p % 2 ^ s.ln ∈ setBits β (fun i => w.sel s c (p / 2 ^ s.ln) * w.bm c i) (2 ^ s.ln)

/-- The least c < k such that inner proof c sets the place `p`. It is 0 if no proof sets that place. -/
noncomputable def least (p : ℕ) : ℕ := sInf {c | c < w.k ∧ w.Sets β s c p}

/-- The data of inner proof `c` on one message. It has the set offsets of the proof's bitmap, the message `M` at every
offset and the digest words `w.clear c`. The rows `R` of the committed key table are arbitrary. -/
noncomputable def inner (R : ℕ → ℕ → ℕ → ℕ → ℤ) (M : Bytes) (c : ℕ) : InnerStmt :=
  ⟨R, w.offsets β s c, fun _ => M, w.clear c⟩

end Wit

/-- An entry of an aggregate. `t` is the number of its shard, `r` is the number of the pair list that it names, and `bm`
is the set of offsets whose bits are set. The entry names the indices H t + o for each o in `bm`. -/
structure Entry where
  (t r : ℕ)
  bm : Finset ℕ

/-- The two verifier calls on an aggregate. `each` is VerifyEach and holds a list of pair lists, each a list of (index,
message) pairs. `one` is Verify and holds the single message `M`. -/
inductive Call
  | each (pairLists : List (List (ℕ × Bytes)))
  | one (M : Bytes)

/-- The indices that an entry names. They are H t + o for its shard `t` and its set offsets o. -/
def Entry.indices (e : Entry) (s : Shape) : Finset ℕ := e.bm.image (s.index e.t)

/-- The set of indices that appear in a pair list. -/
def listed (pairList : List (ℕ × Bytes)) : Finset ℕ := (pairList.map Prod.fst).toFinset

/-- The call passes the checks on pair lists in step 1 of the aggregate verifier, for a key list of `n` keys. For `each`,
it holds one to four pair lists, and each of them is non-empty, has strictly rising indices and has every index below
`n`. The tests on the form of a message and on the need are left out, so a `one` call always passes. -/
def Call.Ok (n : ℕ) : Call → Prop
  | .each pairLists => 1 ≤ pairLists.length ∧ pairLists.length ≤ 4 ∧ ∀ pairList ∈ pairLists, pairList ≠ [] ∧
      (pairList.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ pairList, p.1 < n
  | .one _ => True

/-- The entry passes step 4 of the aggregate verifier (section 9 of specs/moraine-two-layer.md). Its shard has a key, and each set offset
is below the shard's count of keys. The bitmap has at least one and at most `H'` set bits. -/
def Entry.Step4 (e : Entry) (s : Shape) (n : ℕ) : Prop :=
  0 < s.indices n e.t ∧ (∀ o ∈ e.bm, o < s.indices n e.t) ∧ e.bm.Nonempty ∧ #e.bm ≤ s.H'

/-- The first `k` entries pass the Cover test in step 5 of the aggregate verifier. On pair lists, each entry names a pair
list, and the indices of each pair list are the union of the indices of the entries that name it. On one message, each
entry has list number 0, and the test of the need is left out. -/
def Call.Step5 (s : Shape) (k : ℕ) (es : ℕ → Entry) : Call → Prop
  | .each pairLists => (∀ c < k, (es c).r < pairLists.length) ∧ ∀ r < pairLists.length,
      listed (pairLists.getD r []) = {c ∈ range k | (es c).r = r}.biUnion fun c => (es c).indices s
  | .one _ => ∀ c < k, (es c).r = 0

/-- The message that the call gives index `j` under pair list number `r`. For `each`, it is the message that pair list `r`
pairs with `j`, or the empty string if the list or the pair is missing. For `one`, it is the call's message `M`,
whatever `r` and `j` are. -/
def Call.message : Call → ℕ → ℕ → Bytes
  | .each pairLists, r, j => ((pairLists.getD r []).lookup j).getD []
  | .one M, _, _ => M

/-- The message list of entry `e`, as in step 7 of the aggregate verifier: one message for each set offset, by rising
offset. It takes each message from the pair list that the entry names, or takes the call's one message. An index that
this pair list lacks gets the empty string. -/
def Call.msgList (call : Call) (s : Shape) (e : Entry) : List Bytes :=
  (e.bm.sort (· ≤ ·)).map fun o => call.message e.r (s.index e.t o)

/-- The message that the message list `msgList` gives the set offset `o` of the bitmap `bm`. It is the element of
`msgList` at the rank of `o`, which is the count of offsets in `bm` below `o`. Past the end of `msgList` it is the
empty string. -/
def gives (msgList : List Bytes) (bm : Finset ℕ) (o : ℕ) : Bytes := msgList.getD #{o' ∈ bm | o' < o} []

/-- The pairs (index, message) that an accepting call returns, as in step 11 of the aggregate verifier. On pair lists
these are all pairs of all lists. On one message `M` these are the indices that the first `k` entries name, each
paired with `M`. -/
def Call.pairs (s : Shape) (k : ℕ) (es : ℕ → Entry) : Call → Set (ℕ × Bytes)
  | .each pairLists => {p | ∃ pairList ∈ pairLists, p ∈ pairList}
  | .one M => {p | (∃ c < k, p.1 ∈ (es c).indices s) ∧ p.2 = M}

/-- Let a call be well formed for `n` keys, let its `k` entries pass the Cover test of step 5, and let (j, M) be a
returned pair. Then some entry c < k has a set offset `o` whose index is `j`. The message list of that entry gives `o`
the message `M`. -/
def PairsStmt : Prop :=
  ∀ (s : Shape) (n k : ℕ) (es : ℕ → Entry) (call : Call) (j : ℕ) (M : Bytes),
    call.Ok n → call.Step5 s k es → (j, M) ∈ call.pairs s k es →
    ∃ c < k, ∃ o ∈ (es c).bm, s.index (es c).t o = j ∧ gives (call.msgList s (es c)) (es c).bm o = M

end Aggregate.Iop.Entries
