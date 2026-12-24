import Aggregate.Inner.Statement.Relation
import Aggregate.Outer.Statement.Entries
/-! # Indices, shards and entries of the aggregate

This module fixes the size classes of section 2 of specs/moraine-two-layer.md. It defines how an index of the key list maps to a
shard, an offset and a place, and it defines the key table of each shard. An inner proof keeps 64 spare slots for the
digest, so the most signers `H'` of an inner proof is 2^ln - 64, and with several shards the most keys `H` of a shard
is 2^ln - 64 too. The statements cover the class table, the fitting of pair lists into entries (section 10), the pairs
that the verifier returns (section 9), and the renaming of an inner proof's indices from shard offsets to list
indices. -/

open Finset
open Aggregate.Iop.Entries (Bytes Entry Call listed gives largest)
open scoped Classical

namespace Aggregate.Iop.Mod.Indices

/-- A size class with 2^(lc - ln) shards of 2^ln places each. The field `lc` is the log of the count of all places, and
`ln` is the log of the slot count of one inner proof. -/
structure Class where (lc ln : ℕ)

/-- The size class of a list of `n` keys, as in the table of section 2 of specs/moraine-two-layer.md. It is (8, 8) up to 256 keys and (10,
10) up to 1,024 keys. Above that it is (14, 12), which gives four shards of 2^12 slots. -/
def classOf (n : ℕ) : Class := if n ≤ 256 then ⟨8, 8⟩ else if n ≤ 1024 then ⟨10, 10⟩ else ⟨14, 12⟩

namespace Class
variable (s : Class)

/-- `shards` is the count of shards, 2^(lc - ln). `H` is the most keys of a shard: 2^ln - 64 when there are several
shards, and 2^ln otherwise. `H'` is the most signers of one inner proof, 2^ln - 64. -/
def shards : ℕ := 2 ^ (s.lc - s.ln)
@[inherit_doc shards]
def H : ℕ := if s.ln < s.lc then 2 ^ s.ln - 64 else 2 ^ s.ln
@[inherit_doc shards]
def H' : ℕ := 2 ^ s.ln - 64

/-- Index `i` lies in shard i / H at offset i mod H, and its place is 2^ln times its shard plus its offset. `keysIn n t`
is the key count of shard `t` for a list of `n` keys: min(H, n - H t), with truncated subtraction, so it is 0 past the
end of the list. `index t o` is the index H t + o. -/
def shard (i : ℕ) : ℕ := i / s.H
@[inherit_doc shard]
def offset (i : ℕ) : ℕ := i % s.H
@[inherit_doc shard]
def place (i : ℕ) : ℕ := 2 ^ s.ln * s.shard i + s.offset i
@[inherit_doc shard]
def keysIn (n t : ℕ) : ℕ := min s.H (n - s.H * t)
@[inherit_doc shard]
def index (t o : ℕ) : ℕ := s.H * t + o

/-- `Holds n` says that 7 ≤ ln ≤ lc and that n ≤ H times the count of shards. So an inner proof has room for at least 64
keys beside its 64 spare slots, and the shards hold all `n` keys. -/
def Holds (n : ℕ) : Prop := 7 ≤ s.ln ∧ s.ln ≤ s.lc ∧ n ≤ s.H * s.shards

/-- `reg S t` builds the key table of shard `t` from the whole list `S`, held as one shard. It has `keysIn S.nKeys t`
keys, and each offset `o` below that count holds the key and matrix of index `index t o`. Offsets from that count on
hold the absent key of `S` and the zero matrix. -/
def reg (S : Shard) (t : ℕ) : Shard where
  nKeys := s.keysIn S.nKeys t
  pk o := if o < s.keysIn S.nKeys t then S.pk (s.index t o) else S.absent
  absent := S.absent
  M o := if o < s.keysIn S.nKeys t then S.M (s.index t o) else 0

/-- `Fit L` says that `L` has at most `H'` indices, all in one shard. `part b t` counts the indices of `b` in shard `t`,
and the two entries of shard `t` are min(part, H') (flag false) and part - H' (flag true). `need b` sums ceil(part b t
/ H') over the shards. -/
def Fit (L : Finset ℕ) : Prop := #L ≤ s.H' ∧ ∃ t, ∀ i ∈ L, s.shard i = t
@[inherit_doc Fit]
def part (b : Finset ℕ) (t : ℕ) : ℕ := #{i ∈ b | s.shard i = t}
@[inherit_doc Fit]
def entry (b : Finset ℕ) (x : ℕ × Bool) : ℕ :=
  if x.2 then s.part b x.1 - s.H' else min (s.part b x.1) s.H'
@[inherit_doc Fit]
def need (b : Finset ℕ) : ℕ := ∑ t ∈ range s.shards, s.part b t ⌈/⌉ s.H'

/-- `named e` is the set of indices H t + o for the set offsets o of entry `e` in its shard t, and `msgList` lists by
rising offset the messages that the call gives these indices under the pair list number `e.r`. `Step4` is step 4 of
the verifier in section 9 of specs/moraine-two-layer.md, and `Step5` is the cover test of step 5 alone: for `.one` it asks that each
of the `k` entries name pair list 0, and it does not test the need. `pairs` holds all pairs of the pair lists for
`.each`, and for `.one M` it pairs `M` with each index that one of the `k` entries names. -/
def named (e : Entry) : Finset ℕ := e.bm.image (s.index e.t)
@[inherit_doc named]
def Step4 (n : ℕ) (e : Entry) : Prop :=
  0 < s.keysIn n e.t ∧ (∀ o ∈ e.bm, o < s.keysIn n e.t) ∧ e.bm.Nonempty ∧ #e.bm ≤ s.H'
@[inherit_doc named]
def Step5 (k : ℕ) (es : ℕ → Entry) : Call → Prop
  | .each pairLists => (∀ c < k, (es c).r < pairLists.length) ∧ ∀ r < pairLists.length,
      listed (pairLists.getD r []) = {c ∈ range k | (es c).r = r}.biUnion fun c => s.named (es c)
  | .one _ => ∀ c < k, (es c).r = 0
@[inherit_doc named]
def msgList (call : Call) (e : Entry) : List Bytes :=
  (e.bm.sort (· ≤ ·)).map fun o => call.message e.r (s.index e.t o)
@[inherit_doc named]
def pairs (k : ℕ) (es : ℕ → Entry) : Call → Set (ℕ × Bytes)
  | .each pairLists => {p | ∃ pairList ∈ pairLists, p ∈ pairList}
  | .one M => {p | (∃ c < k, p.1 ∈ s.named (es c)) ∧ p.2 = M}

/-- An entry's inner-proof statement on the message list `R` and the digest words `w`. `byOffset` sets the bitmap by shard
offsets, as the verifier reads it. `byIndex` sets it by list indices and gives index `j` the message of its offset.
Neither form reads rows of the key table. -/
def byOffset (e : Entry) (R : List Bytes) (w : ℕ → BitVec 64) : InnerStmt := ⟨0, e.bm, gives R e.bm, w⟩
@[inherit_doc byOffset]
def byIndex (e : Entry) (R : List Bytes) (w : ℕ → BitVec 64) : InnerStmt :=
  ⟨0, s.named e, fun j => gives R e.bm (s.offset j), w⟩

/-- A trapdoor `ce` on the whole list, read on shard `t`. Its marked index becomes that index's offset if it lies in shard
`t`, and none otherwise. It keeps `σ`, and its error at offset `o` is the error of index `index t o`. -/
def onShard (ce : Trapdoor) (t : ℕ) : Trapdoor :=
  ⟨ce.star.bind fun j => if s.shard j = t then some (s.offset j) else none, ce.σ,
    fun o => ce.E (s.index t o)⟩

end Class

/-- Every list of at most 16,128 keys satisfies `Holds` in its class, with ln ≤ 12 and at most four shards. A list of
16,129 keys does not. The pairs (H, H') for 1, 257 and 1,025 keys are (256, 192), (1024, 960) and (4032, 4032), as in
section 2 of specs/moraine-two-layer.md. -/
def ClassStmt : Prop :=
  (∀ n ≤ 16128, (classOf n).Holds n ∧ (classOf n).ln ≤ 12 ∧ (classOf n).shards ≤ 4) ∧
  ¬ (classOf 16129).Holds 16129 ∧
  [1, 257, 1025].map (fun n => ((classOf n).H, (classOf n).H')) =
    [(256, 192), (1024, 960), (4032, 4032)]

/-- Take a class that satisfies `Holds` for the key count of `S`. Then places rise strictly with indices, the places of
the list's indices lie below 2^lc, and 8 divides `H`. For a shard `t` and o < 2^ln, some index of the list has place
2^ln t + o exactly if `o` is below the shard's key count. That index is then `index t o`, and row `o` of the shard's
key table holds its key and matrix. -/
def IndicesStmt : Prop :=
  ∀ (s : Class) (S : Shard), s.Holds S.nKeys →
    (StrictMono s.place ∧ ∀ i < S.nKeys, s.place i < 2 ^ s.lc) ∧ 8 ∣ s.H ∧
    ∀ t, ∀ o < 2 ^ s.ln, ((∃ i < S.nKeys, s.place i = 2 ^ s.ln * t + o) ↔ o < s.keysIn S.nKeys t) ∧
      ∀ i < S.nKeys, s.place i = 2 ^ s.ln * t + o →
        i = s.index t o ∧ (s.reg S t).pk o = S.pk i ∧ (s.reg S t).M o = S.M i

/-- Take a class that satisfies `Holds n` and a set `b` of indices below `n`. The most indices of `b` that `k` fitting
sets can cover is exactly `largest k` of the values `entry b` over the shards and both flags. The `k` sets can cover
all of `b` exactly if `need b` ≤ k, and if `b` is also non-empty, `k` non-empty fitting sets can have union exactly
`b`. For such a class and valid pair lists, `k` entries that pass `Step4` and `Step5` exist exactly if the sum of
`need` over the pair lists is at most `k`. For n ≤ 16,128 and the class `classOf n`, any set of indices below `n` has
`need` at most 2 up to 1,024 keys and at most 4 above. -/
def CoverStmt : Prop :=
  (∀ (s : Class) (n k : ℕ) (b : Finset ℕ), s.Holds n → b ⊆ range n →
    IsGreatest {m | ∃ L : Fin k → Finset ℕ, (∀ c, s.Fit (L c)) ∧ m = #(b ∩ univ.biUnion L)}
      (largest k (range s.shards ×ˢ univ) (s.entry b)) ∧
    ((∃ L : Fin k → Finset ℕ, (∀ c, s.Fit (L c)) ∧ b ⊆ univ.biUnion L) ↔ s.need b ≤ k) ∧
    (b.Nonempty → s.need b ≤ k → ∃ L : Fin k → Finset ℕ,
      (∀ c, s.Fit (L c) ∧ (L c).Nonempty) ∧ univ.biUnion L = b)) ∧
  (∀ (s : Class) (n k : ℕ) (pairLists : List (List (ℕ × Bytes))), s.Holds n → (Call.each pairLists).Ok n →
    ((∃ es : ℕ → Entry, (∀ c < k, s.Step4 n (es c)) ∧ s.Step5 k es (.each pairLists)) ↔
      ∑ r ∈ range pairLists.length, s.need (listed (pairLists.getD r [])) ≤ k)) ∧
  ∀ n ≤ 16128, ∀ b ⊆ range n, (classOf n).need b ≤ if n ≤ 1024 then 2 else 4

/-- Take n ≤ 16,128, the class `classOf n`, a valid call, and `k` entries that pass `Step4` and `Step5`. Suppose the pair
(j, M) lies in `pairs`. Then there is one entry among the `k` whose statement by list indices sets `j` with the
message `M`, for all digest words. That statement sets at most 4,032 indices, and all of them lie below `n`. -/
def InnerProofStmt : Prop :=
  ∀ n ≤ 16128, ∀ (k : ℕ) (es : ℕ → Entry) (call : Call) (j : ℕ) (M : Bytes), let s := classOf n
    call.Ok n → (∀ c < k, s.Step4 n (es c)) → s.Step5 k es call → (j, M) ∈ s.pairs k es call →
    ∃ c < k, ∀ w, let y := s.byIndex (es c) (s.msgList call (es c)) w
      j ∈ y.bm ∧ y.msg j = M ∧ #y.bm ≤ 4032 ∧ ∀ i ∈ y.bm, i < n

/-- Take a class that satisfies `Holds` for the list `S` and an entry that passes step 4. Then the statement by list
indices and the statement by offsets have the same slots and messages at each set offset. A trapdoor is valid on the
list for the first exactly if its reading on the shard is valid on the shard's key table for the second. The same
equivalence holds for `Ok`, and both decoders return the same digits. -/
def RenameStmt : Prop :=
  ∀ (sh : Shape) (eA : Entries.Expand) (s : Class) (S : Shard) (e : Entry) (R : List Bytes)
    (w : ℕ → BitVec 64) (ce : Trapdoor), s.Holds S.nKeys → s.Step4 S.nKeys e →
    let x := Class.byOffset e R w
    let y := s.byIndex e R w
    let cx := s.onShard ce e.t
    (∀ o ∈ e.bm, y.slot sh (s.index e.t o) = x.slot sh o ∧ y.msg (s.index e.t o) = x.msg o) ∧
    (Valid sh S y.bm ce ↔ Valid sh (s.reg S e.t) x.bm cx) ∧
    (Ok sh eA S y ce ↔ Ok sh eA (s.reg S e.t) x cx) ∧ decode sh y ce = decode sh x cx

end Aggregate.Iop.Mod.Indices
