import Aggregate.Outer.Statement.KeyLists
import Aggregate.Outer.Statement.Transcript
/-! # The verifier of aggregates as a parser

This module defines the verifier of aggregates of section 9 of specs/moraine-two-layer.md, for the ring digest form, as a program that
calls the outer hash. `wordsOf`, `unitOf`, `weightOf`, `totalOf` and `entryOf` read words, weights and entries, and
`Opens` states the tests of Open on a header given as words, beside the identifier. `entryLen`, `maxWords` and
`maxLen` fix the lengths. `parse` checks the identifier, the header, the lengths, the entries and the accumulator, and
runs the outer verifier, but it tests neither the need nor the form of a message. `RingForm.Outer.core` places this program in the security game through
`Outer.prog`. -/

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists

/-- This function cuts a byte string into runs of eight bytes. It reads each run as a little-endian 64-bit word. -/
def wordsOf (b : Bytes) : List Word := (MessageClaim.chunks8 b).map BitVec.toFin

/-- This predicate holds when bit 8 of word 0 of the header `com` is set. That bit says that every weight is 1 and that
the header leaves the weights out. -/
def unitOf (com : Words Nw) : Prop := (com.at 0).val / 2 ^ 8 % 2 = 1
/-- This function gives the weight of the key at index `j` of the header `com`. The weight is 1 when `unitOf com` holds,
and otherwise it is word `15 + j` of the header. -/
noncomputable def weightOf (com : Words Nw) (j : ℕ) : ℕ := if unitOf com then 1 else (com.at (15 + j)).val
/-- This function gives the total weight of the key list. It sums `weightOf com j` over every index `j` below the key
count `listSize com`. -/
noncomputable def totalOf (com : Words Nw) : ℕ := ∑ j ∈ range (listSize com), weightOf com j

/-- The header `com` passes the tests of steps 2 and 4 of `Open` (section 5 of specs/moraine-two-layer.md) for the ring digest form. The
low byte of word 0 is the form's version byte, bits 9 to 31 of that word are zero, the count `n` of keys lies from 1
to 16,320, and the header has 15 words if `unitOf com` holds and 15 + `n` words otherwise. No weight is zero, some
weight differs from 1 unless `unitOf com` holds, and the total weight is below 2^64. -/
def Opens (com : Words Nw) : Prop :=
  let n := listSize com
  (com.at 0).val % 2 ^ 8 = 0x77 ∧ (com.at 0).val % 2 ^ 32 < 2 ^ 9 ∧ 1 ≤ n ∧ n ≤ 16320 ∧
    com.1.length = (15 + if unitOf com then 0 else n) ∧ (∀ j < n, weightOf com j ≠ 0) ∧
    (¬ unitOf com → ∃ j < n, weightOf com j ≠ 1) ∧ totalOf com < 2 ^ 64

/-- This function reads an entry from its bytes. The first byte, or 0 if there is none, gives the shard as its value mod
16 and the number of the pair list as its value div 16. The remaining bytes are the bitmap, and the entry's offsets
are each `o` below 8 times the bitmap's length such that bit `o` mod 8 of bitmap byte `o` div 8 is set. -/
def entryOf (b : Bytes) : Entry :=
  ⟨(b.headD 0).val % 16, (b.headD 0).val / 16,
    {o ∈ range (8 * b.tail.length) | (b.tail.getD (o / 8) 0).val.testBit (o % 8)}⟩

/-- This function gives the length in bytes of one entry of an aggregate for a list of `n` keys. It counts one byte for
the shard and the pair list, then a bitmap of ceil(min(H, n) / 8) bytes. Here H is the count of keys that a shard
holds in the size class of `n`. -/
def entryLen (n : ℕ) : ℕ := 1 + (min (classOf n).H n + 7) / 8

/-- Each pair holds a system byte of the ring digest form and the most words that its outer proof takes. The counts leave
out the accumulator, so each is the value in the table of section 1 of specs/two-layer-variants.md less 172, or less
180 at nu = 12. -/
def maxWords : List (ℕ × ℕ) := [(17, 7333), (19, 8267), (21, 9034), (23, 9768), (113, 7463), (115, 8451),
  (117, 9316), (119, 10092), (25, 7727), (27, 8315), (121, 9414), (123, 10250)]

variable (F : Fixed Nw)

/-- This function gives the longest length in bytes of an aggregate for a list of `n` keys, as the maximum over the
systems of the size class of `n`, or 0 if there is none. A system with k inner proofs counts one system byte, k
entries of `entryLen n` bytes, and 8 bytes for each of the accumulator's 4 (`cz (classOf n)` + 24) words and each
proof word of `maxWords`. A system byte that `maxWords` does not list counts no proof words. -/
noncomputable def maxLen (n : ℕ) : ℕ :=
  (((each F).table.filter fun x => (⟨x.2.1, x.2.2.1⟩ : Shape) = classOf n).map fun x => 1 + x.2.2.2 * entryLen n +
    8 * (4 * (cz (classOf n) + 24) + (maxWords.lookup x.1).getD 0)).foldr max 0

/-- The parser hashes the header `o.com`, and returns `none` unless the hash agrees with `id` under `cv`, `Opens` holds,
the system byte serves the count of keys, the lengths fit, the entries pass `X.steps`, the accumulator passes
`AccTrue` and `kindOf b` is defined. Here `acc` lists all words after the entries, and the outer verifier runs on the
statement `st` and the words after the first 4 (`cz s` + 24), which the accumulator takes. If that run accepts and
`t.link.past` gives a chain of rounds, the result holds the entries, `acc` and a record of the chain, the header and
the opened rows and nodes. -/
noncomputable def parse (id : Val) (o : Given (each F)) :
    Calls (Option ((each F).Part × (ℕ → Word) × Run Srt)) := .call (.keys o.com) fun u =>
  let X := each F
  let n := listSize o.com
  let s := classOf n
  let b : Cls := o.bytes.headD 0
  let es : ℕ → Entry := fun c => entryOf ((o.bytes.drop (1 + c * entryLen n)).take (entryLen n))
  let tail := o.bytes.drop (1 + X.k b * entryLen n)
  let acc := pt (wordsOf tail)
  let nm := X.names s o.call es
  let st := stmtFor F X o.com b nm acc
  if cv u = cv id ∧ Opens o.com ∧ X.Serves b n ∧ 1 + X.k b * entryLen n ≤ o.bytes.length ∧
      o.bytes.length ≤ maxLen F n ∧ 8 ∣ tail.length ∧ 32 * (cz s + 24) ≤ tail.length ∧
      X.steps s n (X.k b) o.call es ∧ AccTrue F b st (X.mt s (X.k b) nm) then
    (kindOf b).elim (.ret none) fun kd =>
      (outerCheck b (sysOf F b st) kd (pinOf b).cols (List.ofFn (cv u)) st ((wordsOf tail).drop (4 * (cz s + 24)))).bind
        fun r => .ret (r.bind fun t => t.link.past.map fun ch => (es, acc, ⟨ch, cut [], o.com, t.rows, t.nodes⟩))
  else .ret none

end Aggregate.Reader
