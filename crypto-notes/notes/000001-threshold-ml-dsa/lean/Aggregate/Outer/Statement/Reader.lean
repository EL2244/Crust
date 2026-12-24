import Aggregate.Outer.Statement.Bytes
import Aggregate.Outer.Statement.Scheme
/-! # The aggregate verifier as a parser

This module states the verifier of aggregates, together with the opening of the header, as a parser that returns the
entries, the words after them and the record of the outer verifier's run, or `none`. It defines the header tests of
Open, the length of an entry, the longest aggregate of a size class and steps 1, 4 and 5 of the aggregate verifier.
The parser covers every refusal of Open, VerifyEach and Verify except four: header bytes that are not whole words, a message in neither form of section 4 of specs/moraine-two-layer.md, a
system byte for which the verifier holds no constraint system, and a need that is malformed or not met. Only the
verdict matters, so the order of the tests does not follow section 9 of specs/moraine-two-layer.md. -/
open Aggregate.Iop.KeyLists

namespace Aggregate.Reader.Mod
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call)
open Aggregate.Iop.KeyLists (Short207)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

/-- A size class of key lists. The class fixes nu, the keys in a shard and the most signers in an inner proof. -/
abbrev Shape : Type := Mod.Indices.Class

/-- The tests of Open on the header words `com`, other than the test of the identifier. Word 0 has the scheme's version
byte as its low byte and no set bit from 9 to 31, the count N of keys lies from 1 to 16128, and `com` has 15 words,
plus N unless `unitOf com` holds. Each weight is nonzero, listed weights are not all 1, and the total weight is below
2^64. -/
def Opens (com : Words Nw) : Prop :=
  let n := listSize com
  (com.at 0).val % 2 ^ 8 = 0x7d ∧ (com.at 0).val % 2 ^ 32 < 2 ^ 9 ∧ 1 ≤ n ∧ n ≤ 16128 ∧
    com.1.length = (15 + if unitOf com then 0 else n) ∧ (∀ j < n, weightOf com j ≠ 0) ∧
    (¬ unitOf com → ∃ j < n, weightOf com j ≠ 1) ∧ totalOf com < 2 ^ 64

/-- The byte length of an entry for a list of `n` keys. It is one byte for the shard and the pair list, plus a bitmap of
ceil(min(H, n) / 8) bytes. -/
def entryLen (n : ℕ) : ℕ := 1 + (min (classOf n).H n + 7) / 8

/-- The largest number of outer proof words for each system byte, not counting the accumulator words. -/
def maxWords : List (ℕ × ℕ) := [(16, 7379), (18, 8331), (20, 9118), (22, 9860), (24, 7505), (26, 8511),
  (28, 9368), (30, 10152), (48, 7771), (50, 8369), (52, 9492), (54, 10340)]

/-- The longest aggregate, in bytes, for a list of `n` keys. It is the maximum over the systems of the size class of `n`.
Each system contributes one system byte, its k entries, and 8 bytes for each accumulator word and each of its most
proof words. -/
noncomputable def maxLen (n : ℕ) : ℕ :=
  ((table.filter fun x => (⟨x.2.1, x.2.2.1⟩ : Shape) = classOf n).map fun x => 1 + x.2.2.2 * entryLen n +
    8 * (4 * (Mod.Scheme.cz (.ofNat _ x.1) + 24) + (maxWords.lookup x.1).getD 0)).foldr max 0

/-- Steps 1, 4 and 5 of the aggregate verifier, for size class `s`, `n` keys and `k` entries `es`. The call must be well
formed for `n` keys by `Call.Ok`, and every message must have at most 207 bytes; the form of a message and the need are not tested. Each of the first `k` entries must pass the bitmap
tests of step 4, and the entries and the call must pass the cover test of step 5. -/
def Steps (s : Shape) (n k : ℕ) (call : Call) (es : ℕ → Entry) : Prop :=
  call.Ok n ∧ Short207 call ∧ (∀ c < k, s.Step4 n (es c)) ∧ s.Step5 k es call

/-- Pairs each entry with the message list that size class `s` takes for it from the call, as in step 7 of the aggregate
verifier. -/
noncomputable def names (s : Shape) (call : Call) (es : ℕ → Entry) : Names := fun c => (es c, s.msgList call (es c))

variable (F : Mod.Scheme.Fixed Nw)

/-- The parser hashes the header, then reads the system byte `b`, the entries and the words after them, of which the first
4 (`cz b` + 24) are the free words of the accumulator. It runs the outer verifier on the remaining words if the hash
matches `id`, all other tests pass (among them Tab(A) + Msg(A) = v) and `kindOf own b` is not `none`. It returns the
entries, `acc` (read from all words after the entries) and the record of the run if that verifier accepts and
`t.link.past` is not `none`, and it returns `none` in every other case. -/
noncomputable def parse (id : Val) (o : Mod.Scheme.Given Nw) :
    Calls (Option ((ℕ → Entry) × (ℕ → Word) × Run Srt)) := .call (.keys o.com) fun u =>
  let n := listSize o.com
  let s := classOf n
  let b : Cls := o.bytes.headD 0
  let es : ℕ → Entry := fun c => entryOf ((o.bytes.drop (1 + c * entryLen n)).take (entryLen n))
  let tail := o.bytes.drop (1 + innerCount b * entryLen n)
  let acc := pt (wordsOf tail)
  let nm := names s o.call es
  let st := Mod.Scheme.statement F o.com b nm acc
  if cv u = cv id ∧ Opens o.com ∧ Serves b n ∧ 1 + innerCount b * entryLen n ≤ o.bytes.length ∧
      o.bytes.length ≤ maxLen n ∧ 8 ∣ tail.length ∧ 32 * (Mod.Scheme.cz b + 24) ≤ tail.length ∧
      Steps s n (innerCount b) o.call es ∧ Mod.Scheme.AccTrue F b st nm then
    (kindOf own b).elim (.ret none) fun kd =>
      (outerCheck b (Mod.Scheme.sysOf F b st) kd (pinOf own b).cols (List.ofFn (cv u)) st ((wordsOf tail).drop (4 * (Mod.Scheme.cz b + 24)))).bind
        fun r => .ret (r.bind fun t => t.link.past.map fun ch => (es, acc, ⟨ch, cut [], o.com, t.rows, t.nodes⟩))
  else .ret none

end Aggregate.Reader.Mod
