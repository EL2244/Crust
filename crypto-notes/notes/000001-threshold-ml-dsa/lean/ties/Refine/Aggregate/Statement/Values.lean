import Aggregate.Outer.Statement.Reader
import Refine.Aggregate.Statement.Codes
import Rust.AggregateVerify.Types.ApiNeed
import Rust.AggregateVerify.Types.Signers
open Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Refine.Aggregate aggregate_verify.api.message aggregate_verify.messages aggregate_verify.pair_list

/-! # Rust values, read as values of the model

Each reading is a function. The fact beside it is the invariant that the crate's constructors establish. -/

namespace Aggregate.Reader
open Aeneas Aeneas.Std Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate.Codes aggregate_verify
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call listed)
open aggregate_verify.api.need (Need)
open aggregate_verify.signers (Signers)

/-! ## Words and field elements -/

def _root_.Refine.Aggregate.wd (x : U64) : Word := x.bv.toFin
def _root_.Refine.Aggregate.byte (x : U8) : Fin 256 := ⟨x.val, by scalar_tac⟩
def _root_.Refine.Aggregate.wds (l : List U64) : List Word := l.map _root_.Refine.Aggregate.wd
def _root_.Refine.Aggregate.bytes (l : List U8) : List (Fin 256) := l.map byte
def _root_.Refine.Aggregate.bvs (l : List U64) : List W := l.map (·.bv)
def _root_.Refine.Aggregate.nats (l : List Usize) : List ℕ := l.map (·.val)
/-- An array of words as a function, and the first words of a hash value as an array. -/
def _root_.Refine.Aggregate.fn {n : Usize} {k : ℕ} (a : Array U64 n) : Fin k → Word := fun j => _root_.Refine.Aggregate.wd a.val[j.val]!
def _root_.Refine.Aggregate.unwd (w : Word) : U64 := ⟨.ofFin w⟩
def _root_.Refine.Aggregate.arr (n : Usize) (u : Val) : Array U64 n :=
  .from (List.ofFn fun j : Fin n.val => unwd (if h : j.val < 110 then u ⟨j, h⟩ else 0)) List.length_ofFn
/-- Four limbs, low first, as an element of the field with 2^256 elements. -/
noncomputable def _root_.Refine.Aggregate.toE4 (z : Array U64 4#usize) : E4 :=
  of4 z.val[0]!.val z.val[1]!.val z.val[2]!.val z.val[3]!.val

/-! ## Messages -/

/-- M' is the first len bytes. -/
def _root_.Refine.Aggregate.msgOf (m : Message) : List (Fin 256) := bytes (m.mprime.val.take m.len.val)
/-- M' has at most 207 bytes, zeros follow it, and the words are those that the circuit reads. -/
structure _root_.Refine.Aggregate.MessageOk (m : Message) : Prop where
  len : m.len.val ≤ 207
  zeros : ∀ b ∈ m.mprime.val.drop m.len.val, b = 0#u8
  words : bvs m.words.val = selWords (_root_.Refine.Aggregate.msgOf m)

/-- The fields of a list of messages, as numbers. -/
def _root_.Refine.Aggregate.packedOf (l : MessageList) : PackedList :=
  ⟨l.count.val, bvs l.code.val, nats l.starts.val, l.most.val, l.mixed⟩
/-- The message whose run starts at place s of a code. -/
def _root_.Refine.Aggregate.runOf (code : List W) (s : ℕ) : List (Fin 256) :=
  (List.range (code.getD s 0 >>> 16).toNat).map fun p =>
    Fin.ofNat 256 ((code.getD (s + 1 + p / 8) 0).toNat / 256 ^ (p % 8))
/-- The messages of a list. -/
def _root_.Refine.Aggregate.messagesOf (l : MessageList) : MsgList :=
  (List.range l.count.val).map fun i => runOf (packedOf l).code ((packedOf l).starts.getD i 0)
def _root_.Refine.Aggregate.MessageListOk (l : MessageList) : Prop := (packedOf l).Ok (messagesOf l)

/-- The indices of a pair list, and its pairs of an index and a message. -/
def _root_.Refine.Aggregate.indicesIn (s : PairList) : List ℕ := s.val.indices.val.map (·.val)
def _root_.Refine.Aggregate.pairsOf (s : PairList) : List (ℕ × List (Fin 256)) := (indicesIn s).zip (messagesOf s.val.messages)
/-- Each index has a message, and the indices are not empty, rise strictly and lie under 16,320. -/
structure _root_.Refine.Aggregate.PairListOk (s : PairList) : Prop where
  listed : MessageListOk s.val.messages
  count : s.val.messages.count.val = (indicesIn s).length
  some : indicesIn s ≠ []
  rising : (indicesIn s).Pairwise (· < ·)
  under : ∀ x ∈ indicesIn s, x < 16320

/-- The items that at most n calls of next give, up to the first none, each with the message that as_ref gives. -/
inductive _root_.Refine.Aggregate.Hands {M I : Type} (ar : core.convert.AsRef M Message)
    (it : core.iter.traits.iterator.Iterator I (U32 × M)) : ℕ → I → List (U32 × Message) → Prop
  | stop (p) : Hands ar it 0 p []
  | ended {n p p'} : it.next p = .ok (none, p') → Hands ar it (n + 1) p []
  | item {n p p' s m f l} : it.next p = .ok (some (s, m), p') → ar.as_ref m = .ok f → Hands ar it n p' l →
      Hands ar it (n + 1) p ((s, f) :: l)

/-! ## Results -/

/-- The weight w of the total t meets the need. MoreThan(a, b) asks for a < b and for more than a / b of the total. -/
def _root_.Refine.Aggregate.Met : Need → (w t : ℕ) → Prop
  | .MoreThan a b, w, t => a.val < b.val ∧ t * a.val < w * b.val
  | .AtLeast x, w, _ => x.val.val ≤ w

/-- What a result shows: pairs of an index and a message, a weight and a total. -/
structure _root_.Refine.Aggregate.Shown where
  pairs : List (ℕ × Bytes)
  (weight total : ℕ)
/-- The set bits of a list of words, rising. -/
def _root_.Refine.Aggregate.setBitsOf (ws : List U64) : List ℕ :=
  (List.range (64 * ws.length)).filter fun i => ws[i / 64]!.val.testBit (i % 64)
def _root_.Refine.Aggregate.shownOf (r : Signers) : Shown :=
  ⟨match r.signed with
    | .One m => (setBitsOf r.bits.val).map (·, _root_.Refine.Aggregate.msgOf m)
    | .Pairs s => (setBitsOf r.bits.val).zip (messagesOf s.val.messages), r.weight.val, r.total.val⟩
/-- What the accessors of a result need. -/
def _root_.Refine.Aggregate.Readable (r : Signers) : Prop :=
  r.bits.length ≤ 256 ∧ match r.signed with
    | .One m => MessageOk m
    | .Pairs s => MessageListOk s.val.messages ∧ (setBitsOf r.bits.val).length = s.val.messages.count.val

/-- The words of a commitment's bytes. -/
def _root_.Refine.Aggregate.headerOf (b : Slice U8) : Words Nw := cut (wordsOf (bytes b.val))

namespace Mod
open Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.Mod.Indices (classOf)

/-- The value holds the words com, which pass the tests of open, and its identifier is their hash under g. -/
def _root_.Refine.Aggregate.HeaderIs (g : Cell Srt → Val) (c : header.Header) (com : Words Nw) : Prop :=
  Opens com ∧ c.version = .Module ∧ wds c.words.val = com.1 ∧ c.n.val = listSize com ∧
    ⟨c.lc.val, c.ln.val⟩ = classOf (listSize com) ∧ c.total.val = totalOf com ∧ fn c.id = cv (g (.keys com))

/-- The entries that the model reads from an aggregate. -/
def _root_.Refine.Aggregate.entries (o : Mod.Scheme.Given Nw) (c : ℕ) : Entry :=
  entryOf ((o.bytes.drop (1 + c * entryLen (listSize o.com))).take (entryLen (listSize o.com)))
/-- The pairs that the model holds as signed. -/
noncomputable def _root_.Refine.Aggregate.pairList (s : Shape) (k : ℕ) (es : ℕ → Entry) : Call → List (ℕ × Bytes)
  | .each lists => lists.flatten
  | .one M => (((range k).biUnion fun c => s.named (es c)).sort (· ≤ ·)).map fun j => (j, M)
/-- The results of a check that accepts: one for each pair list, or one for the message. A weight adds each index once. -/
noncomputable def _root_.Refine.Aggregate.results (o : Mod.Scheme.Given Nw) : List Shown :=
  let b : Cls := o.bytes.headD 0
  (match o.call with
    | .each lists => lists
    | .one _ => [_root_.Refine.Aggregate.pairList (shape b) (innerCount b) (entries o) o.call]).map fun l =>
    ⟨l, ∑ j ∈ listed l, weightOf o.com j, totalOf o.com⟩

end Mod
end Aggregate.Reader
