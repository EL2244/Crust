import Refine.MoulinCore.Statement.Readings.Fields
import Refine.MoulinCore.Statement.Readings.Streams
import Refine.MoulinCore.Statement.Standard
open Moulin.Proof MoulinMajority
/-! # Claims on streams, uniform draws and discrete Gaussians -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_core Refine.Moulin
open Refine.Moulin.Draw (chainOf weightsOf gaOf)
open moulin_core.hash (labelled)

/-- A candidate of a draw mod m has 3 or 6 bytes. -/
def Tries (m : ℕ) : Prop := (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6

/-- The first six fields and unread restate the models of the calls that open a stream, whose code stands under
Keccak.Streams. A stream gives its bytes in order, and hash_long hashes four lanes of SHAKE256 and the rest. -/
structure Reads (X : moulin_core.Ext) : Prop where
  g : ∀ l p, hash.g l p ⦃ s => Unread s (X.g (labelled l) (encoded (parts p.val))) ⦄
  under : ∀ k l p, hash.g_under k l p ⦃ s => Unread s (X.g (labelled l) (encoded (bytes k.val :: parts p.val))) ⦄
  prf : ∀ k l p, hash.prf k l p ⦃ s => Unread s (X.prf (bytes k.val) (labelled l) (encoded (parts p.val))) ⦄
  prfOwned : ∀ k l p, hash.prf_owned k l p ⦃ s => Unread s (X.prf (bytes k.val) (labelled l) (encoded (owned p.val))) ⦄
  seeded : ∀ new hedge calls, hash.seeded new hedge calls ⦃ s =>
    Unread s (X.g (text "moulin-core/seed") (encoded [bytes new.val, bytes hedge.val, Rust.le 8 calls.val])) ⦄
  shake : ∀ p, hash.shake 136#usize p ⦃ s => StreamIs s (X.shake256 (parts p.val).flatten) ⦄ ∧
    hash.shake 168#usize p ⦃ s => StreamIs s (X.shake128 (parts p.val).flatten) ⦄
  four : ∀ (v : Array hash.Stream 4#usize) (t : ℕ → Xof), (∀ l (h : l < v.val.length), Unread v.val[l] (t l)) →
    hash.Four.new v ⦃ f => ∀ l < 4, f.lanes l = t l ⦄
  fewer : ∀ (v : alloc.vec.Vec hash.Stream) (t : ℕ → Xof), v.val.length ≤ 4 → (∀ l (h : l < v.val.length), Unread v.val[l] (t l)) →
    hash.Four.of v ⦃ f => ∀ l < 4, f.lanes l = if l < v.val.length then t l else X.shake256 [] ⦄
  /-- The bodies of the second translation read a formed stream in the same way. -/
  bodies : ∀ s t, Keccak.Formed s → StreamIs (Keccak.read s) t →
    (∀ out, moulin_core_hash.hash.Stream.fill s out ⦃ r => bytes r.2.val = t.first out.val.length ∧
      Keccak.Formed r.1 ∧ StreamIs (Keccak.read r.1) (t.past out.val.length) ⦄) ∧
    ∀ N, moulin_core_hash.hash.Stream.bytes N s ⦃ r => bytes r.1.val = t.first N.val ∧
      Keccak.Formed r.2 ∧ StreamIs (Keccak.read r.2) (t.past N.val) ⦄
  unread : ∀ s t, Unread s t → StreamIs s t
  fill : ∀ s t out, StreamIs s t → hash.Stream.fill s out ⦃ r =>
    bytes r.2.val = t.first out.val.length ∧ StreamIs r.1 (t.past out.val.length) ⦄
  bytes : ∀ N s t, StreamIs s t → hash.Stream.bytes N s ⦃ r => bytes r.1.val = t.first N.val ∧ StreamIs r.2 (t.past N.val) ⦄
  long : ∀ l y, hash.hash_long l y = ok (arr 64#usize (X.hash (encoded (labelled l :: X.longParts (Rust.bytes y.val)))))

/-- draw gives the first candidate below the modulus among 1,026, and else the modulus. value gives the first candidate
below the prime. draws_into adds or takes away the values that each of up to four streams keeps among its first
max(2 count, 2^22) + 1,024 candidates, and 0 for those that it lacks. -/
structure Draws (X : moulin_core.Ext) : Prop where
  draw : ∀ (N : Usize) s t (m : U64) (bits : U32), StreamIs s t → N.val ≤ 8 → 1 ≤ bits.val → bits.val ≤ 64 →
    hash.Stream.draw N s m bits ⦃ r => if e : ∃ i < 1026, t.word bits.val N.val i < m.val then
      r.1.val = t.word bits.val N.val (Nat.find e) ∧ StreamIs r.2 (t.past (N.val * (Nat.find e + 1)))
      else r.1 = m ∧ StreamIs r.2 (t.past (N.val * 1026)) ⦄
  value : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) s t, Tries m → StreamIs s t →
    ∀ e : ∃ i, t.word (m.log2 + 1) ((m.log2 + 8) / 8) i < m, Nat.find e < Usize.max → hash.Stream.value I s ⦃ r =>
      L.good r.1 ∧ L.val r.1 = (t.word (m.log2 + 1) ((m.log2 + 8) / 8) (Nat.find e) : ZMod m) ∧
        StreamIs r.2 (t.past ((m.log2 + 8) / 8 * (Nat.find e + 1))) ⦄
  into : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) (streams : alloc.vec.Vec hash.Stream) (count : Usize) (into : Slice F)
    (starts : Slice Usize) (adds : Slice Bool) (t : ℕ → Xof), Tries m → streams.val.length ≤ 4 →
    4 * count.val + 1024 ≤ Usize.max → (∀ l (h : l < streams.val.length), Unread streams.val[l] (t l)) →
    (∀ x ∈ into.val, L.good x) → streams.val.length ≤ starts.val.length → streams.val.length ≤ adds.val.length →
    (∀ l < streams.val.length, starts.val[l]!.val + count.val ≤ into.val.length) →
    hash.draws_into I streams count into starts adds ⦃ r => r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧
      ∀ i < into.val.length, (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 +
        addedAt streams.val.length (fun _ => count.val) (starts.val[·]!.val) (adds.val[·]!)
          (fun l k => ((t l).drawn m count.val k : ZMod m)) i ⦄

/-- sample gives weighted sums of draws from the table of the base Gaussian, on four unread streams. honest_majority_share
gives the widths of one of f + 1 shares of each dither of the small set, whose sums fit 62 bits, and the wide mask has
thirteen levels. -/
structure Gaussians (X : moulin_core.Ext) : Prop where
  sample : ∀ (streams : Array hash.Stream 4#usize) law (count : Usize) (t : ℕ → Xof),
    (∀ j (h : j < streams.val.length), Unread streams.val[j] (t j)) → law.draws.val ≤ 20 → (weightsOf law).sum * 155 < 2 ^ 62 →
    count.val ≤ 2 ^ 27 →
    gauss.sample streams law count ⦃ v =>
      ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (gaOf t (weightsOf law)) ⦄
  narrowed : ∀ whole (f : Usize), 1 ≤ f.val → f.val ≤ 63 → ∀ d ∈ [Class.c32.row.d1, Class.c32.row.d2], chainOf whole = d →
    gauss.widths.honest_majority_share whole f ⦃ law => chainOf law = narrowChain f.val d ∧
      law.draws.val ≤ 20 ∧ (weightsOf law).sum * 155 < 2 ^ 62 ⦄
  wide : gauss.widths.WIDE_MASK ⦃ law => chainOf law = (13, 0) ⦄
end Refine.MoulinCore
