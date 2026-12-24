import Refine.MoulinCore.Statement.Readings.Codes
/-! # Claims on encodings of parts and on packed values -/
noncomputable section
namespace Refine.MoulinCore
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_core Refine.Moulin Refine.Moulin.Code Refine.Moulin.Bits

/-- The calls write encode_string on each part, and the decoders find the parts whose encoding the bytes are, if such parts
exist, and else none. -/
structure Encodings : Prop where
  plain : ∀ p, ShortParts (parts p.val) → roomOf (parts p.val) ≤ Usize.max →
    hash.encode p ⦃ r => bytes (alloc.vec.Vec.val r) = encoded (parts p.val) ⦄
  vectors : ∀ p, ShortParts (owned p.val) → roomOf (owned p.val) ≤ Usize.max →
    hash.encode_owned p ⦃ r => bytes (alloc.vec.Vec.val r) = encoded (owned p.val) ⦄
  most : ∀ b most, hash.spans_most b most ⦃ r => Decodes (·.length ≤ most.val) (bytes b.val) r ⦄
  count : ∀ b count, hash.spans b count ⦃ r => Decodes (·.length = count.val) (bytes b.val) r ⦄
  lengths : ∀ b (l : Slice Usize), (∀ n ∈ nats l.val, n < 2 ^ 61) → total (nats l.val) ≤ Usize.max →
    hash.spans_as b l ⦃ r => Decodes (·.map List.length = nats l.val) (bytes b.val) r ⦄
  part : ∀ a b s, SpanIs (bytes b.val) a s → hash.Span.of a b ⦃ r => bytes r.val = s ⦄
  digest : ∀ s, hash.digest s ⦃ r => r.elim (s.val.length ≠ 64) fun a => a.val = s.val ⦄

/-- Values are written with b bits each, lowest bit first, and read back so. fits accepts the bytes that have the lengths
of the vectors, zeros in the unused bits, and values below their moduli. -/
structure Packing : Prop where
  write : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) b, I.BITS = ok b → ∀ x : Slice F, (∀ a ∈ x.val, L.good a) →
    x.val.length * b.val ≤ Usize.max → pack.write_values I x ⦃ r => bytes r.val = wrote b.val (residues L x.val) ⦄
  append : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) (v : pack.Vector) out (x : Slice F), (∀ a ∈ x.val, L.good a) →
    v.bits.val ≤ 64 → x.val.length = v.count.val → (∀ y ∈ residues L x.val, y < 2 ^ v.bits.val) →
    v.count.val * v.bits.val ≤ Usize.max → out.val.length + lenOf v ≤ Usize.max →
    pack.Vector.write_values I v out x ⦃ r => bytes r.val = bytes out.val ++ wrote v.bits.val (residues L x.val) ⦄
  read : ∀ {F} {I : field.Scalar F} {m} (L : Laws I m) b, I.BITS = ok b → 0 < b.val → ∀ y : Slice U8,
    8 * y.val.length + 64 ≤ Usize.max →
    pack.read_values I y ⦃ r => (∀ a ∈ r.val, L.good a) ∧
      r.val.map L.val = (taken b.val (8 * y.val.length / b.val) (bytes y.val)).map Nat.cast ⦄ ∧
    ∀ out, out.val.length + 8 * y.val.length / b.val ≤ Usize.max → pack.read_into I y out ⦃ r => ∃ l, r.val = out.val ++ l ∧
      (∀ a ∈ l, L.good a) ∧ l.map L.val = (taken b.val (8 * y.val.length / b.val) (bytes y.val)).map Nat.cast ⦄
  forms : ∀ n : Usize, pack.Vector.values n = ok ⟨n, 44#u32, 16476570255361#u64⟩ ∧
    pack.Vector.values_q n = ok ⟨n, 23#u32, 8380417#u64⟩ ∧ pack.Vector.bytes n = ok ⟨n, 8#u32, 0#u64⟩ ∧
    ∀ {F} (I : field.Scalar F) b m, I.BITS = ok b → I.MODULUS = ok m → pack.Vector.of I n = ok ⟨n, b, m⟩
  len : ∀ l : Slice pack.Vector, (∀ v ∈ l.val, v.count.val * v.bits.val ≤ Usize.max) → lenAll l.val ≤ Usize.max →
    pack.len l ⦃ r => r.val = lenAll l.val ⦄
  fits : ∀ (l : Slice pack.Vector) b, (∀ v ∈ l.val, Sane v) → lenAll l.val ≤ Usize.max →
    pack.fits l b ⦃ r => r = true ↔ FitsAll l.val (bytes b.val) ⦄
end Refine.MoulinCore
