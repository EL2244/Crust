import Refine.Pingo.Statement.Values
/-! # Messages as bytes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open wire

/-- The reader has the bytes s left. -/
def Left (r : Reader) (s : Bytes) : Prop := r.at.val ≤ r.b.length ∧ s = (bytes r.b.val).drop r.at.val
/-- A read of n bytes that the test keep reads as a value. It moves past them if they are there, and else not at all. -/
def Read {α β : Type} (R : α → β → Prop) (n : ℕ) (keep : Bytes → Option β) (r : Reader) (s : Bytes)
    (x : core.result.Result α Abort) (r' : Reader) : Prop := r'.b = r.b ∧
  if n ≤ s.length then Res R x (formed (keep (s.take n))) ∧ Left r' (s.drop n) else x = .Err .Malformed ∧ r' = r

/-- Each call of the reader takes its bytes or refuses. A score lies below 2^13 and an element below the prime. -/
def Reads : Prop := (∀ b, Reader.new b ⦃ r => r.b = b ∧ Left r (bytes b.val) ⦄) ∧ ∀ r s, Left r s →
  (∀ n, Reader.take r n ⦃ x r' => Read (fun a b => bytes a.val = b) n.val some r s x r' ⦄) ∧
  (∀ N, Reader.array N r ⦃ x r' => Read (fun a b => bytes a.val = b) N.val some r s x r' ⦄) ∧
  Reader.number r ⦃ x r' => Read (fun a b => a.val = b) 2 (some ∘ number) r s x r' ⦄ ∧
  Reader.score r ⦃ x r' => Read (fun a b => a.val = b) 2 (fun b => if number b < 2 ^ 13 then some (number b) else none) r s x r' ⦄ ∧
  Reader.field r ⦃ x r' => Read Is 32 getF r s x r' ⦄ ∧
  Reader.done r ⦃ x => x = if s = [] then .Ok () else .Err .Malformed ⦄

/-- pack appends values of one width, and unpack reads any bytes as such values or refuses them. -/
def Packs : Prop := Words64 → ∀ w : U32, 1 ≤ w.val → w.val ≤ 32 →
  (∀ (x : Slice U32) out, (∀ v ∈ x.val, v.val < 2 ^ w.val) → out.length + 4 * x.length < 2 ^ 62 →
    pack x w out ⦃ r => bytes r.val = bytes out.val ++ putBits (.replicate x.length w.val) (nats x.val) ⦄) ∧
  ∀ (b : Slice U8) (n : Usize), n.val < 2 ^ 56 →
    unpack b w n ⦃ r => Res (fun a y => nats a.val = y) r (formed (getBits (.replicate n.val w.val) (bytes b.val))) ⦄

/-- For widths from 1 to 120 bits, masked_fit is the model's test of length, pack_masked appends values that pass it, and
unpack_masked reads any bytes as such values or refuses them. -/
def PacksMasked : Prop := Words64 → ∀ (m : Slice U8) (e : U32), m.length < 2 ^ 32 → (∀ n ∈ widths m.val e, 1 ≤ n ∧ n ≤ 120) →
  let Fit (v : List ℤ) := ∀ i < m.length, Relation.Fits (widths m.val e)[i]! v[i]!
  masked_len m e ⦃ r => r.val = ((widths m.val e).sum + 7) / 8 ⦄ ∧
  (∀ v : Slice I128, v.length = m.length → masked_fit v m e ⦃ r => (r = true ↔ Fit (ints v.val)) ⦄ ∧
    ∀ out, Fit (ints v.val) → out.length < 2 ^ 62 →
      pack_masked v m e out ⦃ r => bytes r.val = bytes out.val ++ putSigned (widths m.val e) (ints v.val) ⦄) ∧
  ∀ b, unpack_masked b m e ⦃ r => Res (fun a y => ints a.val = y) r (formed (getSigned (widths m.val e) (bytes b.val))) ⦄

/-- What is read fits and has one form, and what fits is read back. -/
def OneForm : Prop := ∀ (w : List ℕ) (b : Bytes),
  (∀ x, getBits w b = some x ↔ x.length = w.length ∧ (∀ i < w.length, x[i]! < 2 ^ w[i]!) ∧ b = putBits w x) ∧
  (∀ v, (∀ n ∈ w, 1 ≤ n) → (getSigned w b = some v ↔ v.length = w.length ∧ (∀ i < w.length, Relation.Fits w[i]! v[i]!) ∧ b = putSigned w v)) ∧
  ∀ x, b.length = 32 → (getF b = some x ↔ b = putF x)

def Encodings : Prop := Reads ∧ Packs ∧ PacksMasked ∧ OneForm

end Refine.Pingo
