import Refine.Pingo.Proof.Field
/-! # Digests, elements and numbers from streams -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
/-- An array that takes back a slice of its length. -/
theorem back_val {T : Type} {N : Usize} (a : Std.Array T N) (s : Slice T) (h : s.val.length = N.val) : (a.from_slice s).val = s.val := by
  simp only [Array.from_slice]
  rw [dif_pos h]
  simp
@[step] theorem number_spec (x : Usize) : hash.number x ⦃ r => bytes r.val = two x.val ⦄ := by
  unfold hash.number
  simp only [lift, bind_tc_ok, spec_ok]
  rw [u16_to_le, UScalar.cast_val_eq, two, ← le_mod 2 x.val]; rfl
@[step] theorem field_spec {f i} (s) (h : Gives s f i) : hash.field s ⦃ x s' => Is x (drawF f i) ∧ Gives s' f (i + 32) ⦄ := by
  unfold hash.field
  step as ⟨t, back, ht, hb⟩
  have l3 : t.val.length = 32 := by rw [ht]; simp
  step with Mldsa.squeeze_spec s t h as ⟨s', y, h1, h2, h3⟩
  rw [l3] at h1 h2 h3
  step as ⟨x, hx⟩
  refine ⟨?_, h3⟩
  rwa [hb, back_val _ _ h1, fixed, h2] at hx
theorem put16_bytes (x : I128) : bytes (pingo.core.num.I128.to_le_bytes x).val = put16 x.val := by
  have (y : U128) : bytes (core.num.U128.to_le_bytes y).val = le 16 y.val := by
    simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 y.bv
  rw [pingo.core.num.I128.to_le_bytes, this, IScalar.hcast_val_eq]; rfl

theorem bytes_spec (hx : Laws) (N : Usize) {s l} (h : Named s l) (p : Slice (Slice U8)) (hp : ∀ b ∈ p.val, b.length < 2 ^ 61) :
    hash.bytes N s p ⦃ r => bytes r.val = read (stream cshake l (parts p.val)) 0 N.val ⦄ := by
  unfold hash.bytes
  step with hx.xof s l h p hp as ⟨x, g⟩
  step as ⟨t, back, ht, hb⟩
  have l3 : t.val.length = N.val := by rw [ht]; simp
  step with Mldsa.squeeze_spec x t g as ⟨s', y, h1, h2, h3⟩
  rw [l3] at h1 h2
  rw [hb, back_val _ _ h1, h2]
theorem digest_spec (hx : Laws) {s l} (h : Named s l) (p : Slice (Slice U8)) (hp : ∀ b ∈ p.val, b.length < 2 ^ 61) :
    hash.digest s p ⦃ r => bytes r.val = digest cshake l (parts p.val) ⦄ := bytes_spec hx 64#usize h p hp

end Refine.Pingo
