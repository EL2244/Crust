import NistP.Small.Pinned
import NistP.Small.Dump.Images
/-! # The promises on secrets, with all premises met at once -/
namespace NistP.Small
variable [Routines]
open NistP.SmallBase

/-- For all keys, nonces and digests some words leave the promises of PUBLIC_KEY, SIGN and ECDH_PREPARED (peer G) one status and one output, those of the executable specification. -/
def Pins (C : Curve) (D : Dump) (X : Format C.p) : Prop := ∀ d k h : Bytes, d.length = C.bytes → k.length = C.bytes →
  (∃ w, ∀ z, Promise C D X 0 w z → readOut z (2 * C.bytes) = answer C.toParams d [] [] [] [] [] [] 0 0) ∧
  (∃ w, ∀ z, Promise C D X 2 w z → readOut z (2 * C.bytes) = answer C.toParams d k h [] [] [] [] 0 2) ∧
  ∃ w, ∀ z, Promise C D X 12 w z → readOut z C.bytes = answer C.toParams d [] [] (beBytes C.bytes C.gx) (beBytes C.bytes C.gy) [] [] 1 1

theorem Pins.of {C : Curve} {D : Dump} {X : Format C.p} {R u} (ok : D.Ok C R) (I : Image C D X u) (t : D.tidy) (plain : D.has 2 = false) : Pins C D X := by
  intro d k h l l'
  have k0 := ok.of false
  have sz : D.form.size = C.bytes := k0.size
  have lt : Exec.bits2int C.toParams h < 2 ^ 576 := by have := bits2int_lt C h; have := k0.small.1; omega
  have g := C.G_isAff
  have nm : Names C (beBytes C.bytes C.gx) (beBytes C.bytes C.gy) C.G := by
    have a := C.gx_lt; have b := C.gy_lt
    simp only [Names, beNat_beBytes (a.trans p_lt_pow), beNat_beBytes (b.trans p_lt_pow)]; exact ⟨a, b, g⟩
  obtain ⟨w0, ι0, a0, b0, -, -, c0⟩ := I.joint t plain sz l l' lt (i := 0) (by simp)
  obtain ⟨w2, ι2, a2, b2, b2', e2, c2⟩ := I.joint t plain sz l l' lt (i := 2) (by simp)
  obtain ⟨w3, ι3, a3, b3, -, -, c3⟩ := I.joint t plain sz l l' lt (i := 12) (by simp)
  exact ⟨⟨w0, fun _ p => p.key sz a0 b0 l c0⟩, ⟨w2, fun _ p => p.sign sz a2 b2 b2' e2 l l' c2⟩,
    w3, fun _ p => p.ecdh (.inr rfl) sz a3 b3 l (length_beBytes ..) (length_beBytes ..) nm c3⟩

/-- STATUS: control: no fixed output (zeros, a refusal, the point G) keeps one of these promises. -/
theorem Pins.not_fixed {C : Curve} {D : Dump} {X : Format C.p} (p : Pins C D X) (hC : C.toParams = params384 ∨ C.toParams = params521) :
    ∀ i ∈ [0, 2, 12], ¬ ∃ z, ∀ w, Promise C D X i w z := by
  have l (v) : (beBytes C.bytes v).length = C.bytes := length_beBytes ..
  obtain ⟨⟨a0, b0⟩, ⟨a2, b2⟩, a3, b3⟩ := p _ _ [] (l 1) (l 1)
  obtain ⟨⟨c0, d0⟩, ⟨c2, d2⟩, c3, d3⟩ := p _ _ [] (l 2) (l 1)
  simp only [List.forall_mem_cons]
  refine ⟨fun ⟨z, h⟩ => absurd ((b0 z (h _)).symm.trans (d0 z (h _))) ?_, fun ⟨z, h⟩ => absurd ((b2 z (h _)).symm.trans (d2 z (h _))) ?_,
    fun ⟨z, h⟩ => absurd ((b3 z (h _)).symm.trans (d3 z (h _))) ?_, nofun⟩ <;> rcases hC with e | e <;> rw [e] <;> decide +kernel

namespace Dumps
set_option maxRecDepth 100000
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem avx2384_pins : Pins P384 avx2384 Avx2.format384 := .of avx2384_ok avx2384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem avx2521_pins {dg} : Pins P521 avx2521 (Avx2.format521 dg) := .of avx2521_ok avx2521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem ifma384_pins : Pins P384 ifma384 X86.formatIfma384 := .of ifma384_ok ifma384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem ifma521_pins : Pins P521 ifma521 X86.formatIfma521 := .of ifma521_ok ifma521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem mulx384_pins : Pins P384 mulx384 formatMulx384 := .of mulx384_ok mulx384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem mulx521_pins : Pins P521 mulx521 X86.formatMulx521 := .of mulx521_ok mulx521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem neon384_pins : Pins P384 neon384 Small.neon384 := .of neon384_ok neon384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem neon521_pins : Pins P521 neon521 Small.neon521 := .of neon521_ok neon521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem portable384_pins : Pins P384 portable384 format384 := .of portable384_ok portable384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem portable521_pins : Pins P521 portable521 format521 := .of portable521_ok portable521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem sve384_pins : Pins P384 sve384 Small.sve384 := .of sve384_ok sve384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem sve521_pins : Pins P521 sve521 Small.sve521 := .of sve521_ok sve521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem words384_pins : Pins P384 words384 Small.words384 := .of words384_ok words384_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem ifma128521_pins : Pins P521 ifma128521 X86.formatIfma521 := .of ifma128521_ok ifma128521_image (by kernel_decide) (by kernel_decide)
/-- STATUS: witness: the promises on secrets are not empty for this dump and format. -/
theorem ifma128384_pins : Pins P384 ifma128384 X86.formatIfma384 := .of ifma128384_ok ifma128384_image (by kernel_decide) (by kernel_decide)
end Dumps

end NistP.Small
