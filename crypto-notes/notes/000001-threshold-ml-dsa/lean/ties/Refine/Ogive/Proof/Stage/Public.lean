import Refine.Ogive.Proof.Stage.Tools
import Refine.Ogive.Proof.Halves.Response
import Refine.Ogive.Proof.Sets.Params
/-! # The values of a stage that the coordinator computes too -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

theorem asked_spec (hX : Computes φ) (pb : Array U8 64#usize) (request : Slice U8) :
    stage.asked pb request ⦃ r => bytes r.val = asked φ (bytes pb.val) (bytes request.val) ⦄ := by
  unfold stage.asked
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX .Three "asked") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 => spec_bind (part_spec hX h1 _) fun f2 h2 => ?_
  exact spec_mono (public_spec hX h2 _) fun r hr => by rw [hr, to_slice_val]; rfl
theorem reply_bits_spec {x ρ} (h : IsRow x ρ) (s : Usize) (hs : s.val ≤ 64) : stage.reply_bits x s ⦃ r => r.val = ρ.replyBits s.val ⦄ := by
  have ⟨g1, g2, g3, _⟩ := Row.G_le h.1
  have eb : (UScalar.cast .Usize x.bits).val = ρ.bits := by
    rw [← h.fields.2.2.2.2.2.2.2.2.1]; simp
  unfold stage.reply_bits
  simp only [lift, bind_tc_ok]
  refine spec_bind (circle_spec h) fun a ha => spec_bind (size_add _ _ (by simp; omega)) fun b hb => ?_
  have hb : b.val = ρ.G + 1 := by rw [hb, ha]; rfl
  have m1 : (ρ.G + 1) * s.val ≤ 129 * 64 := Nat.mul_le_mul (by omega) hs
  refine spec_bind (size_mul _ _ (by rw [hb]; omega)) fun c hc => spec_bind (size_add _ _ (by simp; omega)) fun d hd => ?_
  have hd : d.val = s.val + 1 := hd
  rw [hb] at hc
  have m2 : (ρ.G + 1) * s.val * (s.val + 1) ≤ 129 * 64 * 65 := Nat.mul_le_mul m1 (by omega)
  refine spec_bind (size_mul _ _ (by rw [hc, hd]; omega)) fun e he => ?_
  rw [hc, hd] at he
  step as ⟨f, hf⟩
  refine spec_bind (size_mul _ _ (by simp; omega)) fun i hi => ?_
  have hi : i.val = 2 * s.val := hi
  have m3 : 2 * s.val * ρ.bits ≤ 128 * 7 := Nat.mul_le_mul (by omega) g3
  refine spec_bind (size_mul _ _ (by rw [hi, eb]; omega)) fun j hj => ?_
  rw [hi, eb] at hj
  exact spec_mono (size_add _ _ (by omega)) fun r hr => by rw [hr, hf, he, hj]; rfl
theorem sealing_spec (hX : Computes φ) (pb : Array U8 64#usize) (i : U16) (sealed : Slice U8) :
    stage.sealing pb i sealed ⦃ r => nats r.val = sealing φ (bytes pb.val) i.val (bytes sealed.val) ⦄ := by
  unfold stage.sealing
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX .Three "mask") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 => spec_bind (word_spec hX h1 _) fun f2 h2 =>
    spec_bind (part_spec hX h2 _) fun f3 h3 => ?_
  exact spec_mono (mask_spec hX _ h3) fun r hr => by rw [hr, to_slice_val]; rfl
end Refine.Ogive
