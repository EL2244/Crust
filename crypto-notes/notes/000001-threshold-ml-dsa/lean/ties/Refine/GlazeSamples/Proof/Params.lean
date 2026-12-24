import Refine.GlazeSamples.Statement.Params
import Refine.MoulinUnaided.Proof.Ring.Int192
import Refine.GlazeLasting.Proof.Use.Arith
/-! # The constants of params.rs -/
namespace Refine.GlazeSamples.Params.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open MoulinUnaided.Ring
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem times_spec (x : U64) (k : U32) (h : k.val ≤ 140) (hx : x.val < 2 ^ 40) : params.times x k ⦃ r => big r = x.val * 2 ^ k.val ⦄ := by
  unfold params.times
  refine spec_bind (pow2_spec k (by omega)) fun p hp => spec_mono (mul_u64_spec _ _) fun r hr => ?_
  have a : (2 : ℤ) ^ k.val ≤ 2 ^ 140 := pow_le_pow_right₀ (by norm_num) h
  have b : (0 : ℤ) < 2 ^ k.val := by positivity
  have c : (2 : ℤ) ^ k.val * x.val ≤ 2 ^ 140 * 2 ^ 40 := mul_le_mul a (by omega) (by omega) (by norm_num)
  rw [hr, hp, wrap_eq (by rw [abs_of_nonneg (mul_nonneg b.le (Int.natCast_nonneg _))]; exact c.trans_lt (by norm_num)), mul_comm]
theorem numbers : Params.Numbers := by
  have ch (n : Usize) (x k) (h : k.val ≤ 140) (hx : x.val < 2 ^ 40) : Chained (do let i ← params.times x k; ok { draws := n, extra := i }) n.val (x.val * 2 ^ k.val) :=
    spec_bind (times_spec x k h hx) fun r hr => (spec_ok _).2 ⟨rfl, hr⟩
  refine ⟨by simp [nats, global_simps], by simp [nats, global_simps], by simp [global_simps], by simp [global_simps], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold params.MOST_SETUPS; step; simp_all [U64.size, U64.numBits]
  · unfold params.LIFT; exact (spec_ok _).2 ⟨rfl, big_zero⟩
  · unfold params.TIE; exact (spec_ok _).2 ⟨rfl, big_zero⟩
  · unfold params.OWN; exact (spec_ok _).2 ⟨rfl, big_zero⟩
  · unfold params.LEAF; exact ch _ _ _ (by simp) (by simp)
  · unfold params.ERROR; exact ch _ _ _ (by simp) (by simp)
  · unfold params.DITHER; exact ch _ _ _ (by simp) (by simp)
theorem samples_eq : params.Form.SAMPLES = ⟨2#u8, 32#usize, 39#usize, Array.make 2#usize [6#usize, 5#usize]⟩ := by unfold params.Form.SAMPLES; rfl
theorem bytes_spec : params.Form.SAMPLES.bytes ⦃ r => r.val = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] ⦄ := by
  rw [samples_eq]; unfold params.Form.bytes
  step*
  simp_all
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq <;> simp
theorem formed : Params.Formed := by
  have e (l : List U8) : bytes l = [2, 32, 39, 6, 5] ↔ l = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] := by
    rw [show ([2, 32, 39, 6, 5] : Common.Bytes) = bytes [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] by decide]; exact bytes_injective.eq_iff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, spec_mono bytes_spec fun r h => (e _).2 h, fun b => ?_⟩
  · rw [samples_eq]; exact (spec_ok _).2 rfl
  · rw [samples_eq]; exact (spec_ok _).2 rfl
  · rw [samples_eq]; unfold params.Form.long params.DEGREE; step; simp_all
  · rw [samples_eq]; exact (spec_ok _).2 rfl
  · rw [samples_eq]; unfold params.Form.digit; step* <;> simp_all; scalar_tac
  · rw [samples_eq]; unfold params.Form.keyed params.DEGREE; step; simp_all
  · rw [samples_eq]; unfold params.Form.dealt params.DEGREE; step*
  · unfold params.Form.read
    refine spec_bind bytes_spec fun a ha => ?_
    have k : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 b a = ok (decide (b.val = a.val)) := by
      unfold Slice.Insts.CoreCmpPartialEqArray.eq; exact GlazeLasting.sameList_u8 _ _
    rw [k, ha]; simp only [e]; by_cases h : b.val = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8] <;> simp [h]

end Refine.GlazeSamples.Params.Own
theorem Refine.GlazeSamples.Params.claim : Refine.GlazeSamples.Params.Claim := ⟨Own.numbers, Own.formed⟩
