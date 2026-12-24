-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Fields
import Refine.FlatRegistered.Proof.Same.Product
import Rust.Std.Spec
/-! # Products of words, before and after their reduction -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Refine.Aggregate.Math.Field
open Aggregate.Iop.Fields (K word)
open Aggregate.Circuit (ev xK ev_xor ev_eq_sum ev_shiftLeft)

/-- An unreduced product as an element of K. -/
def wide128 (x : U128) : K := ev xK x.val
/-- The top bit is clear, so one shift loses nothing. -/
def Low (x : U128) : Prop := x.val < 2 ^ 127

theorem wide128_xor (a b : U128) : wide128 (a ^^^ b) = wide128 a + wide128 b := by
  rw [wide128, UScalar.val_xor, ev_xor]; rfl
theorem wide128_zero : wide128 0#u128 = 0 := Aggregate.Circuit.ev_zero _
theorem Low.xor {a b : U128} (ha : Low a) (hb : Low b) : Low (a ^^^ b) := by
  rw [Low, UScalar.val_xor]; exact Nat.xor_lt_two_pow ha hb
theorem low_zero : Low 0#u128 := by show (0 : ℕ) < _; positivity
theorem accL_eq (a : e.PlainAcc) : accL a = ∑ l ∈ Finset.range nw, algebraMap K L (wide128 a.val[l]!) * gen ^ l :=
  Finset.sum_congr rfl fun l _ => by rw [wide128, ev_eq_sum xK 128 _ a.val[l]!.hBounds]
theorem toL_eq (x : e.E) : toL x = ∑ l ∈ Finset.range nw, algebraMap K L (toK x.val[l]!) * gen ^ l := rfl

@[step] theorem clmul_spec (a b : U64) : e.clmul_plain a b ⦃ r => wide128 r = toK a * toK b ∧ Low r ⦄ := by
  refine WP.spec_mono (clmul_val a b) fun r h => ⟨?_, ?_⟩
  · rw [wide128, h, ev_softN _ a.hBounds b.hBounds, toK, toK, Fields.word_eq_ev a.hBounds, Fields.word_eq_ev b.hBounds]
  · rw [Low, h]; exact softN_lt _ b.hBounds

@[step] theorem reduce_spec (p : U128) : e.reduce p ⦃ r => toK r = wide128 p ⦄ := by
  unfold e.reduce
  step*
  have h : (i10 ^^^ i11).val = constN (loOf p.val) (hiOf p.val) := by
    simp only [cast64_val, UScalar.val_xor, size64, *]
    rfl
  rw [toK, h, word_constN (loOf_lt _) (hiOf_lt _), wideK, wide_split p.hBounds, wide128]

theorem shl_one (x : U128) (h : Low x) : (x <<< 1#i32 : Result U128) ⦃ r => wide128 r = xK * wide128 x ⦄ := by
  step as ⟨r, hr⟩
  have : x.val <<< 1 < 2 ^ 128 := by rw [Nat.shiftLeft_eq]; unfold Low at h; omega
  rw [wide128, hr, size128, Nat.mod_eq_of_lt this, ev_shiftLeft, pow_one, wide128]

@[step] theorem mul_k_spec (a b : U64) : e.mul_k a b ⦃ r => toK r = toK a * toK b ⦄ := by
  unfold e.mul_k
  step as ⟨i, h, _⟩
  step as ⟨r, hr⟩
  rw [hr, h]

end Refine.FlatRegistered.Code
