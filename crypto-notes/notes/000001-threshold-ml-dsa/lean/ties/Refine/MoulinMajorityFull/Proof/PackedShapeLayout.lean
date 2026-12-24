import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Rust.MoulinMajorityFull.Funs.PackedLayout
open MoulinMajority.Check
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority

def unitPlace (k y : ℕ) : ℕ := let c := ceilDiv 256 k; let p := y % (c * k); y - p + k * (p % c) + p / c

theorem per_mul_le (k : ℕ) (hk : 0 < k) : ceilDiv 256 k * k ≤ 256 + k := by
  unfold ceilDiv; have := Nat.div_mul_le_self (256 + k - 1) k; omega
theorem per_pos (k : ℕ) (hk : 0 < k) : 0 < ceilDiv 256 k := by
  unfold ceilDiv; exact Nat.div_pos (by omega) hk
theorem le_per_mul (k : ℕ) (hk : 0 < k) : 256 ≤ ceilDiv 256 k * k := by
  unfold ceilDiv; have := Nat.lt_div_mul_add (a := 256 + k - 1) hk; omega

theorem unitPlace_eq {k : ℕ} (hk : 0 < k) {u s i : ℕ} (hs : s < k) (hi : i < ceilDiv 256 k) :
    unitPlace k (ceilDiv 256 k * k * u + (ceilDiv 256 k * s + i)) = k * (ceilDiv 256 k * u + i) + s := by
  unfold unitPlace
  have hc := per_pos k hk
  have hp : ceilDiv 256 k * s + i < ceilDiv 256 k * k := by nlinarith
  simp only []
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hc, Nat.div_eq_of_lt hi]
  ring_nf; omega

@[step] theorem unit_place_spec (k y : Usize) (hk : 2 ≤ k.val) (hk' : k.val ≤ 256) (hy : y.val + 512 ≤ Usize.max) :
    packed.layout.unit_place k y ⦃ r => r.val = unitPlace k.val y.val ⦄ := by
  unfold packed.layout.unit_place
  have h1 := per_mul_le k.val (by omega)
  have h0 := per_pos k.val (by omega)
  step as ⟨c, hcv⟩
  have hs : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  rw [hs] at hcv
  have hck : c.val * k.val ≤ 512 := by rw [hcv]; omega
  step as ⟨i, hi⟩
  have hi0 : 0 < i.val := by rw [hi, hcv]; positivity
  step as ⟨p, hp⟩
  have hpl : p.val < i.val := by rw [hp]; exact Nat.mod_lt _ hi0
  have hpy : p.val ≤ y.val := by rw [hp]; exact Nat.mod_le _ _
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2l : i2.val < c.val := by rw [hi2]; exact Nat.mod_lt _ (by omega)
  have hm : k.val * i2.val ≤ 512 := by nlinarith
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have : i5.val ≤ p.val := by rw [hi5]; exact Nat.div_le_self _ _
  step as ⟨r, hr⟩
  rw [hr, hi4, hi1, hi3, hi2, hi5, hp, hi]
  unfold unitPlace
  rw [hcv]
end Refine.MoulinMajorityFull.Packed
