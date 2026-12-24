import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.AlgSpec
open Common
noncomputable section
namespace Moulin.Proof.Up.Alg
open Classical Finset Shared.Games

theorem inRange_keyOf (e : Signs) : InRange (keyOf e) := by
  refine ⟨size_le_iff_abs.2 fun i => ?_, size_le_iff_abs.2 fun i => ?_⟩
  · have := (e.1 i).2
    simp only [keyOf, abs_le]
    omega
  · have := (e.2 i).2
    simp only [keyOf, abs_le]
    omega
theorem valMinAbs_small {x : ℤ} (h : |x| ≤ 15) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [abs_le] at h
  rw [Set.mem_Ioc, show ((P : ℕ) : ℤ) = 16476570255361 from rfl]
  omega

theorem val_of_pass {x : ℤ} (h1 : -2 ^ 40 ≤ x) (h2 : x < P) (h : (x : Fp).val < 2 ^ 20 * q) : ((x : Fp).val : ℤ) = x := by
  have e : ((x : Fp).val : ℤ) = x % (16476570255361 : ℤ) := ZMod.val_intCast x
  have h2 : x < 16476570255361 := h2
  have h : (x : Fp).val < 2 ^ 20 * 8380417 := h
  omega
theorem _root_.Moulin.Proof.Up.reduces : Reduces := fun A s qm hs h => funext fun c => by
  have ha (j k) : |(A c.divNat j k).valMinAbs| ≤ 4190208 := by
    have : (A c.divNat j k).valMinAbs.natAbs ≤ 8380417 / 2 := ZMod.natAbs_valMinAbs_le _
    rw [Int.abs_eq_natAbs]
    omega
  have h1 : |∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat| ≤ 5 * (256 * (4190208 * 4)) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ =>
      abs_ringMul_le (ha j) (size_le_iff_abs.1 hs.1) j _).trans_eq (by simp))
  have h2 := abs_le.1 (size_le_iff_abs.1 hs.2 c)
  have h3 := (qm c).2
  rw [abs_le] at h1
  have e := val_of_pass (by unfold q; omega) (by unfold q P; omega) (h c)
  rw [reduced, ← Int.cast_natCast, opened, e]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
    cast_ringMul, ZMod.coe_valMinAbs]
  rfl
end Moulin.Proof.Up.Alg
