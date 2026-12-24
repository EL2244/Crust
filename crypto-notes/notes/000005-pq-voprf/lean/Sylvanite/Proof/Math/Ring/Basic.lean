import Sylvanite.Proof.Math.Ntt
import Sylvanite.Spec.Lemmas.Math.Ring.Basic
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Ring.Basic
/-! Coefficients, reductions, lifts, slots and norms in `A[X]/(X^N + 1)`. -/
open Polynomial
namespace Sylvanite.Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

variable [NeZero N]

theorem coeff_of (c : A) (k : Fin N) :
    coeff (AdjoinRoot.of _ c : Neg A N) k = if k = 0 then c else 0 := by
  have h := coeff_x_pow (A := A) (0 : Fin N) k
  rw [← mul_one (AdjoinRoot.of _ c), ← smul_eq, map_smul]
  simp only [Fin.val_zero, pow_zero] at h
  simp [h]

theorem coeff_intCast_mul (n : ℤ) (a : Neg A N) (i : Fin N) :
    coeff ((n : Neg A N) * a) i = n * coeff a i := by
  rw [← zsmul_eq_mul, map_zsmul, Pi.smul_apply, zsmul_eq_mul]

section Lift
variable {q : ℕ}

@[simp] theorem cast_lift (a : Neg (ZMod q) N) : cast (ZMod q) (lift a) = a := by
  ext i; simp

theorem abs_coeff_lift_cast_le [NeZero q] (b : Neg ℤ N) (i : Fin N) :
    |coeff (lift (cast (ZMod q) b)) i| ≤ |coeff b i| := by
  simp only [coeff_lift, coeff_map, eq_intCast]
  generalize coeff b i = c
  have := ZMod.natAbs_min_of_le_div_two q ((c : ZMod q).valMinAbs) c
    (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this

theorem nsq_lift_cast_le [NeZero q] (b : Neg ℤ N) : nsq (lift (cast (ZMod q) b)) ≤ nsq b :=
  Finset.sum_le_sum fun i _ => sq_le_sq.2 (abs_coeff_lift_cast_le b i)

end Lift

theorem sq_coeff_le_nsq (a : Neg ℤ N) (i : Fin N) : coeff a i ^ 2 ≤ nsq a :=
  Finset.single_le_sum (f := fun i => coeff a i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem nsq_natCast_mul (n : ℕ) (a : Neg ℤ N) : nsq ((n : Neg ℤ N) * a) = n ^ 2 * nsq a := by
  simp only [nsq, coeff_natCast_mul, mul_pow, Finset.mul_sum]

theorem nsqV_sum_elim {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → Neg ℤ N) (v : κ → Neg ℤ N) :
    nsqV (Sum.elim u v) = nsqV u + nsqV v := by simp [nsqV]

theorem coeff_mul_sq_le (a b : Neg ℤ N) (k : Fin N) : coeff (a * b) k ^ 2 ≤ nsq a * nsq b := by
  simpa [nsqV] using coeff_sum_mul_sq_le (fun _ : Unit => a) (fun _ => b) k

section Slot
variable {s d : ℕ} [NeZero d] (h : N = s * d)

@[simp] theorem slot_zero (i : Fin s) : slot h (0 : Neg A N) i = 0 := by ext k; simp
theorem abs_coeff_incl_mul_le (a : Neg ℤ d) (b : Neg ℤ N) {M : ℤ} (hb : ∀ j, |coeff b j| ≤ M)
    (j : Fin N) : |coeff (incl h a * b) j| ≤ (∑ k, |coeff a k|) * M := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (posEquiv h).surjective j
  rw [posEquiv_apply, ← coeff_slot, slot_incl_mul]
  exact abs_coeff_mul_le _ _ (fun j => by rw [coeff_slot]; exact hb _) k
end Slot

end Sylvanite.Neg
