import Refine.LargeEngine.Proof.Points.Inverse
/-! # The trace form is perfect -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Finset Refine.SeedEngine Refine.SeedEngine.Proof Points
open large_engine.base (Ring)
variable {ρ : Ring}

theorem odd_unit (h : ρ ≠ .Q) {a : ℤ} (odd : a % 2 = 1) : IsUnit (a : ZMod (pub ρ)) := by
  have d : pub ρ ∣ 2 ^ 128 := by cases ρ <;> first | exact absurd rfl h | norm_num [pub]
  have z : ((2 ^ 128 : ℕ) : ZMod (pub ρ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  refine unit_of_odd (n := 128) (b := 1) (by exact_mod_cast z) ⟨(a / 2 : ℤ), ?_⟩
  have : a = 2 * (a / 2) + 1 := by omega
  conv_lhs => rw [this]
  push_cast; ring
theorem traceOf_wide (h : ρ ≠ .Q) : traceOf ρ = traceOf .Wide := by
  funext k; rw [traceOf, traceOf, coords_eq h]; rfl
/-- The matrix of traces times this one is -18845213, an odd number. -/
def cofactors : List (List ℤ) := [[475937, 1705228, -1831410, 6063625, -2931302, 2517571, -3149922, 3112866],
  [1705228, -126182, 3756278, 2656386, -413731, -632351, -37056, 2636929], [-1831410, 3756278, 951158, -2118959, -632351, -37056, 2636929, -1705228],
  [6063625, 2656386, -2118959, 7262684, -2968358, 5154500, -4855150, 4944276], [-2931302, -413731, -632351, -2968358, 2223198, -2337579, 1794354, -2950759],
  [2517571, -632351, -37056, 5154500, -2337579, 1794354, -2950759, 2931302], [-3149922, -37056, 2636929, -4855150, 1794354, -2950759, 2931302, -2517571],
  [3112866, 2636929, -1705228, 4944276, -2950759, 2931302, -2517571, 3149922]]
theorem cofactors_spec : ∀ r c : Fin 8, ∑ k : Fin 8, traceOf .Wide (r + k) * (cofactors.getD k []).getD c 0 = if r = c then -18845213 else 0 := by
  decide +kernel

theorem traced_holds : Traced := by
  refine ⟨fun ρ h => ⟨?_, ?_⟩, expand_times⟩
  · rw [traceOf_eq fun e => absurd e h, traceOf_wide h]
    exact odd_unit h (by decide +kernel)
  · obtain ⟨u, hu⟩ := (odd_unit h (a := -18845213) (by norm_num)).exists_right_inv
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Matrix.isUnit_det_of_right_inverse (B := fun (k c : Fin 8) => ((cofactors.getD k []).getD c 0 : ℤ) * u) ?_
    ext (r : Fin 8) (c : Fin 8)
    have := congrArg (fun x : ℤ => (x : ZMod (pub ρ)) * u) (cofactors_spec r c)
    simp only [Int.cast_sum, Int.cast_mul, sum_mul, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, hu] at this
    refine Matrix.mul_apply.trans (Eq.trans (sum_congr rfl fun (k : Fin 8) _ => ?_) (this.trans Matrix.one_apply.symm))
    rw [← traceOf_wide h, ← traceOf_eq fun e => absurd e h, mul_assoc]
    rfl

end Refine.LargeEngine.Proof
