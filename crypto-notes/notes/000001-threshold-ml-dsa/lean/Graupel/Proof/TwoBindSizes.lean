import Graupel.Proof.BindBasis
import Graupel.Proof.RangeNum
import Graupel.Reshare.Statement.ZeroRows
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Graupel.Reshare.Range Graupel.Proof.Bind

theorem inner_row (e rho : Coefficients) (he : Proof.Bind.norm e ≤ 42200) (hr : ∀ k, -128 ≤ rho k ∧ rho k < 128) :
    |((∑ k, rho k * e k : ℤ) : ℝ)| ≤ 128 * √15360 * 42200 := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun k => (rho k : ℝ)) fun k => (e k : ℝ)
  have h2 : ∑ k, (rho k : ℝ) ^ 2 ≤ 128 ^ 2 * 15360 := by
    calc _ ≤ ∑ _k : Fin 15360, (128 : ℝ) ^ 2 := sum_le_sum fun k _ => by
            have : (-128 : ℝ) ≤ rho k ∧ (rho k : ℝ) < 128 := by exact_mod_cast hr k
            nlinarith [this.1, this.2]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  push_cast
  refine (Real.abs_le_sqrt h1).trans ?_
  rw [Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  refine mul_le_mul ((Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)) he (Real.sqrt_nonneg _) (by positivity)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem innerProduct : InnerProduct := by
  intro e rho he hr
  have root : √15360 ≤ (123.94 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => inner_row _ _ (he r) (hr r)).trans (le_trans ?_
    (nat_le_rpow 2010000000 3091 100 (by norm_num) (by norm_num) (by decide +kernel))))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith

def moved (s : ℕ) (k : Fin 15360) : Fin 15360 := ⟨(k + s) % 15360, Nat.mod_lt _ (by norm_num)⟩
theorem basis_moved {s : ℕ} {k : Fin 15360} (h : k.val % 256 + s < 256) : RingOk.basis (moved s k) = RingOk.basis k * RingOk.X ^ s := by
  have := k.2
  rw [RingOk.basis, RingOk.basis, moved]
  simp only
  rw [show (k.val + s) % 15360 % 256 = k.val % 256 + s by omega, show (k.val + s) % 15360 / 2560 = k.val / 2560 by omega,
    show (k.val + s) % 15360 / 256 % 10 = k.val / 256 % 10 by omega, pow_add]
  ring
theorem coef_moved {D u : Coefficients} {m s : ℕ} (low : ∀ k, m ≤ k.val % 256 → D k = 0) (fit : m + s ≤ 256)
    (h : RingOk.element u = RingOk.element D * RingOk.X ^ s) : u = ∑ j, D j • Pi.single (moved s j) 1 := by
  refine RingOk.element_bijective.1 ?_
  rw [h, ← RingOk.elementL_apply (∑ j, _), map_sum, RingOk.element, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases far : m ≤ j.val % 256
  · simp only [low j far, zero_smul, zero_mul, map_zero]
  · rw [map_smul, RingOk.elementL_apply, elt_single, basis_moved (by omega), smul_mul_assoc]
theorem misses : Misses := by
  intro D u n low h1 h2 h k hk
  rw [coef_moved low (by omega) h, Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases far : 16 ≤ j.val % 256
  · rw [low j far, zero_smul, Pi.zero_apply]
  · have := j.2
    rw [Pi.smul_apply, Pi.single_eq_of_ne fun e => ?_, smul_zero]
    have := congrArg Fin.val e
    simp only [moved] at this
    omega
end Graupel.Reshare.ZeroRows
