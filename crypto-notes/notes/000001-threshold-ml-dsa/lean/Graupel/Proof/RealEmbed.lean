import Common.Hops.Proof.Eval
import Common.Tools.Mean
import Graupel.LockHides.Proof.Lead
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Common
noncomputable section
namespace Graupel.Proof.Actual
open Classical Finset Real
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance)
open Graupel.RingOk (X zeta7 zeta11 basis)
open scoped ENNReal

theorem norm_basis (σ : RingOk →+* ℂ) (m : Fin 15360) : ‖σ (basis m)‖ = 1 := by
  have one {y : RingOk} {n : ℕ} (h : y ^ n = 1) (hn : n ≠ 0) : ‖σ y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn
  simp only [basis, map_mul, map_pow, norm_mul, norm_pow, one RingOk.X_prim.pow_eq_one (by norm_num),
    one RingOk.zeta7_prim.pow_eq_one (by norm_num), one RingOk.zeta11_prim.pow_eq_one (by norm_num), one_pow, mul_one]
theorem trit_tilt (t : ℝ) : mean ternary (fun z => .ofReal (exp (t * z))) ≤ .ofReal (exp (t ^ 2 / 4)) := by
  have c : (1 + cosh t) / 2 ≤ exp (t ^ 2 / 4) := by
    have := pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq (t / 2)) 2
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * ((t / 2) ^ 2 / 2) = t ^ 2 / 4 by push_cast; ring] at this
    have := cosh_two_mul (t / 2); have := cosh_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at *
    linarith
  rw [ternary, mean_map, mean, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
  rw [show ((2 * 2 : ℕ) : ℝ≥0∞)⁻¹ = .ofReal (1 / 4) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
  simp only [← mul_add]
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ c)
  simp [cosh_eq]; ring
end Graupel.Proof.Actual
