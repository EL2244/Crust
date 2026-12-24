import Graupel.Lopsided.Proof.Fit
import Graupel.Witness.Fit
/-! # The witness and the control -/
noncomputable section
namespace Graupel.Lopsided
open Classical Finset Function Common Matrix Graupel.Rejection Graupel.Rejection.Abstract Graupel.Rejection.Fit
open Graupel.Proof
open Graupel.Proof.Plan (rho_sq)
open Graupel.Proof.Sign.Wit (unit part_unit times_unit unit_keyed)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
attribute [local irreducible] valueDistribution acceptRate

theorem tested_unit : KeyTest unit := by
  have c (j : Fin 5) : polyConj (part unit.1 j) = part unit.1 j := funext fun m => by
    simp only [polyConj, part_unit]; by_cases h : m = 0 <;> simp [h]
  have p (k) : correlation 1 36 unit unit k = if k = 0 then 1 else 0 := by
    have z (j : Fin 6) : polyMul (part unit.2 j) (polyConj (part unit.2 j)) k = 0 := by simp [polyMul, part, unit]
    simp [correlation, c, times_unit, z, part_unit]
  have z : sideSum (correlation 1 36 unit unit · ^ 2) = 0 :=
    sum_eq_zero fun i hi => by rw [p, if_neg fun e => by simp [e] at hi]; rfl
  rw [KeyTest, z, p]; norm_num
theorem shiftOccurs : ShiftOccurs := ⟨_, tested_unit, fun Γ hΓ =>
  ⟨_, (dealerCovered _ Γ hΓ _ Sign.cok_chal).2, fun e => by
    obtain ⟨k, hk⟩ := card_pos.1 (Sign.cok_chal.2.2.2.2.ge.trans_lt' (by norm_num : 0 < 49))
    have h := congrFun (congrArg Prod.fst e) (finProdFinEquiv (0, k))
    have t := times_unit Sign.Ball.chal 0 k
    rw [← Signer.Gate.scale_part, if_pos rfl] at t
    exact (mem_filter.1 hk).2 (t.symm.trans ((Int.cast_eq_zero (α := ℝ)).1 h))⟩⟩

/-- At a zero nonce, fair tests accept within the relative error of the window. -/
theorem window_zero {V : Type} {A : Tests layout V (Fin P4) (Hidden Coordinate)} (h : Fair blockSource A) (k a l ε) :
    0 < A.P0 k a l * A.g k a l ∧
      |A.pa k a l (ε, 0) - A.P0 k a l * A.g k a l * Real.exp (-(normSq (A.v k a) / (2 * rho ^ 2)))| ≤
        3 / 2 ^ 47 * (A.P0 k a l * A.g k a l * Real.exp (-(normSq (A.v k a) / (2 * rho ^ 2)))) := by
  obtain ⟨b, top, zt, b0, b1, bt, G⟩ := h
  have w := G.window k a l (ε, 0)
  have v := G.v_le k a
  have n : 0 ≤ normSq (A.v k a) := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Tests.theta, Tests.theta', Abstract.logRatio, x_zero, zero_dotProduct, neg_zero, zero_div, zero_sub, abs_zero,
    mul_zero, add_zero, ← mul_assoc, abs_neg] at w
  rw [rho_sq] at w v ⊢
  refine ⟨mul_pos (G.P0_pos ..) (G.g_pos ..), ?_⟩
  simpa only [mul_assoc] using w (by
    rw [abs_of_nonneg (by positivity)]
    have : b ^ 2 ≤ b := by norm_num at b1; nlinarith
    norm_num at v ⊢; linarith) (by
    have : 0 ≤ normSq (A.v k a) / (2 * (120 / 121)) := by positivity
    linarith)

theorem shiftIsRead : ShiftIsRead := fun s Γ c hs hc ne fair => by
  obtain ⟨p, real⟩ := window_zero (meets s Γ hs).1 0 ⟨c, hc⟩ ⟨0, by decide⟩ fun _ => true
  obtain ⟨-, none⟩ := window_zero fair 0 ⟨c, hc⟩ ⟨0, by decide⟩ fun _ => true
  have n : 6e-11 ≤ normSq ((tests s Γ).v 0 ⟨c, hc⟩) / (2 * rho ^ 2) := energy_lo ne 0
  simp only [normSq, zero_pow two_ne_zero, sum_const_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at none
  generalize normSq ((tests s Γ).v 0 ⟨c, hc⟩) / (2 * rho ^ 2) = θ at real n
  generalize (tests s Γ).P0 _ _ _ * _ = m at p real none
  have x : Real.exp (-θ) * (1 + θ) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]; exact Real.add_one_le_exp θ
  have y : Real.exp (-θ) ≤ 1 - 5e-11 := by nlinarith [Real.exp_pos (-θ)]
  nlinarith [(abs_le.1 real).2, (abs_le.1 none).1, mul_le_mul_of_nonneg_left y p.le]

end Graupel.Lopsided
