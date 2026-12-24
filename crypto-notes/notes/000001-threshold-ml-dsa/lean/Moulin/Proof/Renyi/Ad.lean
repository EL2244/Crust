import Moulin.Proof.Renyi.AdAsm2
import Moulin.Proof.Renyi.AdInterM
import Moulin.Proof.Renyi.AdRho
import Moulin.Proof.Renyi.AdX
import Moulin.Proof.Renyi.AdXi

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

theorem specBlock2 : SpecBlock2 Ξ ι J V :=
  specBlock2_of specIdealA specPot (specTame Ξ ι J V) (specPrim ι J V) XiP.specXi'
    (specX specLik specIdealA specPot (specTame Ξ ι J V) (specPrim ι J V) (specPair ι J V))
    specRhoInc

theorem theoremG [Countable V] (S : Src Ξ ι) {ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ} {d : ℕ → ℝ}
    {U : Matrix ι ι ℝ} {A : Acts Y V} {c : StepC} {P : Type} [Fintype P] {nc : NormC P} {n a2 : ℕ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hU : Flat U) (hρ0 : 0 ≤ ρ0) (hn : Fintype.card J ≤ n)
    (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hS : StepOK ρ Smax cap gb ρ0 A c)
    (hN : NormOK (S.F ρ) d U nc) (hC : Close2 n (Fintype.card ι) a2 gb cb ρ0 c nc s0 σ eps)
    (hs : 1 ≤ s0) (hσ : 1 ≤ σ) (he : 0 ≤ eps) : ConclM S ρ A (a2 + 2) s0 σ eps :=
  specInterM specLik Y S ρ A (a2 + 2) s0 σ eps (by nlinarith) hG.g_pos
    (fun j b => (hG.g_le j b).trans_lt hC.gb_lt) hG.nonneg hG.le_one (by omega) hs hσ he
    (specBlock2 Y S ρ bb Smax cap gb cb ρ0 s0 σ eps d U A c P nc n a2 h0 h1 hU hρ0 hn hG hS hN hC)

theorem factor_le {s0 σ eps k : ℝ} {a nb M Q : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s0) (hσ : 1 ≤ σ) (hk : 0 ≤ k)
    (hM : M ≤ Q) (h : (s0 * σ) ^ Q ≤ k ^ a) :
    ENNReal.ofReal (s0 ^ min nb M * σ ^ M) ^ (1 / (a : ℝ)) ≤ ENNReal.ofReal k ∧
      ((min nb M : ℕ) : ℝ≥0∞) * ENNReal.ofReal eps ≤ Q * ENNReal.ofReal eps := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨?_, mul_le_mul_left (by exact_mod_cast (min_le_right nb M).trans hM) _⟩
  have h1 : s0 ^ min nb M * σ ^ M ≤ k ^ a := by
    refine le_trans ?_ h
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hs ((min_le_right _ _).trans hM)) (pow_le_pow_right₀ hσ hM)
      (by positivity) (by positivity)
  calc _ ≤ ENNReal.ofReal (k ^ a) ^ (1 / (a : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by positivity)
    _ = ENNReal.ofReal k := by
        rw [ENNReal.ofReal_pow hk, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_one_div_cancel ha'.ne', ENNReal.rpow_one]

end Moulin.Proof.Renyi.Ad
