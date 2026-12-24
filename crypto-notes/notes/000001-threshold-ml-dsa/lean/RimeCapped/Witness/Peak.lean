import RimeCapped.Statement.Row
import Common.Tools.NormSpectral
import Common.Tools.Challenge
import Common.Tools.ChallengeLaw
/-! # Each challenge lies under the peak 2401 -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Common Spectral
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem peak_of_sum {c : Challenge} (hc : ∑ k, |c k| ≤ 49) : Peak 2401 c := fun v => by
  let f : Fin 256 → ℝ := fun k => v (finProdFinEquiv ((0 : Fin 1), k))
  have flat (u : Vec 1 ℝ) : energy u = ∑ k : Fin 256, u (finProdFinEquiv ((0 : Fin 1), k)) ^ 2 := by
    rw [energy, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
  have prod (k : Fin 256) : scale c v (finProdFinEquiv ((0 : Fin 1), k)) = nmul (toR c) f k := by
    have h := finProdFinEquiv.symm_apply_apply ((0 : Fin 1), k)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
    simp only [toR, scale, ringMul, nmul, h.1, h.2, f]
  have h1 := parseval128 (nmul (toR c) f)
  have h3 : ∑ j : Fin 128, ‖ev (nmul (toR c) f) (zz j)‖ ^ 2 ≤ 49 ^ 2 * ∑ j : Fin 128, ‖ev f (zz j)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [ev_nmul _ _ (zz_pow j), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((norm_ev_le c j).trans (by exact_mod_cast hc)) 2) (by positivity)
  rw [h1, parseval128 f] at h3
  rw [flat, flat v]
  simp only [prod]
  change _ ≤ 2401 * ∑ k, f k ^ 2
  linarith
theorem mem_ball {c : Challenge} : c ∈ Ball ↔ (∀ k, c k ∈ ({-1, 0, 1} : Finset ℤ)) ∧ #{i | c i ≠ 0} = 49 := by
  rw [Ball, mem_filter, Fintype.mem_piFinset]
theorem sum_abs_ball {c : Challenge} (hc : c ∈ Ball) : ∑ k, |c k| ≤ 49 := by
  obtain ⟨h, n⟩ := mem_ball.1 hc
  calc ∑ k, |c k| ≤ ∑ k, if c k ≠ 0 then (1 : ℤ) else 0 := sum_le_sum fun k _ => by
        have := h k
        simp only [mem_insert, mem_singleton] at this
        rcases this with e | e | e <;> simp [e]
    _ = 49 := by rw [sum_boole, n]; rfl
theorem peak_ball {c : Challenge} (hc : c ∈ Ball) : Peak 2401 c := peak_of_sum (sum_abs_ball hc)
theorem peak_sample (o : Out) : Peak 2401 (sampleInBall o) := peak_of_sum (sampleInBall_sum o)
theorem exists_ball : ∃ o, sampleInBall o ∈ Ball := by
  by_contra h
  have e : mean (unif Out) (fun o => ind (sampleInBall o ∉ Ball)) = 1 := by
    simp only [ind_pos (not_exists.1 h _), mean_const]
  have := e.symm.trans_le challenge_not_mem_Ball
  rw [one_div, ENNReal.one_le_inv] at this
  exact absurd this (not_le.2 (one_lt_pow₀ ENNReal.one_lt_two (by norm_num)))
end RimeCapped.Wit
