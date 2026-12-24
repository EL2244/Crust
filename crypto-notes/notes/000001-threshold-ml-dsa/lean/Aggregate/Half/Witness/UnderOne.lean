import Aggregate.Half.Proof.Lattices
import Fips204.Witness.QuantumUnder
open Fips204

/-! # Control: the right side of `FromLattices` can lie under one -/

noncomputable section
namespace Aggregate.Half
open Common Common.Ladder Classical Fips204 Fips204.Witness Fips204.Solver Finset Function Fips204.Witness.Under
open scoped ENNReal
set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
variable (μ : PMF (Rho × Mat)) (s : Relaxed.Forgery)
theorem st_le : let W : World := ⟨Bytes ⊕ Bytes, Solver.Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    W.stmsis65 (Relaxed.toStmsis W fun _ => pure ([], s)) ≤ 0.673 := by
  intro W
  have w (T : E.σ) (hT : Off T) : win E.answer (sample μ >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t => digest Under.hash (.of a t) [] >>= fun y =>
      challengeOf Under.hash y s.1 >>= fun c => pure (y.length = 64 ∧ size (centred s.2) ≤ 724481 ∧
        size (centred ((fun k => (523776 * (s.1 k).val : Fq)) - (a.2.app s.2 - scale c.2 t))) ≤ 724481)) T ≤
      2⁻¹ * (1 + 2897925 / 8380417) + 1 / 2 ^ 400 := by
    rw [win_sample_bind]
    refine mean_le _ fun a _ => ?_
    rw [win_sample_bind]
    refine le_trans (mean_mono _ (g' := fun t => 2⁻¹ * (1 + mean even fun c => ind (Both t c)) + 1 / 2 ^ 400) fun t _ => ?_) ?_
    · simp only [digest_eq, challengeOf_eq, LawfulMonad.bind_assoc, pure_bind]
      refine step (by rw [encode_length]; omega) hT fun o₁ _ h₁ =>
        step (by rw [List.append_nil, take_length _ (by omega)]; omega) h₁ fun o₂ _ h₂ =>
        step (by rw [List.length_append, Ladder.w1Encode_length]; omega) h₂ fun o₄ _ h₄ => ?_
      rw [Under.last (take_length _ (by omega)) h₄]
      exact (mean_mono _ fun _ _ => ind_mono fun h => h.2.2).trans (Fips204.Witness.Under.half ..)
    · rw [mean_add_const, mean_mul, mean_add, mean_const]
      exact add_le_add_left (mul_le_mul_right (add_le_add_right both_mean _) _) _
  have e : W.stmsis65 (Relaxed.toStmsis W fun _ => pure ([], s)) = _ :=
    (congrArg E.Pr (by simp only [Relaxed.toStmsis, LawfulMonad.bind_assoc, pure_bind]; rfl)).trans (pr_eq E _)
  refine e.le.trans ((ENNReal.toReal_mono (by finiteness) (mean_le E.start fun T hT => w T fun _ _ =>
    congrFun ((PMF.mem_support_pure_iff _ _).1 hT) _)).trans ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  generalize (1 : ℝ) / 2 ^ 400 = x at this
  norm_num at this ⊢
  linarith
theorem ml_le (hs : ¬ size (centred s.2) < 524288 - 196) :
    let W : World := ⟨Bytes ⊕ Bytes, Solver.Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    W.mlwe65 (Relaxed.toMlwe W fun _ => pure ([], s)) ≤ 0 := by
  intro W
  refine sub_nonpos.2 (le_of_eq_of_le ?_ (pr_nonneg _ _))
  simp only [pr_eq]
  rw [ENNReal.tsum_eq_zero.2 fun T => by
    rw [win_eq_zero _ fun r hr => ?_, mul_zero]
    simp only [Relaxed.toMlwe, Relaxed.accepts, pure_bind, mem_bind, mem_pure] at hr
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hr
    exact fun h => hs h.1]
  rfl
theorem underOne : UnderOne := by
  let b : Bound := ⟨256, 481, 336, 1000⟩
  obtain ⟨G, hG⟩ : ∃ G, Fips204.irregular G b + matrixFails G b < 1 / 1000 := by
    by_contra! h
    obtain ⟨D, hD⟩ := Under.covers fun x : Rho × Fin 6 × Fin 5 => List.ofFn x.1 ++ integerToBytes x.2.2 1 ++ integerToBytes x.2.1 1
    have t := typicalExpand b D 1008 (by decide) (by decide) fun rho r hr s hs => hD (rho, ⟨r, hr⟩, ⟨s, hs⟩)
    have u := ENNReal.toReal_mono (by finiteness) ((le_mean _ fun G _ => ENNReal.ofReal_le_ofReal (h G)).trans t)
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (by finiteness) (by finiteness)] at u
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at u
    have : (1 : ℝ) / 2 ^ 395 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    generalize (1 : ℝ) / 2 ^ 395 = x at this u
    norm_num at this u
    linarith
  refine ⟨G, ?_⟩
  intro b' W F
  have l := Proof.lossSize G b 0 0 Sizes.admits.2.1 (by norm_num) (by norm_num)
  let s : Relaxed.Forgery := algebraic ([], fun _ _ => 524092)
  have hs : ¬ size (centred s.2) < 524288 - 196 := by
    refine not_lt.2 (le_trans ?_ (Ladder.le_size _ ⟨0, by decide⟩))
    show _ ≤ (((524092 : ℤ) : Fq).valMinAbs).natAbs
    decide +kernel
  have a := st_le (matrixLaw G b) s
  have c := ml_le (matrixLaw G b) s hs
  have e : F = fun _ => pure ([], s) := rfl
  have : (1 : ℝ) / 2 ^ 126 ≤ 1 / 1000 := by norm_num
  rw [e]
  have a' : W.stmsis65 (Relaxed.toStmsis W fun _ => pure ([], s)) ≤ 0.673 := a
  have c' : W.mlwe65 (Relaxed.toMlwe W fun _ => pure ([], s)) ≤ 0 := c
  have l' : (stockLoss b'.tries 0 0 - 1 / 2 ^ 395 + Fips204.irregular G b') + loss G b' (0 + 4) 0 b'.tries ≤
    Fips204.irregular G b + matrixFails G b + 1 / 2 ^ 126 := l
  linarith

end Aggregate.Half
