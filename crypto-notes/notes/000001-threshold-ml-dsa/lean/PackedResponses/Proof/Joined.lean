import PackedResponses.Proof.Whole
/-! # The new games of Theorem 1, joined -/
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
open scoped ENNReal

theorem joined_claim : Joined := by
  intro P _ _ ρ h L G s share m st d γ γ0 hd hs α B q n hq hn real middle ideal
  have cl t := classLemma ρ.p₁ (three_le h) (d t).S (d t).u (hd t).1
  have pos t k : 0 < classMass ρ.p₁ (d t).S (d t).u k := by
    linarith [(abs_lt.1 ((cl t).2.1 k)).1, le_421.2, show (0.9331 : ℝ) / 2 ^ 42 < 1 by norm_num]
  have ne t k : (plain (d t).S (d t).u).toOuterMeasure {b | res ρ.p₁ b.1 = k} ≠ 0 := by
    rw [event_toReal]
    exact (ENNReal.ofReal_pos.2 (div_pos (pos t k) (pow_pos (Nat.cast_pos.2 (NeZero.pos _)) _))).ne'
  have kp t : mean (classed ρ.p₁ (d t).S (d t).u) (d t).g ≠ 0 := fun e => by
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 γ0) (hd t).2.2).ne' ?_
    rw [mean, ENNReal.tsum_eq_zero] at e ⊢
    intro y
    have := e y
    rw [classed_apply _ (pos t), mul_right_comm, mul_eq_zero] at this
    exact this.resolve_right (ENNReal.ofReal_pos.2 (one_div_pos.2 (pos t _))).ne'
  have first : statDist real middle ≤ q / 2 ^ 256 := by
    have : real = (each m fun t => kept (classed ρ.p₁ (d t).S (d t).u) (d t).g).bind fun y =>
        G.seeded (secrets G s share st y) (opened G st B y) := by
      simp only [real, protocol, onClass]
      rw [bayes _ (classes_uniform G st h) (fun t => plain (d t).S (d t).u) (fun b => res ρ.p₁ b.1) ne,
        kept_bind (g := fun y : Fin m → Pair => ∏ t, (d t).g (y t)) _ _ (fun y => prod_le_one' fun t _ => (hd t).2.1 _) (by
          rw [Gauss.mean_each_prod]; exact prod_ne_zero_iff.2 fun t _ => kp t), PMF.bind_bind, ← kept_each _ (fun t => (hd t).2.1) kp]
      refine congrArg _ (funext fun y => ?_)
      rw [PMF.monad_map_eq_map, PMF.bind_map]
      exact congrArg (fun E => (given (unif (Whole L)) E).bind _) (funext fun w => propext (onClass_iff G s share st y _).symm)
    rw [this]
    exact statDist_bind_right _ fun y _ => locks P ρ h L G (secrets G s share st y) hs α _ q (opened_calls G st B y hq)
  have c0 : 0 ≤ cost γ := by unfold cost; positivity
  have second : renyi (2 ^ 14) middle ideal ≤ .ofReal (Real.exp ((2 ^ 14 - 1) * (n * cost γ))) := by
    have a1 : (1 : ℝ) < 2 ^ 14 := by norm_num
    simp only [middle, ideal, simulation_eq]
    refine renyi_bind_right a1 _ fun φ _ => renyi_bind_right a1 _ fun r _ => (renyi_map a1 ..).trans ?_
    have := opened_renyi a1 (whole G s share st φ r) (fun u t => t ∈ u.1) _ Sum.isRight _ _
      (fun t => (cl t).2.2.2.2 _ γ (hd t).2.1 γ0 (hd t).2.2) (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity)))
      (whole_step G s share st φ r) B n hn (∅, fun _ => none, []) (by simp) fun _ => 0
    simp only [notMem_empty, if_false] at this
    rwa [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_left_comm] at this
  refine ⟨first, second, fun E => (event_le_add_statDist real middle E).trans ?_⟩
  rw [add_comm]
  refine add_le_add first ?_
  have := (event_le_renyi (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top second) E).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow second (by norm_num)) _)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (event_ne_top _ _))) this).trans ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_mul,
    one_div]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have : 0 ≤ n * cost γ := by positivity
  nlinarith
end PackedResponses.Proof
