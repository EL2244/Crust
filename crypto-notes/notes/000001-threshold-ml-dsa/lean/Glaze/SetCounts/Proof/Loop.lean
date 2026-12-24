import Glaze.SetCounts.Proof.Round
/-! # The pick loop -/
noncomputable section
namespace SetCounts
open Common Finset Function Classical
open scoped ENNReal

theorem sum_update {J Val : Type} [Fintype J] [Fintype Val] (j : J) (v : Val) (φ : (J → Val) → ℝ≥0∞) :
    ∑ y, φ (update y j v) = Fintype.card Val * ∑ y, if y j = v then φ y else 0 := by
  let e : (J → Val) × Val ≃ (J → Val) × Val := Involutive.toPerm (fun p => (update p.1 j p.2, p.1 j)) fun p => by simp
  calc _ = ∑ p : (J → Val) × Val, if (e p).1 j = v then φ (e p).1 else 0 := by
        have d (p) : (e p).1 = update p.1 j p.2 := rfl
        rw [Fintype.sum_prod_type]; simp [d]
    _ = ∑ p : (J → Val) × Val, if p.1 j = v then φ p.1 else 0 := e.sum_comp fun p => if p.1 j = v then φ p.1 else 0
    _ = _ := by rw [Fintype.sum_prod_type, mul_sum]; simp
theorem loop : Loop := fun n W J Val _ _ _ _ _ _ G ne pick v x hv hs => by
  intro both Hit π
  let K : ℝ≥0∞ := Fintype.card Val * #G / (Fintype.card W * Fintype.card J)
  have c {β : Type} [Fintype β] [Nonempty β] : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have g0 : (#G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 ne.card_pos.ne'
  have key (ψ : W × (J → Val) → ℝ≥0∞) : mean x.plain (fun r => if x.stop r.1 r.2 then ψ (r.1, r.2.2) else 0) = K * mean both fun r => ind (Hit r) * ψ r := by
    have a (w : W) : mean x.values (fun y => if x.stop w y then ψ (w, y.2) else 0) =
        Fintype.card Val * (if w ∈ G then mean (unif (J → Val)) fun y => ind (Hit (w, y)) * ψ (w, y) else 0) / Fintype.card J := by
      simp only [hv, mean_bind', mean_pure', mean_unif, hs]
      congr 1
      by_cases m : w ∈ G
      swap; · simp [m]
      have u (j : J) := sum_update j v fun y => if pick w y = some j then ψ (w, y) else 0
      simp only [m, true_and, if_true, u, div_eq_mul_inv, ← sum_mul, ← mul_sum, mul_assoc]
      rw [sum_comm]
      congr 2
      refine sum_congr rfl fun y _ => ?_
      cases e : pick w y with
      | none => simp [Hit, e, ind]
      | some j => rw [sum_eq_single j (fun i _ ne => by simp [ne.symm]) (by simp)]; simp [Hit, e, ind]
    have b : mean both (fun r => ind (Hit r) * ψ r) = (#G : ℝ≥0∞)⁻¹ * ∑ w, if w ∈ G then mean (unif (J → Val)) fun y => ind (Hit (w, y)) * ψ (w, y) else 0 := by
      simp only [both, mean_bind', mean_pure']
      rw [mean, tsum_fintype, mul_sum]
      exact sum_congr rfl fun w _ => by rw [PMF.uniformOfFinset_apply]; split_ifs <;> simp
    rw [mean_plain, b]
    simp only [a, K, div_eq_mul_inv, ← sum_mul, ← mul_sum, ENNReal.mul_inv (.inl (c (β := W))) (.inl (ENNReal.natCast_ne_top _))]
    generalize (∑ w : W, (_ : ℝ≥0∞)) = S
    calc _ = Fintype.card Val * S * (Fintype.card J : ℝ≥0∞)⁻¹ * (many W)⁻¹ * (#G * (#G : ℝ≥0∞)⁻¹) := by rw [ENNReal.mul_inv_cancel g0 (ENNReal.natCast_ne_top _), mul_one]
      _ = _ := by ring
  have one : x.plain.toOuterMeasure {r | x.stop r.1 r.2} = K * π := by
    have := key fun _ => 1
    simp only [mul_one, mean_ind] at this
    rw [← mean_ind]; exact this
  refine ⟨by rw [one]; simp only [K, div_eq_mul_inv]; ring, fun h => ext_mean fun ψ => ?_⟩
  have k0 : K ≠ 0 := ENNReal.div_ne_zero.2 ⟨mul_ne_zero c g0, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)⟩
  have top : K * π ≠ ⊤ := by rw [← one, ← mean_ind]; exact mean_ind_ne_top _ _
  rw [← ENNReal.mul_right_inj (mul_ne_zero k0 h) top, mean_map, mul_assoc K π (mean (given both Hit) ψ), mul_mean_given, ← one, mul_mean_given, key]
  exact congrArg _ (mean_congr _ fun r _ => by by_cases h : Hit r <;> simp [ind, h])
end SetCounts
