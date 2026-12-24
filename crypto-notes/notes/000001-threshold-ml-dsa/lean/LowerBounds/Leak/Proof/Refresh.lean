import LowerBounds.Leak.Statement.Refresh
import LowerBounds.Leak.Proof.Average
/-! # Refreshed short shares

With the missed party uniform, the gap between `s / T` and the missed share has mean 0, whatever the shares are. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
variable {St α β : Type} {T n : ℕ}

theorem mean_unif [Fintype β] [Nonempty β] (f : β → ℝ) (h : ∀ b, 0 ≤ f b) :
    mean (unif β) (fun b => ENNReal.ofReal (f b)) = ENNReal.ofReal ((∑ b, f b) / Fintype.card β) := by
  have hc : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [mean, tsum_fintype, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_sum_of_nonneg fun b _ => h b,
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, mul_sum]
  simp

theorem refresh_side [NeZero T] (P : Signer St α (Fin T)) (share : α → Fin T → Fin n → ℝ) (s : Fin n → ℤ) {v B : ℝ}
    (hT : 2 ≤ T) (hv : 0 < v) (hs : ∀ a i, ∑ j, share a j i = s i) (hB : ∀ a j i, |share a j i| ≤ B)
    (h2 : ∀ a i, ∑ j, share a j i ^ 2 ≤ T * v) (hB0 : 0 ≤ B) (i : Fin n) (E : ℕ) (st : St) {σ : ℝ} (hσ : |σ| = 1) :
    (P.run (unif (Fin T)) E st).toOuterMeasure
        {L | E * (1 - 1 / T : ℝ) / 2 ≤ σ * (L.map fun p => (s i : ℝ) / T - share p.1 p.2 i).sum} ≤
      ENNReal.ofReal (Real.exp (-(E * (1 - 1 / T) ^ 2) / (8 * v + 4 * B))) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  set ρ : ℝ := 1 - 1 / T with hρ
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith [one_div_pos.2 hT0]
  have hρ0 : 0 ≤ ρ := by rw [hρ, sub_nonneg, div_le_one hT0]; linarith
  have hD : 0 < 8 * v + 4 * B := by positivity
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  set θ : ℝ := 4 * ρ / (8 * v + 4 * B) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set m : ℝ := 8 * B / (8 * v + 4 * B) with hm
  have hm2 : 2 - m = 16 * v / (8 * v + 4 * B) := by rw [hm]; field_simp; ring
  have hm2' : 0 < 2 - m := by rw [hm2]; positivity
  rw [neg_div]
  refine tail P _ (fun p => θ * σ * ((s i : ℝ) / T - share p.1 p.2 i) - ρ ^ 2 / (8 * v + 4 * B)) (fun st => ?_) E st _ _ ?_
  · refine (mean_mono _ fun p _ => ?_).trans (mean_const _ 1).le
    rw [mean_unif _ fun _ => (Real.exp_pos _).le, Fintype.card_fin, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.exp_sub, ← sum_div]
    rw [div_le_one hT0, div_le_iff₀ (Real.exp_pos _)]
    have hsB : |(s i : ℝ) / T| ≤ B := by
      rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0, ← hs p.1 i]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hB p.1 j i).trans (by simp [mul_comm]))
    have h1 : ∀ j, Real.exp (θ * σ * ((s i : ℝ) / T - share p.1 j i)) ≤ 1 + θ * σ * ((s i : ℝ) / T - share p.1 j i) +
        θ ^ 2 / (2 - m) * ((s i : ℝ) / T - share p.1 j i) ^ 2 := fun j => by
      refine (exp_le_quad (m := m) ?_ (by linarith)).trans (le_of_eq (by rw [mul_pow, mul_pow, hσ2]; ring))
      rw [abs_mul, abs_mul, hσ, mul_one, abs_of_nonneg hθ0]
      have h3 : |(s i : ℝ) / T - share p.1 j i| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB p.1 j i])
      refine (mul_le_mul_of_nonneg_left h3 hθ0).trans ?_
      rw [hθ, hm, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hD.le
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    have h4 : ∑ j, ((s i : ℝ) / T - share p.1 j i) = 0 := by
      rw [sum_sub_distrib, hs]; simp; field_simp; ring
    have h5 : ∑ j, ((s i : ℝ) / T - share p.1 j i) ^ 2 ≤ T * v := by
      have e : ∑ j, ((s i : ℝ) / T - share p.1 j i) ^ 2 = ∑ j, share p.1 j i ^ 2 - (s i : ℝ) ^ 2 / T := by
        simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]; simp; field_simp; ring
      rw [e]; linarith [h2 p.1 i, div_nonneg (sq_nonneg (s i : ℝ)) hT0.le]
    have h6 : θ ^ 2 / (2 - m) * (T * v) = T * (ρ ^ 2 / (8 * v + 4 * B)) := by rw [hm2, hθ]; field_simp; ring
    have h7 := mul_le_mul_of_nonneg_left h5 (div_nonneg (sq_nonneg θ) hm2'.le)
    have h8 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ρ ^ 2 / (8 * v + 4 * B))) hT0.le
    simp only [sum_add_distrib, ← mul_sum, h4, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · intro L h hn
    rw [sum_map_sub, hn, List.sum_map_mul_left, mul_assoc]
    refine le_trans (le_of_eq ?_) (sub_le_sub_right (mul_le_mul_of_nonneg_left h hθ0) _)
    rw [hθ]; field_simp; ring

theorem refresh : Refresh := by
  intro T n E _ v B St α P st share s hT hE hv hs hB h2
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  by_cases hB0 : 0 ≤ B
  · have := prob_union (P.run (unif (Fin T)) E st) {L | pooled share L ≠ s} _ _ _ (Real.exp_pos _).le ?_
      (fun i => refresh_side P share s hT hv hs hB h2 hB0 i E st (σ := 1) abs_one)
      (fun i => refresh_side P share s hT hv hs hB h2 hB0 i E st (σ := -1) (by simp))
    · simpa using this
    intro L hL hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨i, ?_⟩
    have hn := length_of_mem_run P _ E st L hL
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_or, not_le] at hc
    apply hi
    have e : (L.map fun p => ∑ j ∈ univ.erase p.2, share p.1 j i).sum =
        (L.map fun p => (s i : ℝ) / T - share p.1 p.2 i).sum + E * ((1 - 1 / T) * s i) := by
      rw [← sub_eq_iff_eq_add, ← hn, ← sum_map_sub]
      refine congrArg _ (List.map_congr_left fun p _ => ?_)
      rw [sum_erase_eq_sub (mem_univ _), hs]; ring
    have hρ : (0 : ℝ) < T - 1 := by linarith
    have e2 : ∀ x : ℝ, T / (T - 1) * (x + E * ((1 - 1 / T) * s i)) / E = s i + x / (E * (1 - 1 / T)) := fun x => by
      field_simp; ring
    have hp : (0 : ℝ) < E * (1 - 1 / T) := mul_pos hE' (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
    rw [pooled, hn, e, e2, round_eq_iff, Set.mem_Ico]
    constructor
    · rw [← sub_le_iff_le_add', le_div_iff₀ hp]; linarith [hc.2]
    · rw [add_lt_add_iff_left, div_lt_iff₀ hp]; linarith [hc.1]
  · refine (prob_le_mean _ _ (fun _ => 0) fun L hL hne => ?_).trans (by simp [mean])
    obtain ⟨i, -⟩ := Function.ne_iff.1 hne
    have hn := length_of_mem_run P _ E st L hL
    obtain ⟨p, -⟩ := List.exists_mem_of_length_pos (hn ▸ hE)
    exact absurd ((abs_nonneg _).trans (hB p.1 p.2 i)) hB0

end LowerBounds.Leak
