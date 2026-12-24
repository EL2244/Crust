import Sylvanite.Spec.Math.Projection.Defs

/-!
# Moment generating functions of Bin_1 projections
-/

namespace Sylvanite.Math.Renyi

open Real Finset Projection MeasureTheory

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {e : Ω → ℤ}

theorem sum_bin1 (he : IsBin1 e) (g : ℤ → ℝ) :
    ∑ ω, g (e ω) = Fintype.card Ω * (g 0 / 2 + g 1 / 4 + g (-1) / 4) := by
  classical
  have h0 := he.zero; have h1 := he.pos; have h2 := he.neg
  have hd : ∀ {u v : ℤ}, u ≠ v →
      Disjoint (univ.filter fun ω => e ω = u) (univ.filter fun ω => e ω = v) := fun huv => by
    rw [disjoint_filter]; intro ω _ h h'; exact huv (h ▸ h')
  have hd3 : Disjoint ((univ.filter fun ω => e ω = 0) ∪ (univ.filter fun ω => e ω = 1))
      (univ.filter fun ω => e ω = -1) := by
    rw [disjoint_union_left]; exact ⟨hd (by decide), hd (by decide)⟩
  have hu : (univ.filter fun ω => e ω = 0) ∪ (univ.filter fun ω => e ω = 1) ∪
      (univ.filter fun ω => e ω = -1) = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd3, card_union_of_disjoint (hd (by decide))]
    omega
  have hs : ∀ u : ℤ, ∑ ω ∈ univ.filter (fun ω => e ω = u), g (e ω) =
      #{ω | e ω = u} * g u := fun u => by
    rw [sum_congr rfl (g := fun _ => g u) fun ω h => by rw [(mem_filter.1 h).2]]
    simp
  rw [← hu, sum_union hd3, sum_union (hd (by decide)), hs, hs, hs]
  have h0' : (2 : ℝ) * #{ω | e ω = 0} = Fintype.card Ω := by exact_mod_cast h0
  have h1' : (4 : ℝ) * #{ω | e ω = 1} = Fintype.card Ω := by exact_mod_cast h1
  have h2' : (4 : ℝ) * #{ω | e ω = -1} = Fintype.card Ω := by exact_mod_cast h2
  linear_combination (g 0 / 2) * h0' + (g 1 / 4) * h1' + (g (-1) / 4) * h2'

theorem sum_exp_bin1_le (he : IsBin1 e) (x : ℝ) :
    ∑ ω, exp (x * e ω) ≤ Fintype.card Ω * exp (x ^ 2 / 4) := by
  rw [sum_bin1 he fun z => exp (x * z)]
  gcongr
  have h := cosh_le_exp_half_sq (x / 2)
  have hc := cosh_two_mul (x / 2)
  have hs := cosh_sq (x / 2)
  have hx : cosh x = (exp x + exp (-x)) / 2 := cosh_eq x
  rw [show 2 * (x / 2) = x by ring] at hc
  have h2 : cosh (x / 2) ^ 2 ≤ exp (x ^ 2 / 4) := by
    calc _ ≤ exp ((x / 2) ^ 2 / 2) ^ 2 := by gcongr
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [Int.cast_zero, mul_zero, exp_zero, Int.cast_one, mul_one, Int.cast_neg, mul_neg]
  linarith

/-- A row is sub-Gaussian with variance proxy `‖s‖² / 2`. -/
theorem sum_exp_row_le (he : IsBin1 e) (s : ι → ℝ) (θ : ℝ) :
    ∑ r : ι → Ω, exp (θ * ∑ j, e (r j) * s j) ≤
      Fintype.card (ι → Ω) * exp (θ ^ 2 * (∑ j, s j ^ 2) / 4) := by
  have h1 : ∀ r : ι → Ω, exp (θ * ∑ j, e (r j) * s j) = ∏ j, exp (θ * s j * e (r j)) := fun r => by
    rw [← exp_sum, mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun j ω => exp (θ * s j * e ω)]
  calc _ ≤ ∏ j : ι, (Fintype.card Ω * exp ((θ * s j) ^ 2 / 4)) :=
        prod_le_prod₀ (fun j _ => by positivity) fun j _ => sum_exp_bin1_le he _
    _ = _ := by
      rw [prod_mul_distrib, ← exp_sum]
      simp only [prod_const, card_univ, Fintype.card_pi, Nat.cast_pow]
      congr 2
      rw [mul_sum, sum_div]; exact sum_congr rfl fun j _ => by ring

theorem integrable_exp_quad (b : ℝ) : Integrable fun g : ℝ => exp (-g ^ 2 + 2 * b * g) := by
  have := ((integrable_exp_neg_mul_sq (b := 1) one_pos).comp_sub_right b).const_mul (exp (b ^ 2))
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [← exp_add]; congr 1; ring

theorem integral_exp_quad (b : ℝ) :
    ∫ g : ℝ, exp (-g ^ 2 + 2 * b * g) = √π * exp (b ^ 2) := by
  have h := integral_sub_right_eq_self (μ := volume) (fun g : ℝ => exp (-1 * g ^ 2)) b
  rw [integral_gaussian, div_one] at h
  rw [← h, ← integral_mul_const]
  congr 1; ext g; rw [← exp_add]; congr 1; ring

/-- `E exp (l ⟨r, s⟩²) ≤ (1 - l S) ^ (-1/2)` for `‖s‖² ≤ S`. -/
theorem sum_exp_sq_row_le (he : IsBin1 e) (s : ι → ℝ) {l S : ℝ} (hl : 0 ≤ l)
    (hs : ∑ j, s j ^ 2 ≤ S) (hlS : l * S < 1) :
    ∑ r : ι → Ω, exp (l * (∑ j, e (r j) * s j) ^ 2) ≤
      Fintype.card (ι → Ω) / √(1 - l * S) := by
  have hπ : 0 < √π := sqrt_pos.2 pi_pos
  have hb : 0 < 1 - l * S := by linarith
  refine le_of_mul_le_mul_left ?_ hπ
  have h1 : ∀ r : ι → Ω, √π * exp (l * (∑ j, e (r j) * s j) ^ 2) =
      ∫ g : ℝ, exp (-g ^ 2 + 2 * (√l * ∑ j, e (r j) * s j) * g) := fun r => by
    rw [integral_exp_quad, mul_pow, sq_sqrt hl]
  rw [mul_sum]
  simp only [h1]
  rw [← integral_finsetSum _ fun r _ => integrable_exp_quad _]
  calc _ ≤ ∫ g : ℝ, Fintype.card (ι → Ω) * exp (-(1 - l * S) * g ^ 2) := by
        refine integral_mono (integrable_finsetSum _ fun r _ => integrable_exp_quad _)
          ((integrable_exp_neg_mul_sq hb).const_mul _) fun g => ?_
        have h2 := sum_exp_row_le he s (2 * √l * g)
        have h3 : ∀ r : ι → Ω, exp (-g ^ 2 + 2 * (√l * ∑ j, e (r j) * s j) * g) =
            exp (-g ^ 2) * exp (2 * √l * g * ∑ j, e (r j) * s j) := fun r => by
          rw [← exp_add]; congr 1; ring
        simp only [h3, ← mul_sum]
        calc _ ≤ exp (-g ^ 2) * (Fintype.card (ι → Ω) *
              exp ((2 * √l * g) ^ 2 * (∑ j, s j ^ 2) / 4)) := by gcongr
          _ = Fintype.card (ι → Ω) * exp (-g ^ 2 + l * (∑ j, s j ^ 2) * g ^ 2) := by
            rw [exp_add, mul_pow, mul_pow, sq_sqrt hl]; ring_nf
          _ ≤ _ := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl) (sq_nonneg g)]
    _ = _ := by
      rw [integral_const_mul, integral_gaussian, sqrt_div pi_pos.le]; ring

/-- `E exp (l ‖R s‖²) ≤ (1 - l S) ^ (-k/2)` for a Bin_1 matrix with `k` rows. -/
theorem sum_exp_sq_le (he : IsBin1 e) (s : ι → ℝ) {l S : ℝ} (hl : 0 ≤ l)
    (hs : ∑ j, s j ^ 2 ≤ S) (hlS : l * S < 1) :
    ∑ ρ : κ → ι → Ω, exp (l * ∑ i, (∑ j, e (ρ i j) * s j) ^ 2) ≤
      Fintype.card (κ → ι → Ω) * (1 / √(1 - l * S)) ^ Fintype.card κ := by
  simp only [mul_sum _ _ l, exp_sum]
  rw [← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) fun (_ : κ) (r : ι → Ω) => exp (l * (∑ j, e (r j) * s j) ^ 2)]
  calc _ ≤ ∏ _i : κ, (Fintype.card (ι → Ω) / √(1 - l * S)) :=
        prod_le_prod₀ (fun j _ => by positivity) fun j _ => sum_exp_sq_row_le he s hl hs hlS
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fun (α := κ), Nat.cast_pow, ← mul_pow, mul_one_div]

end Sylvanite.Math.Renyi
