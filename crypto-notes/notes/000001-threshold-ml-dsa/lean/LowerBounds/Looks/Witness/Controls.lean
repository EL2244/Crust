import LowerBounds.Looks.Witness.Met
/-! # Conditions that cannot be dropped -/
noncomputable section
namespace LowerBounds.Looks.Witness
open Finset
open scoped BigOperators InnerProductSpace

/-- A key at 17 of 25 on groups of nine, with weights at all places. -/
def wide : Lists :=
  ([862801 / 10000, 143283 / 1000, 917849 / 1000, 488211 / 500, 133331 / 100, 45407 / 50, 214327 / 500, 57149 / 500,
    134859 / 10000],
      [[75389887 / 1406250000], [1936949921 / 90000000000, 6725521 / 1250000000], [1771163017 / 630000000000,
        599721 / 2500000000, 2640229 / 10000000000], [1464054407 / 630000000000, 298901 / 2500000000,
        86011 / 2500000000, 867053 / 10000000000], [120860333 / 78750000000, 522259 / 10000000000, 20739 / 2500000000,
        24253 / 5000000000, 214369 / 10000000000], [1301684633 / 630000000000, 467737 / 10000000000,
        48559 / 10000000000, 13987 / 10000000000, 14381 / 10000000000, 95323 / 10000000000], [102393433 / 25200000000,
        294491 / 5000000000, 41127 / 10000000000, 7357 / 10000000000, 3443 / 10000000000, 701 / 1250000000,
        50999 / 10000000000], [1285038521 / 90000000000, 60019 / 500000000, 27221 / 5000000000, 6479 / 10000000000,
        1753 / 10000000000, 319 / 2500000000, 753 / 2500000000, 35843 / 10000000000], [1285050671 / 11250000000,
        265059 / 625000000, 5639 / 500000000, 8791 / 10000000000, 1519 / 10000000000, 121 / 2000000000,
        653 / 10000000000, 131 / 625000000, 3189 / 1000000000]])

theorem wide_fits : wide.1.length = 9 ∧ (∀ z ∈ Icc 1 wide.1.length, 0 < wide.α z) ∧ wide.cost 25 17 9 ≤ 1 ∧
    (∀ t ∈ levels 25 17, wide.share (Icc 1) 25 17 9 t = 1) ∧ wide.variance (Icc 1) 25 17 9 < 2.378 := by decide +kernel

theorem all_places {N h : ℕ} {K : Numbers} {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    {c ∈ K.copies N h | i ∈ c.2} = {c ∈ K.copies N h | i ∈ c.2 ∧ #(c.1 ∩ S) ∈ Icc 1 #c.1} :=
  filter_congr fun _ hc => ⟨fun a => ⟨a, mem_Icc.2 ⟨card_pos.2 ⟨i, mem_inter.2 ⟨(mem_windows (mem_copies.1 hc).2).1 a, hi⟩⟩,
    card_le_card inter_subset_left⟩⟩, And.left⟩

/-- **Control: the places.** At 17 of 25 on groups of nine, let sets of all sizes serve several signers, so that a rest reads each
copy whose window holds its signer. Some key has copies within the budget and exact sums against each coalition, and its
rests have a variance under 2.378, where the table gives 2.397. -/
theorem control_places : ∃ K : Numbers, K.top = 9 ∧ (∀ z ∈ Icc 1 K.top, 0 < K.α z) ∧
    ∑ z ∈ Icc 1 K.top, (25 - 17 + 1).choose z * ω 9 z / K.α z ≤ 1 ∧ ∀ S : Sets 25 17, ∀ i ∈ S.1,
      (∀ U : Sets 25 (17 - 1), i ∉ U.1 →
        #(S.1 \ U.1) * ∑ c ∈ K.copies 25 9 with i ∈ c.2 ∧ Disjoint c.1 U.1, K.γ #c.1 #(c.1 ∩ S.1) = 1) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (n : Finset (Fin 25) × Finset (Fin 25) → E), 0 < ρ →
        K.Drawn 9 ρ n → ‖∑ c ∈ K.copies 25 9 with i ∈ c.2, K.γ #c.1 #(c.1 ∩ S.1) • n c‖ ^ 2 < 2.378 * ρ ^ 2 := by
  obtain ⟨top, pos, cost, exact, var⟩ := wide_fits
  refine ⟨wide.numbers, top, wide.cast_pos pos, by rw [Lists.cast_cost]; exact_mod_cast cost, fun S i hi => ?_⟩
  have all := all_places (K := wide.numbers) (h := 9) hi
  refine ⟨fun U hU => ?_, fun E _ _ ρ n hρ hn => ?_⟩
  · rw [← filter_filter, all, sum_missing (pl := Icc 1) (by norm_num) (fun _ _ => Subset.rfl) hi hU]
    simp only [mul_comm (Nat.cast (inner _ _ _ _ _ _))]
    rw [Lists.cast_share, exact _ (level_mem (by norm_num) S U), Rat.cast_one]
  · rw [all, norm_places (pl := Icc 1) (by norm_num) hn (fun _ _ => Subset.rfl) hi, Lists.cast_variance, mul_comm]
    refine mul_lt_mul_of_pos_right (((Rat.cast_lt (K := ℝ)).2 var).trans_le (by norm_num)) (by positivity)

theorem short_fits : (∀ z ∈ Icc 1 8, formQ 25 17 9 z (fun t => 2 * (-1) ^ (t + 1) * Nat.choose 9 t) = 0) ∧
    3.9 ≤ valueQ 25 17 (fun t => 2 * (-1) ^ (t + 1) * Nat.choose 9 t) 0.000001 := by decide +kernel

/-- **Control: all sizes.** At 17 of 25 on groups of nine and `r = 10⁻⁶`, a vector `g` meets `gᵀ G_z g ≤ 1` at all sizes but the
largest, and its value lies over the variance of each rest of a key that meets the budget. -/
theorem control_gram : ∃ (K : Numbers) (g : ℕ → ℝ), K.Budget 25 17 9 (fun t => sets 25 17 t / (t * (0.000001 : ℚ))) ∧
    (∀ z ∈ Icc 1 8, ∑ t ∈ levels 25 17, ∑ t' ∈ levels 25 17, g t * gram 25 17 9 z t t' * g t' ≤ 1) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (n : Finset (Fin 25) × Finset (Fin 25) → E)
      (S : Sets 25 17), ∀ i ∈ S.1, 0 < ρ → K.Drawn 9 ρ n →
      ‖K.rest 9 n S i‖ ^ 2 < ρ ^ 2 * bound 25 17 g fun t => sets 25 17 t / (t * (0.000001 : ℚ)) := by
  obtain ⟨K, -, hB, -, var⟩ := tight 17 25 9 [2.397, 2.241, 1.635, 1.032, 0.761] (by simp [groupRows]) 0.000001 2.397 (by simp [columns])
  refine ⟨K, fun t => (2 * (-1) ^ (t + 1) * Nat.choose 9 t : ℚ), hB, fun z hz => ?_, fun E _ _ ρ n S i hi hρ hn => ?_⟩
  · rw [cast_form 25 17 9 z fun t => 2 * (-1) ^ (t + 1) * Nat.choose 9 t, short_fits.1 z hz]; norm_num
  · rw [cast_value 25 17 fun t => 2 * (-1) ^ (t + 1) * Nat.choose 9 t, mul_comm]
    refine (var E ρ n S i hi hn).trans_lt (mul_lt_mul_of_pos_right ?_ (by positivity))
    exact lt_of_lt_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 short_fits.2)

/-- The exact key on groups of nine with all variances halved. -/
def halved : Lists := ((keyAt 17 9 0.000001).1.map (· / 2), (keyAt 17 9 0.000001).2)

theorem halved_fits : halved.1.length = 9 ∧ (∀ z ∈ Icc 1 halved.1.length, 0 < halved.α z) ∧
    (∀ t ∈ levels 25 17, halved.share (places 9) 25 17 9 t = 1) ∧ halved.variance (places 9) 25 17 9 ≤ 1.2 := by decide +kernel

/-- **Control: both terms of the budget.** At 17 of 25 on groups of nine, rests of 0 meet the budget with no term for the looks,
and rests with exact sums and a variance of at most 1.2 meet it with no term for the copies. -/
theorem control_budget :
    (∃ K : Numbers, K.top = 9 ∧ (∀ z ∈ Icc 1 K.top, 0 < K.α z) ∧ ∑ z ∈ Icc 1 K.top, (25 - 17 + 1).choose z * ω 9 z / K.α z ≤ 1 ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : Finset (Fin 25) × Finset (Fin 25) → E) (S : Sets 25 17)
        (i : Fin 25), K.rest 9 n S i = 0) ∧
    ∃ K : Numbers, K.top = 9 ∧ (∀ z ∈ Icc 1 K.top, 0 < K.α z) ∧ (∀ t ∈ levels 25 17, K.gap 25 17 9 t = 0) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (n : Finset (Fin 25) × Finset (Fin 25) → E)
        (S : Sets 25 17), ∀ i ∈ S.1, K.Drawn 9 ρ n → ‖K.rest 9 n S i‖ ^ 2 ≤ 1.2 * ρ ^ 2 := by
  obtain ⟨K, a, b, c, -⟩ := control_places
  obtain ⟨top, pos, exact, var⟩ := halved_fits
  refine ⟨⟨{ K with γ := 0 }, a, b, c, fun E _ _ n S i => by simp [Numbers.rest]⟩, halved.numbers, top, halved.cast_pos pos,
    fun t ht => by rw [Lists.cast_gap, exact t ht, sub_self, Rat.cast_zero], fun E _ _ ρ n S i hi hn => ?_⟩
  rw [norm_rest (by norm_num) hn hi, Lists.cast_variance, mul_comm]
  exact mul_le_mul_of_nonneg_right (((Rat.cast_le (K := ℝ)).2 var).trans (by norm_num)) (sq_nonneg ρ)

/-- **Control: values lie in the views.** At 17 of 25, if the key must keep its deviation against the looks alone, as when views
need not hold the values, then exact looks allow a mean variance of 1/289. -/
theorem control_seen : ∃ X : Sharing ℝ 25 17, (∀ S U, X.noise S U = 0) ∧
    (∀ U, ∀ w ∈ Submodule.span ℝ (Set.range fun S => X.miss S + X.noise S U), 1 ≤ ‖X.key - w‖) ∧ X.mean ≤ 1 / 289 := by
  let X : Sharing ℝ 25 17 :=
    { key := 1, view := fun _ => ⊤, value := fun _ _ => 1 / 17, noise := 0, value_seen := fun _ _ _ _ _ => trivial
      fresh_secrets := fun _ _ => by simp, fresh_looks := fun _ _ _ _ => by simp }
  refine ⟨X, fun _ _ => rfl, fun U w hw => ?_, expect_le_of (by norm_num) fun _ _ => by norm_num [X]⟩
  have : Submodule.span ℝ (Set.range fun S => X.miss S + X.noise S U) ≤ ⊥ := Submodule.span_le.2 (by
    rintro _ ⟨S, rfl⟩
    simp [X, Sharing.miss, S.2])
  simp [X, Submodule.mem_bot ℝ |>.1 (this hw)]

/-- **Control: the bound on the noise.** At 17 of 25, with no bound on the noise of the looks, values of 0 keep a deviation of 1. -/
theorem control_blur : ∃ X : Sharing (Space 25 17) 25 17, X.Keeps 1 ∧ ∀ S i, X.value S i = 0 := by
  obtain ⟨X, n, -, e, -, keep⟩ := exists_sharing (N := 25) (T := 17) (h := 1) (K := ⟨1, fun _ => 18, 0⟩) (Λ := fun _ => 1 / 18)
    (v := fun t => 18 * sets 25 17 t) le_rfl (by norm_num) (by norm_num) le_rfl
    ⟨by norm_num, fun _ _ => by norm_num, by norm_num [Numbers.gap, levels, ω]⟩
    fun t _ => ⟨by positivity, Or.inr (le_of_eq (by ring))⟩
  exact ⟨X, keep, fun S i => by simp [e, Numbers.rest]⟩

end LowerBounds.Looks.Witness
