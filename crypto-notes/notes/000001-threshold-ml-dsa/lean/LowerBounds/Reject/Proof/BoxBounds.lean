import LowerBounds.Reject.Proof.Box
/-! # Boxes: FIPS 204's own test, and widths that add up -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

theorem boxFactor_fips : boxFactor (T := 1) (fun _ => 524288) (fun _ => 4) = (1048183 : ℝ≥0∞) / 1048576 := by
  unfold boxFactor
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  simp only [Equiv.funUnique_symm_apply, Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one, uniqueElim_const]
  have e : ∀ t : ℤ, (if (-((524288 : ℕ) : ℤ) + 1 + 49 * ((4 : ℕ) : ℤ) ≤ t ∧ t ≤ ((524288 : ℕ) : ℤ) - 49 * ((4 : ℕ) : ℤ)) ∧ |t| < 524092 then
      (((2 * 524288 : ℕ) : ℝ≥0∞))⁻¹ else 0) = (((2 * 524288 : ℕ) : ℝ≥0∞))⁻¹ *
        (if -524091 ≤ t ∧ t ≤ 524091 then 1 else 0) := by
    intro t
    have : ((-((524288 : ℕ) : ℤ) + 1 + 49 * ((4 : ℕ) : ℤ) ≤ t ∧ t ≤ ((524288 : ℕ) : ℤ) - 49 * ((4 : ℕ) : ℤ)) ∧ |t| < 524092) ↔
        (-524091 ≤ t ∧ t ≤ 524091) := by
      rw [abs_lt]; push_cast; omega
    by_cases h : -524091 ≤ t ∧ t ≤ 524091
    · rw [if_pos (this.2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, tsum_interval, show ((524091 : ℤ) + 1 - -524091).toNat = 1048183 by rfl,
    div_eq_mul_inv, mul_comm]
  norm_num

theorem fips_keyFree (c : Fin 256 → ℤ) (hc : IsChallenge c) : KeyFree (fipsParty c) (fipsTest c) := by
  intro j x _
  let K : Vec 5 ℤ → ℝ≥0∞ := fun z =>
    if update (responses (fipsParty c) x) j z ∈ (Verifies : Set (Fin 1 → Vec 5 ℤ)) then 1 else 0
  refine ⟨fun z => K z * (boxParty c (boxInt 5 (-4) 8) 524288).envelope z, fun u hu => funext fun z => ?_⟩
  change (boxParty c (boxInt 5 (-4) 8) 524288).shown (fun y => fipsTest c (update x j y)) u z = K z * (boxParty c (boxInt 5 (-4) 8) 524288).envelope z
  have h1 : (boxParty c (boxInt 5 (-4) 8) 524288).shown (fun y => fipsTest c (update x j y)) u z
      = K z * (boxParty c (boxInt 5 (-4) 8) 524288).shown 1 u z := by
    unfold Party.shown
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    split_ifs with hr
    · have hr' : (fipsParty c j).resp u r = z := hr
      simp only [fipsTest, responses_update, K, hr', Pi.one_apply, mul_one]
      rw [mul_comm]
    · rw [mul_zero]
  rw [h1]
  by_cases hK : update (responses (fipsParty c) x) j z ∈ (Verifies : Set (Fin 1 → Vec 5 ℤ))
  · have hz : ∀ i, |z i| < 524092 := by
      have h2 := (size_lt_iff _).1 hK
      intro i
      have h3 := h2 i
      rwa [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) j, update_self] at h3
    have hs := stock_hasSize.1 u hu
    have e1 : ∀ i, -((524288 : ℕ) : ℤ) + 1 + 49 * ((4 : ℕ) : ℤ) ≤ z i ∧ z i ≤ ((524288 : ℕ) : ℤ) - 49 * ((4 : ℕ) : ℤ) := by
      intro i; have := abs_lt.1 (hz i); constructor <;> omega
    have e2 : ∀ i, -((524288 : ℕ) : ℤ) + 1 ≤ (z - scale c u) i ∧
        (z - scale c u) i ≤ -((524288 : ℕ) : ℤ) + 1 + ((2 * 524288 - 1 : ℕ) : ℤ) := by
      intro i
      have h4 := abs_le.1 (shift_le c hc 4 u hs i)
      have h5 := e1 i
      simp only [Pi.sub_apply]
      constructor <;> omega
    rw [box_envelope c hc stock_hasSize 524288 (by norm_num), if_pos e1, box_shown, boxInt_apply, if_pos e2]
  · simp only [K, hK, if_false, zero_mul]

theorem fips_ceiling (c : Fin 256 → ℤ) (hc : IsChallenge c) :
    ceiling (fipsParty c) Set.univ = ((1048184 : ℝ≥0∞) / 1048576) ^ 1280 := by
  rw [ceilingProduct_holds, Fin.prod_univ_one]
  refine (boxEnvelope_holds c _ 4 524288 hc stock_hasSize (by norm_num) (by norm_num)).trans ?_
  refine congrArg (fun t : ℝ≥0∞ => t ^ 1280) ?_
  rw [← ENNReal.mul_div_mul_left _ _ (c := 2) (by norm_num) (by norm_num)]
  norm_num

theorem fipsIsBest_holds : FipsIsBest := by
  intro c hc
  have hex := boxExact_holds 1 c (fun _ => boxInt 5 (-4) 8) (fun _ => 4) (fun _ => 524288) hc
    (fun _ => stock_hasSize) (fun _ => by norm_num)
  rw [boxFactor_fips] at hex
  have hle1 : ∀ x, fipsTest c x ≤ 1 := fun x => by unfold fipsTest; split_ifs <;> simp
  have hl : Lands (fipsParty c) (fipsTest c) Verifies := by
    intro x _ h; unfold fipsTest at h; split_ifs at h with hv
    · exact hv
    · exact absurd rfl h
  have hup := local_bound _ _ _ hle1 (fips_keyFree c hc) hl
  have hlow : ceiling (fipsParty c) Verifies ≤ passRate (fipsParty c) (fipsTest c) := by
    rw [← local_attains]
    refine ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
    unfold localTest fipsTest
    split_ifs
    · exact prod_le_one' fun i _ => min_le_left _ _
    · exact le_rfl
  have heq := le_antisymm hup hlow
  refine ⟨fips_keyFree c hc, heq.trans hex, fun acc h1 h2 => ?_⟩
  exact (local_bound _ Set.univ acc h1 h2 fun _ _ _ => Set.mem_univ _).trans (fips_ceiling c hc).le

/-- A fraction `(a - b)/a` to the power `n` is at most `exp(-n b / a)`. -/
theorem frac_pow_le (a b n : ℕ) (ha : 1 ≤ a) (hb : b ≤ a) :
    (((a - b : ℕ) : ℝ) / a) ^ n ≤ Real.exp (-(n * (b / a))) := by
  have hpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hx : ((a - b : ℕ) : ℝ) / a = -(b / a) + 1 := by
    rw [Nat.cast_sub hb, sub_div, div_self hpos.ne']; ring
  have hx0 : 0 ≤ ((a - b : ℕ) : ℝ) / a := by positivity
  have hx1 : ((a - b : ℕ) : ℝ) / a ≤ Real.exp (-(b / a)) := by rw [hx]; exact Real.add_one_le_exp _
  calc _ ≤ Real.exp (-(b / a)) ^ n := pow_le_pow_left₀ hx0 hx1 _
    _ = _ := by rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)

theorem boxSquare_holds : BoxSquare := by
  intro T c κ η a acc hc hκ ha hsum hacc hkf
  have hbound := local_bound (fun j => boxParty c (κ j) (a j)) Set.univ acc hacc hkf (fun _ _ _ => Set.mem_univ _)
  rw [ceilingProduct_holds] at hbound
  simp_rw [fun j => boxEnvelope_holds c (κ j) (η j) (a j) hc (hκ j) (ha j).1 (ha j).2] at hbound
  have hfin : (∏ j, (((a j - 49 * η j : ℕ) : ℝ≥0∞) / (a j : ℝ≥0∞)) ^ 1280) ≠ ⊤ := by
    refine ENNReal.prod_ne_top fun j _ => ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_)
    have := (ha j).1; positivity
  refine (ENNReal.toReal_mono hfin hbound).trans ?_
  rw [ENNReal.toReal_prod]
  simp_rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hapos : ∀ j, (0 : ℝ) < a j := fun j => by have := (ha j).1; positivity
  calc ∏ j, (((a j - 49 * η j : ℕ) : ℝ) / a j) ^ 1280
      ≤ ∏ j, Real.exp (-((1280 : ℕ) * (((49 * η j : ℕ) : ℝ) / a j))) :=
        prod_le_prod₀ (fun j _ => by positivity) fun j _ => frac_pow_le _ _ _ (ha j).1 (ha j).2
    _ = Real.exp (-(1280 * ∑ j, √(49 * η j) ^ 2 / (a j : ℝ))) := by
        rw [← Real.exp_sum]; refine congrArg Real.exp ?_; rw [mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [neg_le_neg_iff, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hcs := sq_sum_div_le_sum_sq_div univ (fun j : Fin T => √(49 * (η j : ℝ))) (fun j _ => hapos j)
        have hA : (∑ j, (a j : ℝ)) ≤ 524091 + ∑ j, (49 * η j : ℝ) := by
          have h2 : ∑ j, a j = ∑ j, (a j - 49 * η j) + ∑ j, 49 * η j := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun j _ => by have := (ha j).2; omega
          have h3 : ∑ j, a j ≤ 524091 + ∑ j, 49 * η j := by omega
          exact_mod_cast h3
        rcases Nat.eq_zero_or_pos T with hT | hT
        · subst hT; simp
        · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
          have hApos : 0 < ∑ j, (a j : ℝ) := sum_pos (fun j _ => hapos j) univ_nonempty
          exact (div_le_div_of_nonneg_left (by positivity) hApos hA).trans hcs

end LowerBounds.Reject
