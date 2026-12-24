import LowerBounds.Reject.Check.Witness.Stock
import LowerBounds.Reject.Main
/-! # Two games of boxes at ML-DSA-65's numbers

FIPS 204's test on `z` is exact, meets `Boxes` at the largest shift, and reaches the bound of `BoxErrorAndCheck`.

Two parties with stock keys and boxes of half-width 262,240 keep the responses that lie 195 inside, one less than the
largest shift. All sums verify. The test is not exact, and it meets `Boxes` at the shift 98 with `π = 3^-49` and the error
`5120 · 9^-49`, for any distribution of challenges. The share lost to the error is under `2^-60`, so the bound
`exp(-98 · 2^1.5 / 784)`, about 0.70, holds nearly in full. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z D : Type} {T : ℕ}

/-- An exactly key-free test has no error under free inputs. -/
theorem exact_err (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (h : KeyFree A acc) (j : Fin T)
    (σ : Fin T → PMF (U × R)) (hσ : ∀ i, (σ i).support ⊆ (A i).state.support) :
    mean (each T σ) (fun x => l1Error (A j).key ((A j).shown fun y => acc (update x j y))) = 0 := by
  refine le_antisymm ((mean_mono _ fun x hx => ?_).trans (mean_const _ 0).le) zero_le
  rw [PMF.mem_support_iff, each_apply] at hx
  obtain ⟨G, hG⟩ := h j x fun i => hσ i fun h0 => hx (prod_eq_zero (mem_univ i) h0)
  refine (iInf_le _ G).trans ((mean_mono _ fun u hu => ?_).trans (mean_const _ 0).le)
  rw [hG u hu]; simp

/-- For one party with FIPS 204's nonce and the largest shift, the factor is `1048183/1048576`. -/
theorem boxFactorAt_fips : boxFactorAt (fun _ : Fin 1 => 524288) (fun _ => 196) = (1048183 : ℝ≥0∞) / 1048576 := by
  unfold boxFactorAt
  let H : ℤ → ℝ≥0∞ := fun t => ((1048576 : ℝ≥0∞))⁻¹ * (if -524091 ≤ t ∧ t ≤ 524091 then 1 else 0)
  have e : ∀ v : Fin 1 → ℤ, (if (∀ j : Fin 1, -((524288 : ℕ) : ℤ) + 1 + ((196 : ℕ) : ℤ) ≤ v j ∧
      v j ≤ ((524288 : ℕ) : ℤ) - ((196 : ℕ) : ℤ)) ∧ |∑ j, v j| < 524092 then
      ∏ _j : Fin 1, ((2 * 524288 : ℕ) : ℝ≥0∞)⁻¹ else 0) = H (Equiv.funUnique (Fin 1) ℤ v) := by
    intro v
    simp only [H, Equiv.funUnique_apply, Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one, Fin.default_eq_zero]
    by_cases h : -524091 ≤ v 0 ∧ v 0 ≤ 524091
    · rw [if_pos ⟨⟨by push_cast; omega, by push_cast; omega⟩, by rw [abs_lt]; constructor <;> omega⟩, if_pos h, mul_one]
      norm_num
    · rw [if_neg, if_neg h, mul_zero]
      rintro ⟨⟨h1, h2⟩, h3⟩
      rw [abs_lt] at h3
      exact h ⟨by omega, by omega⟩
  simp_rw [e]
  rw [Equiv.tsum_eq (Equiv.funUnique (Fin 1) ℤ) H]
  simp only [H]
  rw [ENNReal.tsum_mul_left, tsum_interval]
  rw [show ((524091 : ℤ) + 1 - -524091) = ((1048183 : ℕ) : ℤ) by norm_num, Int.toNat_natCast]
  rw [div_eq_mul_inv, mul_comm]
  norm_cast

/-- FIPS 204's test on `z` as a game, with any distribution of challenges. -/
def fipsGame (chal : PMF {c // IsChallenge c}) : Game {c // IsChallenge c} (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) 1 where
  chal := chal
  party c := fipsParty c.1
  acc c := fipsTest c.1
  acc_le c x := by unfold fipsTest; split_ifs <;> simp

/-- **FIPS 204's test reaches the bound** of `BoxErrorAndCheck`, at error 0 and the largest shift. -/
theorem fips_reaches (chal : PMF {c // IsChallenge c}) :
    Boxes (fipsGame chal) (fun _ => 524288) (fun _ => 196) (((9 : ℝ≥0∞)⁻¹ * (1 : ℕ)) ^ 49) 0 ∧
    (fipsGame chal).pass = boxFactorAt (fun _ : Fin 1 => 524288) (fun _ => 196) ^ 1280 := by
  refine ⟨⟨by simp, fun _ => by norm_num, fun c _ => ⟨c.1, _, rfl, stock_reaches c.1 c.2 1 (by norm_num)⟩,
    fun c x _ hx => ?_, fun c j => l1Measure ((fipsGame chal).party c j).key, fun _ _ => rfl, fun j σ hσ _ => ?_⟩, ?_⟩
  · by_contra h
    exact hx (if_neg h)
  · refine (mean_mono _ fun c _ => (exact_err _ _ (fipsIsBest c.1 c.2).1 j (σ c) (hσ c)).le).trans ?_
    rw [mean_const]; exact zero_le
  · have h : ∀ c : {c // IsChallenge c}, passRate (fipsParty c.1) (fipsTest c.1) = _ :=
      fun c => (fipsIsBest c.1 c.2).2.1
    show mean chal (fun c => passRate (fipsParty c.1) (fipsTest c.1)) = _
    simp only [h]
    rw [mean_const, boxFactorAt_fips]

/-- Two parties with stock keys, each keeping the responses that lie 195 inside its box. -/
def twoCuts (chal : PMF {c // IsChallenge c}) : Game {c // IsChallenge c} (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) 2 where
  chal := chal
  party c _ := boxParty c.1 (boxInt 5 (-4) 8) 262240
  acc c x := ∏ j, boxCut c.1 262240 195 (x j)
  acc_le c x := prod_le_one' fun j _ => by unfold boxCut; split <;> simp

theorem small_le : 2560 * (9 : ℝ≥0∞)⁻¹ ^ 49 ≤ 2⁻¹ := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **The two cuts meet the premises with a small error**, and the share lost to it is under `2^-60`. -/
theorem twoCuts_boxes (chal : PMF {c // IsChallenge c}) :
    Boxes (twoCuts chal) (fun _ => 262240) (fun _ => 98) (((9 : ℝ≥0∞)⁻¹ * (3 : ℕ)) ^ 49) (2 * (2560 * 9⁻¹ ^ 49)) ∧
    2 * (2 * (2560 * 9⁻¹ ^ 49)) * ((2 : ℕ) : ℝ≥0∞) * (1 + (((9 : ℝ≥0∞)⁻¹ * (3 : ℕ)) ^ 49)⁻¹) ≤ 2⁻¹ ^ 60 := by
  have hkf : (twoCuts chal).KeyFreeWithin (fun c j => l1Measure ((twoCuts chal).party c j).key)
      (2 * (2560 * 9⁻¹ ^ 49)) := by
    refine local_meets (twoCuts chal) (fun c _ => boxCut c.1 262240 195) (fun c _ y => ?_) (fun _ _ => rfl) _
      fun c j => ?_
    · unfold boxCut; split <;> simp
    · rw [show (twoCuts chal).party c j = boxParty c.1 (boxInt 5 (-4) 8) 262240 from rfl,
        show (boxParty c.1 (boxInt 5 (-4) 8) 262240).key = boxInt 5 (-4) 8 from rfl]
      exact boxCut_err c.1 (boxInt 5 (-4) 8) 262240 195 (by norm_num) _ small_le (stock_passes c.1 c.2)
  refine ⟨⟨by simp, fun _ => by norm_num, fun c _ => ⟨c.1, _, rfl, stock_reaches c.1 c.2 3 (by norm_num)⟩,
    fun c x _ hx => ?_, _, fun _ _ => rfl, hkf⟩, ?_⟩
  · have h : ∀ j i, -((262240 : ℕ) : ℤ) + 1 + (195 : ℕ) ≤ ((x j).2 + scale c.1 (x j).1) i ∧
        ((x j).2 + scale c.1 (x j).1) i ≤ ((262240 : ℕ) : ℤ) - (195 : ℕ) := fun j => by
      by_contra h
      have h0 : boxCut c.1 262240 195 (x j) = 0 := by rw [boxCut, if_neg h]
      rw [show (twoCuts chal).acc c x = ∏ j, boxCut c.1 262240 195 (x j) from rfl] at hx
      exact hx (prod_eq_zero (mem_univ j) h0)
    refine (size_lt_iff _).2 fun i => ?_
    have h0 := h 0 i
    have h1 := h 1 i
    rw [Fin.sum_univ_two]
    show |((x 0).2 + scale c.1 (x 0).1) i + ((x 1).2 + scale c.1 (x 1).1) i| < 524092
    rw [abs_lt]; omega
  · have hπ : (((9 : ℝ≥0∞)⁻¹ * (3 : ℕ)) ^ 49)⁻¹ ≠ ⊤ := by simp
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hπ, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one]
    norm_num

/-- **The two cuts are not exact**: a key part with the largest shift cannot show a response at the edge of the cut. -/
theorem twoCuts_not_exact (chal : PMF {c // IsChallenge c}) (c : {c // IsChallenge c}) :
    ¬ KeyFree ((twoCuts chal).party c) ((twoCuts chal).acc c) := by
  intro h
  have hz : scale c.1 (0 : Vec 5 ℤ) = 0 := by funext i; rw [scale_apply]; simp
  have hk : (0 : Vec 5 ℤ) ∈ (boxInt 5 (-4) 8).support := (box_key_support _).2 fun _ => by simp
  have hn : ∀ t : ℤ, -262239 ≤ t → t ≤ 262240 →
      boxInt 5 (-((262240 : ℕ) : ℤ) + 1) (2 * 262240 - 1) (fun _ => t) ≠ 0 := fun t h1 h2 => by
    rw [boxInt_apply, if_pos fun _ => by constructor <;> omega]
    exact ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  obtain ⟨G, hG⟩ := h 0 (fun _ => (0, 0)) fun i => by
    rw [PMF.mem_support_iff, Party.state_apply]
    exact mul_ne_zero hk (hn 0 (by norm_num) (by norm_num))
  have hacc : (fun y => (twoCuts chal).acc c (update (fun _ => (0, 0)) 0 y)) = boxCut c.1 262240 195 := by
    funext y
    show ∏ j : Fin 2, boxCut c.1 262240 195 (update (fun _ : Fin 2 => ((0, 0) : Vec 5 ℤ × Vec 5 ℤ)) 0 y j) = _
    rw [Fin.prod_univ_two, update_self, update_of_ne (by decide), boxCut.eq_1 _ _ _ (0, 0),
      if_pos (fun i => by dsimp only; rw [hz]; simp), mul_one]
  rw [hacc] at hG
  have h1 := congrFun ((hG 0 hk).trans (hG _ (extreme_mem c.1 c.2 stock_full 0 (-4) (by simp))).symm)
    fun _ => 262045
  have e := shown_boxCut c.1 (boxInt 5 (-4) 8) 262240 195
  rw [show (twoCuts chal).party c 0 = boxParty c.1 (boxInt 5 (-4) 8) 262240 from rfl, e, e,
    if_pos (fun _ => by norm_num), if_pos (fun _ => by norm_num), hz, sub_zero] at h1
  refine hn 262045 (by norm_num) (by norm_num) (h1.trans ?_)
  rw [boxInt_apply, if_neg fun h => ?_]
  have h2 := (h 0).2
  rw [Pi.sub_apply, extreme_shift c.1 c.2] at h2
  omega

end LowerBounds.Reject.Check
