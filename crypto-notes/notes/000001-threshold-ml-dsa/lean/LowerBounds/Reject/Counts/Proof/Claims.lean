import LowerBounds.Reject.Counts.Statement
import LowerBounds.Reject.Counts.Proof.Numbers
import LowerBounds.Reject.Counts.Proof.Tail
import LowerBounds.Reject.Main
import LowerBounds.Reject.Check.Main
import LowerBounds.Reject.Widths.Main
/-! # From the grids to the counts -/
noncomputable section
namespace LowerBounds.Reject.Counts
open Classical Common Finset Check
open scoped ENNReal

variable {T : ℕ}

theorem factor_empty (a b : Fin T → ℕ) (j : Fin T) (h : a j ≤ b j) : boxFactorAt a b = 0 :=
  ENNReal.tsum_eq_zero.2 fun w => if_neg fun hw => by have := hw.1 j; omega

theorem factor_le_one (a b : Fin T → ℕ) (ha : ∀ j, 1 ≤ a j) : boxFactorAt a b ≠ ⊤ := by
  unfold boxFactorAt
  rw [tsum_eq_sum (s := Fintype.piFinset fun j => Icc (-(a j : ℤ)) (a j))]
  · refine ENNReal.sum_ne_top.2 fun w _ => ?_
    split_ifs
    · refine ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.2 ?_
      have := ha j
      exact_mod_cast (by omega : 2 * a j ≠ 0)
    · exact ENNReal.zero_ne_top
  · intro w hw
    refine if_neg fun hc => hw ?_
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := hc.1 j
    rw [mem_Icc]; omega

/-- A grid bounds the exact formula at all widths. Boxes no wider than the shift keep nothing. -/
theorem factor_le {e β c n d m : ℕ} {l : List ℕ} (h : checks (e + 1) T β c n d m l = true) (a : Fin T → ℕ)
    (ha : ∀ j, 1 ≤ a j) : boxFactorAt a (fun j => min β (a j)) ^ (e + 1) ≤ ENNReal.ofReal (d / n) := by
  by_cases hall : ∀ j, β < a j
  · rw [show (fun j => min β (a j)) = fun _ => β from funext fun j => min_eq_left (hall j).le]
    have hx : ∀ j, (0 : ℝ) < (a j : ℝ) - β := fun j => sub_pos.2 (by exact_mod_cast hall j)
    have h1 := (Widths.boxBelowReal T a β hall).trans (Widths.equalWidthsBest T β _ _ (by positivity) hx)
    have h2 := checks_sound h (x := Widths.geoMean fun j => (a j : ℝ) - β)
      (Real.rpow_pos_of_pos (prod_pos fun j _ => hx j) _)
    rw [← ENNReal.ofReal_toReal (factor_le_one a _ ha), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ ENNReal.toReal_nonneg h1 _).trans h2)
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    rw [factor_empty a _ j (le_min (not_lt.1 hj) le_rfl), zero_pow (Nat.succ_ne_zero e)]
    exact zero_le

theorem exactCount {η c n d m : ℕ} {l : List ℕ} {N : ℝ} (h : checks 1280 T (49 * η) c n d m l = true)
    (hN : (d : ℝ) / n ≤ 1 / N) : ExactCount T η N := by
  intro c κ a acc hc hκ ha h1 hk hl
  refine ((localIsBest _ _ _ T _ Verifies).1 acc h1 hk hl).trans ?_
  rw [boxExact T c κ (fun _ => η) a hc hκ ha, boxFactorAtLargest]
  refine le_trans ?_ ((factor_le (e := 1279) h a ha).trans (ENNReal.ofReal_le_ofReal hN))
  by_cases hall : ∀ j, 49 * η ≤ a j
  · rw [show (fun j => min (49 * η) (a j)) = fun _ => 49 * η from funext fun j => min_eq_left (hall j)]
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    rw [factor_empty a _ j (not_le.1 hj).le, zero_pow (Nat.succ_ne_zero 1279)]
    exact zero_le

theorem sizeFour_holds : SizeFour :=
  ⟨exactCount grid_four_2 (by norm_num), exactCount grid_four_3 (by norm_num), exactCount grid_four_5 (by norm_num),
    exactCount grid_four_9 (by norm_num), exactCount grid_four_17 (by norm_num)⟩

theorem sizeOne_holds : SizeOne :=
  ⟨exactCount grid_one_2 (by norm_num), exactCount grid_one_3 (by norm_num), exactCount grid_one_5 (by norm_num),
    exactCount grid_one_9 (by norm_num), exactCount grid_one_17 (by norm_num)⟩

theorem reaches_mono {c : Fin 256 → ℤ} {κ : PMF (Vec 5 ℤ)} {b b' : ℕ} {π π' : ℝ≥0∞} (h : Reaches c κ b π) (hb : b' ≤ b)
    (hπ : π' ≤ π) : Reaches c κ b' π' := fun i =>
  ⟨hπ.trans ((h i).1.trans (mean_mono _ fun s _ => by split_ifs <;> first | omega | simp)),
    hπ.trans ((h i).2.trans (mean_mono _ fun s _ => by split_ifs <;> first | omega | simp))⟩

theorem stockReaches_holds : StockReaches := fun c hc => by
  refine reaches_mono (reaches hc cnt_141) le_rfl ?_
  rw [← ENNReal.ofReal_natCast, show (9 : ℝ≥0∞) ^ 49 = ENNReal.ofReal (9 ^ 49) by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat], ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem errorCount {c n d m : ℕ} {l : List ℕ} {N : ℝ} (h : checks 1280 T 141 c n d m l = true)
    (h0 : (0 : ℝ) < 1 - 2 * (1 / 2 ^ 63) * T * (1 + 2.07e-17⁻¹))
    (hN : (d : ℝ) / n / (1 - 2 * (1 / 2 ^ 63) * T * (1 + 2.07e-17⁻¹)) ≤ 1 / N) : ErrorCount T N := by
  intro D g a E ha hp hl hE hk
  have main := (boxErrorAndCheck D T g a (fun j => min 141 (a j)) (ENNReal.ofReal 2.07e-17) (1 / 2 ^ 63)
    ⟨(ENNReal.ofReal_pos.2 (by norm_num)).ne', fun j => ⟨ha j, min_le_right _ _⟩, fun d j => by
      obtain ⟨c, hc, e⟩ := hp d
      exact ⟨c, _, e j, reaches_mono (stockReaches_holds c hc) (min_le_left _ _) le_rfl⟩, hl, E, hE, hk⟩).trans
    (factor_le (e := 1279) h a ha)
  have e : (1 : ℝ≥0∞) - 2 * (1 / 2 ^ 63) * T * (1 + (ENNReal.ofReal 2.07e-17)⁻¹) =
      ENNReal.ofReal (1 - 2 * (1 / 2 ^ 63) * T * (1 + 2.07e-17⁻¹)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h0).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos h0] at main
  exact main.trans (ENNReal.ofReal_le_ofReal hN)

theorem withError_holds : WithError :=
  ⟨errorCount grid_err_2 (by norm_num) (by norm_num), errorCount grid_err_3 (by norm_num) (by norm_num),
    errorCount grid_err_5 (by norm_num) (by norm_num), errorCount grid_err_9 (by norm_num) (by norm_num),
    errorCount grid_err_17 (by norm_num) (by norm_num)⟩

end LowerBounds.Reject.Counts
