import Ml87.Common.Ladder.Proof.PlantGame
import Ml87.Common.Ladder.Proof.StockLaw
import Ml87.Common.Regularity.Proof.CellsChi
import Ml87.Common.Regularity.Proof.Cells13Mean
-- A copy of `Common.Ladder.Proof.PlantGap` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Planting one target in all keys: the distance of a planted key from a uniform one -/
noncomputable section
set_option exponentiation.threshold 400
namespace Common.Ladder
open Classical Finset Function Regularity Regularity.Chars Regularity.Windows
open scoped ENNReal BigOperators
attribute [local irreducible] span

/-- The number of values with the high part j. -/
def cellWidth (j : Fin 1024) : ℕ := if j = 0 then 4097 else if j = 1023 then 4096 else 8192
theorem inCell_eq (j : Fin 1024) : inCell high₁ j = span (loOf j) (cellWidth j) := by
  ext x
  have hx : x.val < 8380417 := ZMod.val_lt x
  have hj := j.isLt
  have w : (cellWidth j : ℤ) = hiOf j - loOf j + 1 ∧ 0 ≤ loOf j ∧ hiOf j ≤ 8380416 := by
    rw [hiOf_eq, loOf, cellWidth]
    simp only [Fin.ext_iff, Fin.val_zero, show ((1023 : Fin 1024) : ℕ) = 1023 from rfl]
    split_ifs <;> omega
  simp only [inCell, mem_filter, mem_univ, true_and, high₁_iff, mem_span]
  refine ⟨fun h => ⟨x.val, h.1, by omega, by simp⟩, fun ⟨i, h0, h1, e⟩ => ?_⟩
  rw [val_of_int e (by omega) (by omega)]
  omega
theorem cellWidth_range (j : Fin 1024) : 0 < cellWidth j ∧ cellWidth j ≤ q := by
  unfold cellWidth q; split_ifs <;> omega
theorem norm_hat_eq (a : ℤ) {w : ℕ} (hw : w ≤ q) (x : Fq) : ‖hat (span a w) x‖ / w = dir w x := by
  rw [dir, Num.hat_span a hw, Num.hat_span 0 hw, norm_mul, norm_mul, Num.norm_char, Num.norm_char]
theorem sum_cells (x : Fq) : ∑ j, ‖sumAt ZMod.stdAddChar (inCell high₁ j) x‖ ^ 2 /
    (Fintype.card Fq * #(inCell high₁ j) : ℝ) = cellSq x := by
  have one (j : Fin 1024) : ‖sumAt ZMod.stdAddChar (inCell high₁ j) x‖ ^ 2 / (Fintype.card Fq * #(inCell high₁ j) : ℝ) =
      (8192 * dir 8192 x ^ 2 + (if j = 0 then 4097 * dir 4097 x ^ 2 - 8192 * dir 8192 x ^ 2 else 0) +
        if j = 1023 then 4096 * dir 4096 x ^ 2 - 8192 * dir 8192 x ^ 2 else 0) / q := by
    obtain ⟨w0, w1⟩ := cellWidth_range j
    have e : (cellWidth j : ℝ) * dir (cellWidth j) x ^ 2 = ‖hat (span (loOf j) (cellWidth j)) x‖ ^ 2 / cellWidth j := by
      have : (cellWidth j : ℝ) ≠ 0 := by exact_mod_cast w0.ne'
      rw [← norm_hat_eq (loOf j) w1]
      field_simp
    rw [inCell_eq, card_span _ w1, ZMod.card, ← hat_eq, mul_comm, ← div_div, ← e, cellWidth]
    congr 1
    split_ifs with h h' h'
    · exact absurd (h.symm.trans h') (by decide)
    all_goals push_cast; ring
  rw [sum_congr rfl fun j _ => one j, ← sum_div, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cellSq]
  push_cast
  ring

theorem mass_eq (A : Mat) (t : Vec 8 Fq) (c : Vec 8 (Fin 1024)) (lo : ℤ) {m : ℕ} (hm : m + 1 ≤ q) :
    (((boxInt 7 lo m).map fun g => high (t + A.app (modq g))) c).toReal = cellMass high₁ (span lo (m + 1)) A.app t c := by
  have e := mean_box 7 lo hm fun y => ind (high (t + A.app y) = c)
  rw [mean_map'] at e
  rw [← mean_ind_eq, mean_map, e, sum_ind _ (fun y => high (t + A.app y) = c) (fun y => ∀ k, high₁ (t k + A.app y k) = c k)
      fun y => by rewrite [high_fun]; exact funext_iff,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, cellMass, card_span _ hm, Fintype.card_fin,
    Nat.cast_pow]
  congr
theorem share_eq (c : Vec 8 (Fin 1024)) : (((unif (Vec 8 Fq)).map high) c).toReal = cellShare high₁ c := by
  rw [← mean_ind_eq, mean_map, mean_unif,
    sum_ind _ _ (· ∈ Fintype.piFinset fun k => inCell high₁ (c k)) fun y => by
      simp only [Fintype.mem_piFinset, inCell, mem_filter, mem_univ, true_and]; rewrite [high_fun]; exact funext_iff,
    filter_mem_eq_inter, univ_inter, Fintype.card_piFinset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, cellShare, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow]

theorem planted_dist (A : Mat) (t : Vec 8 Fq) : statDist (wideShift.bind (plantedKey A t)) (unif (Vec 8 Fq)) ≤
    (∑ c, |cellMass high₁ (span (-4089) (8178 + 1)) A.app t c - cellShare high₁ c|) / 2 := by
  have e1 : wideShift.bind (plantedKey A t) = (wideShift.map fun g => high (t + A.app (modq g))).bind refill :=
    (PMF.bind_map _ _ _).symm
  have e2 : unif (Vec 8 Fq) = ((unif (Vec 8 Fq)).map high).bind refill :=
    unif_refill.symm.trans (PMF.bind_map (unif (Vec 8 Fq)) high refill).symm
  rw [e1]
  conv_lhs => rw [e2]
  refine (statDist_bind_left _ _ _).trans_eq ?_
  rw [statDist_eq_half_sum]
  simp only [wideShift, mass_eq A t _ (-4089) (show 8178 + 1 ≤ q by norm_num [q]), share_eq]

/-- The distance against the Fourier sum, with a free parameter. -/
theorem plantGap_le (A : Mat) {r : ℝ} (hr : 0 < r) : plantGap A ≤ bound shiftSq cellSq A / (4 * r) + r / 4 := by
  have hY : (span (-4089) (8178 + 1)).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have hC (j : Fin 1024) : (inCell high₁ j).Nonempty := by
    rw [← card_pos, inCell_eq, card_span _ (cellWidth_range j).2]; exact (cellWidth_range j).1
  have h := mean_gap_le high₁ _ (ZMod.isPrimitive_stdAddChar q) (adj_dot A) (adj_zero A) hY hC hr
  have y (x : Fq) : (‖sumAt ZMod.stdAddChar (span (-4089) (8178 + 1)) x‖ / #(span (-4089) (8178 + 1))) ^ 2 = shiftSq x := by
    rw [card_span _ (by norm_num [q]), ← hat_eq, norm_hat_eq _ (by norm_num [q]), shiftSq]
  simp only [sum_cells, y] at h
  refine (expect_le_expect fun t _ => planted_dist A t).trans ?_
  rw [← expect_div, bound]
  refine (div_le_div_of_nonneg_right h zero_le_two).trans_eq ?_
  generalize ∑ v ∈ univ.erase (0 : Vec 8 Fq), (∏ k, cellSq (v k)) * ∏ i, shiftSq (adj A v i) = S
  field_simp
  ring

theorem mean_plantGap (h : MeanPlant) : 𝔼 A, plantGap A ≤ 1 / 2 ^ 190 := by
  refine (expect_le_expect fun A _ => plantGap_le A (r := 1 / 2 ^ 189) (by positivity)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← expect_div]
  refine (add_le_add (div_le_div_of_nonneg_right h.2 (by positivity)) le_rfl).trans ?_
  norm_num
theorem plantedSize : PlantedSize := plantedSize_of (mean_plantGap meanPlant)
end Common.Ladder
