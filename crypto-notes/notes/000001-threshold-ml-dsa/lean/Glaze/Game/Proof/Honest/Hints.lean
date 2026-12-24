import Glaze.Game.Statement.Honest
import Common.Smoothing.Proof.Image
import Common.Tools.GaussPair
import Common.Tools.RoundingCount
import Common.Tools.Ratio
/-! # Glaze, the honest run: some response and some opened sum pass Combine

By the probabilistic method. The image of a Gaussian pair is nearly uniform, so few of its places lie near an edge of HighBits, for all
offsets at once. The opened sum is then chosen near the image. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly Classical JointTest Real
open Finset hiding image
open scoped ENNReal

/-! ## Few places lie near an edge -/
/-- A tail bound for the number of places of a uniform vector that meet `E`. -/
theorem count_tail {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} [DecidablePred E] {p : ℝ≥0∞}
    (hp : mean (Common.unif α) (fun a => ind (E a)) ≤ p) (n m : ℕ) :
    2 ^ m * mean (Common.unif (Fin n → α)) (fun t => ind (m ≤ #{i | E (t i)})) ≤ (1 + p) ^ n := by
  have e (t : Fin n → α) : ∏ i, (ind (E (t i)) + 1) = 2 ^ #{i | E (t i)} := by
    rw [← prod_const, prod_filter]
    exact prod_congr rfl fun i _ => by unfold ind; split_ifs <;> norm_num
  calc _ ≤ 2 ^ m * mean (Common.unif (Fin n → α)) (fun t => ind (2 ^ m ≤ ∏ i, (ind (E (t i)) + 1))) := by
        gcongr
        exact mean_ind_mono _ fun t _ h => e t ▸ pow_le_pow_right₀ one_le_two h
    _ ≤ ∏ _i : Fin n, mean (Common.unif α) fun a => ind (E a) + 1 := by
        rw [← Gauss.mean_each_prod (fun _ => Common.unif α) fun _ a => ind (E a) + 1, ← unif_pi]
        exact markov _ _ _
    _ ≤ _ := by
        rw [prod_const, card_univ, Fintype.card_fin, mean_add_const, add_comm]
        gcongr
/-- The low part lies within 4,900 of an edge. -/
def Edge (r : Fq) : Prop := ¬ (decompose r).2.natAbs + 4900 < 261888
/-- The places near an edge. -/
def edges {n : ℕ} (t : Fin n → Fq) : Finset (Fin n) := {i | Edge (t i)}
theorem edges_rare : mean (Common.unif (Common.Vec 6 Fq)) (fun t => ind (55 ≤ #(edges t))) ≤ .ofReal (66 / 10 ^ 6) := by
  have h : 2 ^ 55 * mean (Common.unif (Common.Vec 6 Fq)) (fun t => ind (55 ≤ #(edges t))) ≤ _ :=
    count_tail (E := Edge) (low_large 4900) (6 * 256) 55
  have e : (1 + (32 * (4900 + 1) : ℕ) / q : ℝ≥0∞) = .ofReal (1 + 156832 / 8380417) := by
    rw [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [q]
  have b : (1 + 156832 / 8380417 : ℝ) ^ (6 * 256) ≤ 2 ^ 55 * (66 / 10 ^ 6) := by
    set_option exponentiation.threshold 2000 in norm_num
  rw [e, ← ENNReal.ofReal_pow (by norm_num)] at h
  have h := h.trans (ENNReal.ofReal_le_ofReal b)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h
theorem pair_short : mean (gauss₂ (√32 * 1183) 1183) (fun y => ind (500000 < size y.1 ∨ 4900 < size y.2)) ≤ .ofReal 0.7 := by
  have x1 := exp_one_gt_d9
  have lower (k : ℕ) {x : ℝ} (h : 0 ≤ x) : 2.718 ^ k * (x + 1) ≤ exp (k + x) := by
    rw [exp_add, ← exp_one_pow]
    gcongr
    · linarith
    · exact add_one_le_exp x
  refine (Gauss.size_tail₂ (by positivity) (by norm_num) _ _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : exp (-(((500000 : ℕ) : ℝ) + 1) ^ 2 / (2 * (√32 * 1183) ^ 2)) ≤ (2.718 ^ 20 * (0 + 1))⁻¹ := by
    refine le_trans (exp_le_exp.2 ?_) ((exp_neg _).trans_le (inv_anti₀ (by norm_num) (lower 20 le_rfl)))
    rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  have b : exp (-(((4900 : ℕ) : ℝ) + 1) ^ 2 / (2 * 1183 ^ 2)) ≤ (2.718 ^ 8 * (0.58 + 1))⁻¹ := by
    refine le_trans (exp_le_exp.2 ?_) ((exp_neg _).trans_le (inv_anti₀ (by norm_num) (lower 8 (by norm_num))))
    norm_num
  norm_num at a b ⊢
  linarith
/-- Some short pair has an image with few places near an edge, under each of 4,096 shifts. -/
theorem exists_pair {A : Mat} (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) {ι : Type} [Fintype ι] (card : Fintype.card ι = 4096)
    (s : ι → Common.Vec 6 Fq) : ∃ y : Pair, size y.1 ≤ 500000 ∧ size y.2 ≤ 4900 ∧ ∀ o, #(edges (s o + image A y)) ≤ 54 := by
  by_contra! bad
  have ratio := (Smoothing.even_smooths _ _ _ A (by positivity) (by norm_num) (by norm_num) e).gauss₂ le_rfl le_rfl |>.1
  have one (o) : mean (gauss₂ (√32 * 1183) 1183) (fun y => ind (55 ≤ #(edges (s o + image A y)))) ≤ .ofReal (67 / 10 ^ 6) := by
    have h := ratio.mean_le fun t => ind (55 ≤ #(edges (s o + t)))
    rw [mean_map] at h
    refine h.trans ((mul_le_mul_right (((mean_unif_equiv (Equiv.addLeft (s o)) fun t =>
      ind (55 ≤ #(edges t))).trans_le edges_rare)) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have some (y : Pair) : (500000 < size y.1 ∨ 4900 < size y.2) ∨ ∃ o ∈ univ, 55 ≤ #(edges (s o + image A y)) := by
    by_cases h1 : size y.1 ≤ 500000
    · by_cases h2 : size y.2 ≤ 4900
      · obtain ⟨o, h⟩ := bad y h1 h2
        exact .inr ⟨o, mem_univ o, h⟩
      · exact .inl (.inr (not_le.1 h2))
    · exact .inl (.inl (not_le.1 h1))
  have all := (le_mean _ fun y _ => (ind_pos (some y)).ge).trans ((mean_ind_or_le _ _ _).trans
      (add_le_add pair_short ((mean_ind_exists_le univ _ _).trans (sum_le_card_nsmul _ _ _ fun o _ => one o))))
  rw [card_univ, card, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.one_le_ofReal] at all
  norm_num at all

/-! ## The opened sum near a given vector -/
theorem exists_cell (u : Fq) : ∃ (x : ZMod (2 ^ 10)) (d : ℤ), d.natAbs ≤ 4093 ∧ 8184 * (x.val : Fq) = u + d := by
  have hu : u.val < 8380417 := ZMod.val_lt u
  by_cases h : (u.val + 4092) / 8184 < 2 ^ 10
  · refine ⟨((u.val + 4092) / 8184 : ℕ), 8184 * ((u.val + 4092) / 8184 : ℕ) - u.val, by omega, ?_⟩
    rw [ZMod.val_natCast_of_lt h]
    generalize (u.val + 4092) / 8184 = m
    simp
  · refine ⟨0, 8380417 - u.val, by omega, ?_⟩
    simp [q_zero]
theorem exists_cell₀ (u : Fq) : ∃ (x : ZMod (2 ^ 10)) (d : ℤ), x.val % 16 = 0 ∧ d.natAbs ≤ 130944 ∧ 8184 * (x.val : Fq) = u + d := by
  have hu : u.val < 8380417 := ZMod.val_lt u
  have h : 16 * min 63 (u.val / 130944) < 2 ^ 10 := by omega
  refine ⟨(16 * min 63 (u.val / 130944) : ℕ), 8184 * (16 * min 63 (u.val / 130944) : ℕ) - u.val, ?_, by omega, ?_⟩ <;>
    rw [ZMod.val_natCast_of_lt h]
  · omega
  · generalize 16 * min 63 (u.val / 130944) = m
    simp
theorem exists_sum (T : ℕ) (w : Common.Vec 6 Fq) : ∃ (x : Pad 10) (d : Common.Vec 6 ℤ), (x 0).val % 16 = 0 ∧
    (∀ i, (d i).natAbs ≤ 130944) ∧ (∀ i, i ≠ 0 → (d i).natAbs ≤ 4093) ∧ summed T x = w + modq d := by
  have h (i) : ∃ (x : ZMod (2 ^ 10)) (d : ℤ), (i = 0 → x.val % 16 = 0) ∧ d.natAbs ≤ 130944 ∧ (i ≠ 0 → d.natAbs ≤ 4093) ∧
      8184 * (x.val : Fq) = w i - 4092 * T + d := by
    by_cases c : i = 0
    · obtain ⟨x, d, a, b, e⟩ := exists_cell₀ (w i - 4092 * T)
      exact ⟨x, d, fun _ => a, b, fun n => absurd c n, e⟩
    · obtain ⟨x, d, b, e⟩ := exists_cell (w i - 4092 * T)
      exact ⟨x, d, fun n => absurd n c, by omega, fun _ => b, e⟩
  choose x d a b c e using h
  exact ⟨x, d, a 0 rfl, b, c, funext fun i => by simp only [summed, modq, Pi.add_apply]; linear_combination e i⟩

/-! ## Combine -/
theorem size_offsetVec (o : ZMod 512 × Fin 8) : size (offsetVec o) ≤ 1 :=
  size_le_iff.2 fun i => by unfold offsetVec; split_ifs <;> simp
theorem exists_hints (R : Rules) (k : Public) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 k.1.2) (ct : Bytes) (c : Chal) :
    ∃ (v : Common.Vec 5 ℤ) (x : Pad 10), (x 0).val % 16 = 0 ∧
      (combine k 0 ⟨offsetVec (R.offset k x), highBits (R.point k x), ct, c⟩ (modq v)).isSome := by
  obtain ⟨y, y1, y2, few⟩ := exists_pair e (ι := ZMod 512 × Fin 8)
    (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]) fun o => k.1.2.app (modq (offsetVec o)) - scale c (scaleUp (high k.2))
  obtain ⟨x, d, x0, d0, d1, near⟩ := exists_sum R.signers (image k.1.2 y - scale c (scaleUp (high k.2)))
  refine ⟨y.1, x, x0, ?_⟩
  have few := few (R.offset k x)
  have y2 := size_le_iff.1 y2
  generalize ha : k.1.2.app (modq (offsetVec (R.offset k x))) - scale c (scaleUp (high k.2)) + image k.1.2 y = a at few
  have pt : R.point k x = a + modq d := by rw [Rules.point, near, ← ha]; abel
  have z : modq (offsetVec (R.offset k x)) + modq y.1 - scale c (modq (0 : Pair).1) = modq (offsetVec (R.offset k x) + y.1) := by
    rw [Prod.fst_zero, modq_zero, scale_zero, sub_zero, modq_add]
  have r : k.1.2.app (modq (offsetVec (R.offset k x) + y.1)) - scale c (scaleUp (high k.2)) = a + modq (-y.2) := by
    rw [← ha, image, modq_add, app_add, modq_neg]; abel
  unfold combine
  rewrite [highBits_fun]
  simp only [z, r, pt]
  rw [if_pos]
  · rfl
  refine ⟨?_, fun i => ?_, ?_⟩
  · have := (size_centred_modq _).trans (size_add_le (offsetVec (R.offset k x)) y.1)
    have := size_offsetVec (R.offset k x)
    omega
  · obtain ⟨l, l0, l1, hl⟩ := high_low ((a + modq d) i)
    have := d0 i; have := y2 i
    refine useHint_back (e := l - d i - y.2 i) ?_ (by omega) (by omega) decide_eq_true_iff
    simp only [highBits_form, Pi.add_apply, Pi.neg_apply, modq] at hl ⊢
    push_cast
    linear_combination hl
  · refine (card_le_card (t := insert 0 (edges a)) fun i hi => ?_).trans ((card_insert_le _ _).trans (by omega))
    by_contra n
    rw [mem_insert, not_or] at n
    have := d1 i n.1; have := y2 i
    have : (decompose (a i)).2.natAbs + 4900 < 261888 := not_not.1 fun h => n.2 (mem_filter.2 ⟨mem_univ i, h⟩)
    exact of_decide_eq_true (mem_filter.1 hi).2
      ((high_stable (a i) (-y.2 i) (by omega)).trans (high_stable (a i) (d i) (by omega)).symm)

end Glaze.Game
