import Flurry.Proof.PoolAll
import Common.Tools.GaussTail
/-! # Deferral needs its term for MLWE -/
set_option exponentiation.threshold 4096
set_option maxRecDepth 100000
noncomputable section
open Common
namespace Flurry.Pool
open Classical Finset Function
open scoped ENNReal

/-- A row with both widths 128. -/
def narrow : Unit → Row := fun _ => ⟨11, 1, 0, 128, 128, pure 0⟩
/-- Pairs whose coefficients are all at most 2047 in size. -/
def Small (x : Pair) : Prop := size x.1 ≤ 2047 ∧ size x.2 ≤ 2047
/-- A player that accepts if its one early call shows the image of such a pair. -/
def smallImage : Player Unit :=
  fun A => (fun w : Vec 6 Fq => ∃ x, Small x ∧ image A x = w) <$> call (Sum.inr (Call.early ()))
/-- The row meets the premise of `Deferral`. For one nonce the player accepts with chance at least `1 - 2^-172` if the nonce is
real, and at most `2^-1533` if it is put off. So no negligible term in place of MLWE can serve. -/
def NeedsTerm : Prop := (∀ i, 128 ≤ (narrow i).σ1 ∧ 128 ≤ (narrow i).σ2) ∧
  1 - 1 / 2 ^ 172 ≤ chance narrow 0 smallImage ∧ chance narrow 1 smallImage ≤ 1 / 2 ^ 1533 ∧
  Real.exp ((1 : ℕ) / 2 ^ 97) * chance narrow 1 smallImage < chance narrow 0 smallImage

theorem small_eq (υ : ℕ) : chance narrow υ smallImage = (mean (unif Mat) fun A =>
    mean (world narrow υ A (.early ()) .empty) fun r => ind (∃ x, Small x ∧ image A x = r.1)).toReal := by
  simp only [chance, Pr, law_sample, law_beside_true, smallImage, worth_map, call, worth_ask, worth_ret, both, mean_map]

/-- A code of a vector whose coefficients all lie in `[-2047, 2047]`, one place of 4095 values for each coefficient. -/
def code {m : ℕ} (v : Fin m → ℤ) : Fin m → Fin 4095 := fun i => ⟨(v i + 2047).toNat % 4095, Nat.mod_lt _ (by norm_num)⟩
theorem code_inj {m : ℕ} : Set.InjOn (code (m := m)) {v | size v ≤ 2047} := by
  intro v hv w hw e
  funext i
  have a : (v i).natAbs ≤ 2047 := (Finset.le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans hv
  have b : (w i).natAbs ≤ 2047 := (Finset.le_sup (f := fun i => (w i).natAbs) (mem_univ i)).trans hw
  have c := congrArg (fun f => (f i : ℕ)) e
  simp only [code] at c
  omega
theorem small_vecs (m : ℕ) : {v : Fin m → ℤ | size v ≤ 2047}.encard ≤ ((4095 ^ m : ℕ) : ℕ∞) := by
  rw [← code_inj.encard_image]
  refine (Set.encard_le_encard (Set.subset_univ _)).trans (le_of_eq ?_)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
/-- There are at most `4095^2816` images of small pairs. -/
theorem images_few (A : Mat) : ((fun x => image A x) '' {x | Small x}).encard ≤ ((4095 ^ (5 * 256) * 4095 ^ (6 * 256) : ℕ) : ℕ∞) := by
  refine (Set.encard_image_le _ _).trans ?_
  have e : {x : Pair | Small x} = {v : Vec 5 ℤ | size v ≤ 2047} ×ˢ {v : Vec 6 ℤ | size v ≤ 2047} := rfl
  rw [e, Set.encard_prod, Nat.cast_mul]
  exact mul_le_mul' (small_vecs _) (small_vecs _)
theorem ideal_side : chance narrow 1 smallImage ≤ 1 / 2 ^ 1533 := by
  rw [small_eq]
  have key : ∀ A : Mat, mean (world narrow 1 A (.early ()) .empty) (fun r => ind (∃ x, Small x ∧ image A x = r.1)) ≤
      ((4095 ^ (5 * 256) * 4095 ^ (6 * 256) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 1536 := fun A => by
    simp only [world, State.empty, Nat.lt_one_iff, if_true, mean_map']
    have e : (fun w : Vec 6 Fq => ind (∃ x, Small x ∧ image A x = w)) =
        fun w => ind (w ∈ (fun x => image A x) '' {x | Small x}) := funext fun w => ind_congr (by simp)
    rw [e, ← card_vec]
    exact mean_unif_set _ _ (images_few A)
  have num : ((4095 ^ (5 * 256) * 4095 ^ (6 * 256) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 1536 ≤ .ofReal (1 / 2 ^ 1533) := by
    rw [ENNReal.div_le_iff (by positivity) (by simp), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast q,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_of_ble_eq_true (by rfl) : (4095 ^ (5 * 256) * 4095 ^ (6 * 256) : ℕ) * 2 ^ 1533 ≤ q ^ 1536)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_le _ fun A _ => key A).trans num)
theorem tails : (2 * (5 * 256 : ℕ) * Real.exp (-((2047 : ℕ) + 1 : ℝ) ^ 2 / (2 * (128 * √(1 : ℕ)) ^ 2))) +
    2 * (6 * 256 : ℕ) * Real.exp (-((2047 : ℕ) + 1 : ℝ) ^ 2 / (2 * (128 * √(1 : ℕ)) ^ 2)) ≤ 1 / 2 ^ 172 := by
  have e : -((2047 : ℕ) + 1 : ℝ) ^ 2 / (2 * (128 * √(1 : ℕ)) ^ 2) = -128 := by
    rw [Nat.cast_one, Real.sqrt_one]; push_cast; norm_num
  rw [e, ← add_mul]
  have x : Real.exp (-128) ≤ ((2718281828 / 1000000000 : ℝ) ^ 128)⁻¹ := by
    rw [Real.exp_neg, show (128 : ℝ) = ((128 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ?_ _)
    exact (Real.exp_one_gt_d9.trans' (by norm_num)).le
  calc _ ≤ (2 * ((5 * 256 : ℕ) : ℝ) + 2 * (6 * 256 : ℕ)) * ((2718281828 / 1000000000 : ℝ) ^ 128)⁻¹ :=
        mul_le_mul_of_nonneg_left x (by positivity)
    _ ≤ _ := by norm_num
theorem real_side : 1 - 1 / 2 ^ 172 ≤ chance narrow 0 smallImage := by
  rw [small_eq]
  have bad : ∀ A : Mat, mean (gauss₂ (128 * √(1 : ℕ)) (128 * √(1 : ℕ))) (fun x => ind (¬ Small x)) ≤ .ofReal (1 / 2 ^ 172) := fun A => by
    refine (mean_ind_mono _ fun x _ h => (show 2047 < size x.1 ∨ 2047 < size x.2 by unfold Small at h; omega)).trans
      ((mean_ind_or_le _ _ _).trans ?_)
    rw [Gauss.mean_gauss₂, Gauss.mean_gauss₂]
    simp only [mean_const]
    have t1 := Gauss.size_tail (m := 5 * 256) (s := 128 * √(1 : ℕ)) (by positivity) 2047
    have t2 := Gauss.size_tail (m := 6 * 256) (s := 128 * √(1 : ℕ)) (by positivity) 2047
    refine (add_le_add t1 t2).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.exp_pos _).le) (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal tails
  have key : ∀ A : Mat, .ofReal (1 - 1 / 2 ^ 172) ≤
      mean (world narrow 0 A (.early ()) .empty) (fun r => ind (∃ x, Small x ∧ image A x = r.1)) := fun A => by
    simp only [world, State.empty, Nat.not_lt_zero, if_false, mean_map', Row.wide, narrow]
    have s := mean_ind_add_not (gauss₂ (128 * √(1 : ℕ)) (128 * √(1 : ℕ))) Small
    refine le_trans ?_ (mean_ind_mono _ fun x _ h => ⟨x, h, rfl⟩)
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, tsub_le_iff_right, ← s]
    exact add_le_add le_rfl (bad A)
  exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun A _ =>
    mean_ind_le_one _ _))).1 (le_mean _ fun A _ => key A)
theorem needsTerm : NeedsTerm := by
  refine ⟨fun _ => by norm_num [narrow], real_side, ideal_side, ?_⟩
  have e : Real.exp ((1 : ℕ) / 2 ^ 97) < 4 :=
    (Real.exp_le_exp.2 (show ((1 : ℕ) : ℝ) / 2 ^ 97 ≤ 1 by norm_num)).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
  calc _ ≤ 4 * (1 / 2 ^ 1533 : ℝ) := mul_le_mul e.le ideal_side (ENNReal.toReal_nonneg) (by norm_num)
    _ < 1 - 1 / 2 ^ 172 := by norm_num
    _ ≤ _ := real_side
end Flurry.Pool
