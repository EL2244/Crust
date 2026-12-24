import Pingo.Robust.Proof.Rings.Turned

/-! # The turned sum: vectors that meet the printed bounds, equality in both moments, and what fails with one exponent -/
noncomputable section
namespace Pingo.Robust.Witness.Rings
open Finset Function Common Common.Negacyclic Glaze.Proof Proof.Rings

/-- The two sequences of Rudin and Shapiro of length `2 ^ k`. -/
def signs : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (1, 1)
  | k + 1 => (fun i => if i < 2 ^ k then (signs k).1 i else (signs k).2 (i - 2 ^ k), fun i => if i < 2 ^ k then (signs k).1 i else -(signs k).2 (i - 2 ^ k))

lemma signs_sq (k : ℕ) : ∀ i, (signs k).1 i ^ 2 = 1 ∧ (signs k).2 i ^ 2 = 1 := by
  induction k with
  | zero => simp [signs]
  | succ k ih => exact fun i => by simp only [signs]; split_ifs <;> simp only [neg_sq, ih, and_self]

lemma signs_norm (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ i ∈ range (2 ^ k), (signs k).1 i * z ^ i‖ ^ 2 + ‖∑ i ∈ range (2 ^ k), (signs k).2 i * z ^ i‖ ^ 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num [signs]
  | succ k ih =>
    have low {f g : ℕ → ℝ} : ∑ i ∈ range (2 ^ k), ((if i < 2 ^ k then f i else g i : ℝ) : ℂ) * z ^ i = ∑ i ∈ range (2 ^ k), f i * z ^ i :=
      sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]
    simp only [pow_succ 2 k, mul_two, sum_range_add, signs, low, Nat.not_lt.2 (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left,
      pow_add z, mul_left_comm _ (z ^ 2 ^ k), Complex.ofReal_neg, neg_mul, sum_neg_distrib, ← mul_sum]
    rw [mul_neg, ← sub_eq_add_neg, parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hz, one_pow, one_mul, ih]
    ring

/-- Six polynomials with coefficients `±1`: three times the pair of length 256. -/
def flat : Vec 6 ℝ := fun t => if t.divNat.val % 2 = 0 then (signs 8).1 t.modNat else (signs 8).2 t.modNat

lemma spectrum_flat (r : Fin 256) : spectrum flat r = 6 := by
  have := signs_norm 8 (norm_root r)
  rw [show 2 ^ 8 = 256 from rfl, sum_range, sum_range] at this
  have e (l : Fin 6) : Glaze.value (fun k => flat (finProdFinEquiv (l, k))) r = if l.val % 2 = 0 then ∑ k : Fin 256, (signs 8).1 k * Glaze.root r ^ k.val
      else ∑ k : Fin 256, (signs 8).2 k * Glaze.root r ^ k.val := by
    simp only [Glaze.value, flat, divNat_pair, modNat_pair]
    split_ifs <;> rfl
  simp only [spectrum, e]
  generalize ∑ k : Fin 256, ((signs 8).1 k : ℂ) * Glaze.root r ^ k.val = a at this ⊢
  generalize ∑ k : Fin 256, ((signs 8).2 k : ℂ) * Glaze.root r ^ k.val = b at this ⊢
  norm_num [Fin.sum_univ_six] at this ⊢
  linarith

/-- **Vectors of honest size meet (N4) and (N5).** All entries have size 1 in the unit of the tests, the squared norm is 1,536 and the sum in (N5) is 4,608. Both lie under
each printed threshold. -/
theorem flat_meets : (∀ t, |flat t| = 1) ∧ ∑ t, flat t ^ 2 = 1536 ∧ ∑ r with r.val < 128, spectrum flat r ^ 2 = 4608 := by
  have one (t) : flat t ^ 2 = 1 := by unfold flat; split_ifs <;> simp only [signs_sq]
  refine ⟨fun t => by rw [← Real.sqrt_sq_eq_abs, one, Real.sqrt_one], by simp [one], ?_⟩
  have := sum_roots (f := fun _ => (6 : ℝ) ^ 2) fun _ => rfl
  simp only [spectrum_flat]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

variable {j : ℕ}
/-- The mean and the variance of the squared norm, as in `TurnedSum`. -/
def moments (e : Fin j → Vec 6 ℝ) : ℝ × ℝ :=
  let X (a : Fin j → ZMod 512) : ℝ := ∑ t, (∑ i, rot (a i) (e i)) t ^ 2; let m := (∑ a, X a) / 512 ^ j
  (m, (∑ a, (X a - m) ^ 2) / 512 ^ j)

lemma sum_erase_one (c : ℝ) : ∑ i : Fin j, ∑ _ ∈ univ.erase i, c = j * (j - 1) * c := by
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases j <;> simp [mul_assoc]

/-- **At one level** the bounds are `j ν₂` and `4 j (j - 1) ν₄`. -/
theorem one_level (e : Fin j → Vec 6 ℝ) (ν₂ ν₄ : ℝ) (h₂ : ∀ i, ∑ t, e i t ^ 2 ≤ ν₂) (h₄ : ∀ i, ∑ r with r.val < 128, spectrum (e i) r ^ 2 ≤ ν₄) :
    (moments e).1 ≤ j * ν₂ ∧ (moments e).2 ≤ 4 * j * (j - 1) * ν₄ := by
  obtain ⟨a, b⟩ := turnedSum j e (fun _ => ν₂) (fun _ => ν₄) h₂ h₄
  refine ⟨a.trans_eq (by simp), b.trans_eq ?_⟩
  rw [sum_congr rfl fun i _ => by rw [Real.sqrt_mul_self (le_trans (by positivity) (h₄ i))], sum_erase_one]
  ring

/-- **Eight cheaters at 17 of 25** that pass level 12: a mean of at most 14,696 and a variance of at most 3,002,496. -/
theorem turned_signers (e : Fin 8 → Vec 6 ℝ) (h₂ : ∀ i, ∑ t, e i t ^ 2 ≤ 1837) (h₄ : ∀ i, ∑ r with r.val < 128, spectrum (e i) r ^ 2 ≤ 13404) :
    (moments e).1 ≤ 14696 ∧ (moments e).2 ≤ 3002496 :=
  (one_level e _ _ h₂ h₄).imp (·.trans_eq (by norm_num)) (·.trans_eq (by norm_num))

/-- **Two cheaters at levels 12 and 40**: a mean of at most 3,864 and a variance of at most 119,323. -/
theorem turned_levels (e : Fin 2 → Vec 6 ℝ) (h₂ : ∀ i, ∑ t, e i t ^ 2 ≤ ![1837, 2027] i)
    (h₄ : ∀ i, ∑ r with r.val < 128, spectrum (e i) r ^ 2 ≤ ![13404, 16597] i) : (moments e).1 ≤ 3864 ∧ (moments e).2 ≤ 119323 := by
  obtain ⟨a, b⟩ := turnedSum 2 e _ _ h₂ h₄
  refine ⟨a.trans_eq (by norm_num [Fin.sum_univ_two]), b.trans ?_⟩
  have : √(13404 * 16597 : ℝ) ≤ 119323 / 8 := Real.sqrt_le_iff.2 (by norm_num)
  rw [Fin.sum_univ_two, show univ.erase (0 : Fin 2) = {1} from rfl, show univ.erase (1 : Fin 2) = {0} from rfl, sum_singleton, sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm (16597 : ℝ)]
  generalize √(13404 * 16597 : ℝ) = s at this ⊢
  linarith

/-- **Both bounds are reached** by equal vectors, so the constants cannot be lowered. -/
theorem moments_equal (e : Vec 6 ℝ) :
    moments (fun _ : Fin j => e) = (j * ∑ t, e t ^ 2, 4 * j * (j - 1) * ∑ r with r.val < 128, spectrum e r ^ 2) := by
  have one : (∑ g, dot (rot g e) e ^ 2) / 512 = 2 * ∑ r with r.val < 128, spectrum e r ^ 2 := by
    have (r : Fin 256) : ‖Glaze.value (paired e e) r‖ = 256 * spectrum e r := by
      simp only [value_paired, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity), spectrum, mul_div_cancel₀ _ (by norm_num)]
      rfl
    rw [← sum_roots fun r => by rw [spectrum_rev], sum_dot_sq, ← avg_value_sq, Glaze.avg]
    simp only [this, mul_pow, ← mul_sum]
    ring
  have h := mean_turned fun _ : Fin j => e
  refine Prod.ext (h.trans (by simp))
    ((congrArg (fun m : ℝ => (∑ a, (Proof.Rings.turned (fun _ : Fin j => e) a - m) ^ 2) / 512 ^ j) h).trans ((variance_turned _).trans ?_))
  rw [one, sum_pairs fun _ _ => 2 * ∑ r with r.val < 128, spectrum e r ^ 2, sum_erase_one]
  ring

/-- **Control: the exponents must be independent.** Under one common exponent the mean for equal vectors is `j²` times the squared norm. -/
theorem common_exponent (e : Vec 6 ℝ) : (∑ g : ZMod 512, ∑ t, (∑ _ : Fin j, rot g e) t ^ 2) / 512 = j ^ 2 * ∑ t, e t ^ 2 := by
  have (g : ZMod 512) : ∑ t, (∑ _ : Fin j, rot g e) t ^ 2 = j ^ 2 * ∑ t, e t ^ 2 := by
    have := dot_rot g e e
    simp only [dot, ← sq] at this
    simp only [Finset.sum_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_sum, this]
  rw [sum_congr rfl fun g _ => this g, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- **In numbers.** Eight copies of the vector of signs have the moments 12,288 and 1,032,192 under independent exponents, and the mean 98,304 under a common one, above the bound 14,696. -/
theorem flat_moments : moments (fun _ : Fin 8 => flat) = (12288, 1032192) ∧
    (∑ g : ZMod 512, ∑ t, (∑ _ : Fin 8, rot g flat) t ^ 2) / 512 = 98304 := by
  rw [moments_equal, common_exponent, flat_meets.2.1, flat_meets.2.2]
  norm_num

end Pingo.Robust.Witness.Rings
