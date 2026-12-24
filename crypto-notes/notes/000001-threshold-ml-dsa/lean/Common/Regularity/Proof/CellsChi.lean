import Common.Regularity.Proof.FourierCount
/-! # The cells of t + L y, in the mean over t

For y uniform on a power of Y, the distribution of the cells of t + L y is compared with that of a uniform vector. The
mean over t of the chi-square divergence is a sum over frequencies, since the characters of t are orthogonal. -/
noncomputable section
namespace Common.Regularity.Chars
open Finset
open scoped BigOperators

variable {F I K J : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] [Fintype J] [DecidableEq J] {ψ : AddChar F ℂ}

theorem orthogonal (hψ : ψ.IsPrimitive) (u : K → F) :
    ∑ t : K → F, ψ (∑ k, t k * u k) = if u = 0 then (Fintype.card F : ℂ) ^ Fintype.card K else 0 := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset F)) fun k x => ψ (x * u k)
  rw [Fintype.piFinset_univ] at h
  simp only [char_sum]
  rw [← h]
  simp only [AddChar.sum_mulShift _ hψ, Nat.cast_ite, Nat.cast_zero, Fintype.prod_ite_zero, prod_const, card_univ]
  exact if_congr funext_iff.symm rfl rfl

theorem parseval (hψ : ψ.IsPrimitive) (S : Finset (K → F)) (a : (K → F) → ℂ) :
    𝔼 t : K → F, ‖∑ v ∈ S, a v * ψ (-∑ k, t k * v k)‖ ^ 2 = ∑ v ∈ S, ‖a v‖ ^ 2 := by
  have hc : (Fintype.card F : ℂ) ^ Fintype.card K ≠ 0 := pow_ne_zero _ (by simp)
  have one (t : K → F) : ((‖∑ v ∈ S, a v * ψ (-∑ k, t k * v k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ v ∈ S, ∑ w ∈ S, a v * (starRingEnd ℂ) (a w) * ψ (∑ k, t k * (w - v) k) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg, mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, neg_add_eq_sub]
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, div_eq_iff (by positivity)]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum, sum_congr rfl fun t _ => one t, sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]
  simp only [← mul_sum, orthogonal hψ, sub_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq' S v, if_pos hv, Complex.mul_conj']

variable {L : (I → F) → K → F} {L' : (K → F) → I → F} (cell : F → J) (Y : Finset F)

/-- The values in cell j. -/
def inCell (j : J) : Finset F := {x | cell x = j}
/-- The chance that the cells of t + L y are c. -/
def cellMass (L : (I → F) → K → F) (t : K → F) (c : K → J) : ℝ :=
  #{y ∈ Fintype.piFinset fun _ : I => Y | ∀ k, cell (t k + L y k) = c k} / (#Y : ℝ) ^ Fintype.card I
/-- The chance that the cells of a uniform vector are c. -/
def cellShare (c : K → J) : ℝ := ∏ k, (#(inCell cell (c k)) / Fintype.card F : ℝ)
def cellCoeff (ψ : AddChar F ℂ) (L' : (K → F) → I → F) (c : K → J) (v : K → F) : ℂ :=
  (∏ k, sumAt ψ (inCell cell (c k)) (v k) / Fintype.card F) * ∏ i, sumAt ψ Y (-L' v i) / #Y

omit [Fintype J] in
theorem mass_sub (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (hY : Y.Nonempty) (t : K → F) (c : K → J) : ((cellMass cell Y L t c - cellShare cell c : ℝ) : ℂ) =
      ∑ v ∈ univ.erase 0, cellCoeff cell Y ψ L' c v * ψ (-∑ k, t k * v k) := by
  have hc : (Fintype.card F : ℂ) ^ Fintype.card K ≠ 0 := pow_ne_zero _ (by simp)
  have hy : (#Y : ℂ) ^ Fintype.card I ≠ 0 := pow_ne_zero _ (by exact_mod_cast hY.card_pos.ne')
  have h := count_eq hψ adjoint (fun _ => Y) fun k => (inCell cell (c k)).image (· - t k)
  have shift (k : K) (x : F) : sumAt ψ ((inCell cell (c k)).image (· - t k)) x =
      sumAt ψ (inCell cell (c k)) x * ψ (-(t k * x)) := by
    rw [sumAt, sum_image fun _ _ _ _ e => sub_left_injective e, sumAt, sum_mul]
    exact sum_congr rfl fun s _ => by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have mem (y : I → F) : (∀ k, L y k ∈ (inCell cell (c k)).image (· - t k)) ↔ ∀ k, cell (t k + L y k) = c k :=
    forall_congr' fun k => by
      simp only [inCell, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨x, hx, e⟩ => by rw [← e, add_sub_cancel, hx], fun e => ⟨_, e, add_sub_cancel_left _ _⟩⟩
  simp only [shift, mem, prod_mul_distrib, ← char_sum, sum_neg_distrib] at h
  rw [← add_sum_erase _ _ (mem_univ (0 : K → F))] at h
  simp only [h0, Pi.zero_apply, neg_zero, sumAt_zero, mul_zero, sum_const_zero, AddChar.map_zero_eq_one, mul_one,
    prod_const, card_univ] at h
  simp only [cellMass, cellShare, cellCoeff]
  push_cast
  simp only [prod_div_distrib, prod_const, card_univ]
  rw [div_sub_div _ _ hy hc, div_eq_iff (mul_ne_zero hy hc), h, mul_comm ((#Y : ℂ) ^ _), add_sub_cancel_left, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  field_simp

omit [DecidableEq F] in
theorem sum_cellShare : ∑ c : K → J, cellShare cell c = (1 : ℝ) := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset J)) fun _ j => (#(inCell cell j) / Fintype.card F : ℝ)
  rw [Fintype.piFinset_univ] at h
  have e : ∑ j, (#(inCell cell j) / Fintype.card F : ℝ) = 1 := by
    rw [← sum_div, ← Nat.cast_sum, div_eq_one_iff_eq (by simp)]
    exact congrArg _ (card_eq_sum_card_fiberwise (f := cell) (s := univ) (t := univ) (by simp)).symm
  simp only [cellShare]
  rw [← h, e, prod_const_one]

omit [DecidableEq F] [DecidableEq I] in
theorem sum_coeff (hC : ∀ j, (inCell cell j).Nonempty) (v : K → F) :
    ∑ c : K → J, ‖cellCoeff cell Y ψ L' c v‖ ^ 2 / cellShare cell c =
      (∏ k, ∑ j, ‖sumAt ψ (inCell cell j) (v k)‖ ^ 2 / (Fintype.card F * #(inCell cell j))) *
        ∏ i, (‖sumAt ψ Y (L' v i)‖ / #Y) ^ 2 := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset J)) fun k j =>
    ‖sumAt ψ (inCell cell j) (v k)‖ ^ 2 / (Fintype.card F * #(inCell cell j) : ℝ)
  rw [Fintype.piFinset_univ] at h
  rw [h, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  simp only [cellCoeff, cellShare, norm_mul, norm_prod, norm_div, Complex.norm_natCast, norm_sumAt_neg, mul_pow, ← prod_pow]
  rw [mul_div_right_comm, ← prod_div_distrib]
  refine congrArg (· * _) (prod_congr rfl fun k _ => ?_)
  have a : (#(inCell cell (c k)) : ℝ) ≠ 0 := by exact_mod_cast (hC _).card_pos.ne'
  have b : (Fintype.card F : ℝ) ≠ 0 := by simp
  field_simp

/-- The mean over t of the sum of gaps, by the inequality of means with a free parameter r. -/
theorem mean_gap_le (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (hY : Y.Nonempty) (hC : ∀ j, (inCell cell j).Nonempty) {r : ℝ} (hr : 0 < r) :
    𝔼 t : K → F, ∑ c : K → J, |cellMass cell Y L t c - cellShare cell c| ≤
      (∑ v ∈ univ.erase 0, (∏ k, ∑ j, ‖sumAt ψ (inCell cell j) (v k)‖ ^ 2 / (Fintype.card F * #(inCell cell j))) *
        ∏ i, (‖sumAt ψ Y (L' v i)‖ / #Y) ^ 2) / (2 * r) + r / 2 := by
  have pos (c : K → J) : 0 < cellShare cell c :=
    prod_pos fun k _ => div_pos (by exact_mod_cast (hC _).card_pos) (by exact_mod_cast Fintype.card_pos)
  have pt (t : K → F) (c : K → J) : |cellMass cell Y L t c - cellShare cell c| ≤
      ‖∑ v ∈ univ.erase 0, cellCoeff cell Y ψ L' c v * ψ (-∑ k, t k * v k)‖ ^ 2 / cellShare cell c / (2 * r) +
        r / 2 * cellShare cell c := by
    rw [← mass_sub cell Y hψ adjoint h0 hY, Complex.norm_real, Real.norm_eq_abs]
    have p := pos c
    generalize |cellMass cell Y L t c - cellShare cell c| = d
    generalize cellShare cell c = s at p
    rw [show d ^ 2 / s / (2 * r) + r / 2 * s = (d ^ 2 + (r * s) ^ 2) / (2 * r * s) by field_simp,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (d - r * s)]
  refine (expect_le_expect fun t _ => sum_le_sum fun c _ => pt t c).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, sum_cellShare, mul_one, expect_add_distrib, Fintype.expect_const, ← sum_div]
  rw [← expect_div, expect_sum_comm]
  simp only [← expect_div, parseval hψ, sum_div]
  rw [sum_comm]
  simp only [← sum_div, sum_coeff cell Y hC]

end Common.Regularity.Chars
