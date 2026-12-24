import LowerBounds.Bytes.Exact.Proof.Bound
/-! # Witness and control

Rejection on a box, as in the stock signer's test on `z`, meets all premises and the bound with equality. An attempt that
never rejects meets all premises but the simulation with no key, and breaks the bound. -/
noncomputable section
namespace LowerBounds.Bytes.Exact.Witness
open Common Finset Classical
open scoped ENNReal

theorem card_box (n D : ℕ) : #(box n D) = (D + 1) ^ n := by simp [box]

theorem box_ne (n D : ℕ) : (box n D).Nonempty := ⟨0, zero_mem_box n D⟩

/-- The nonce is uniform on `[-D, w]^n`, the hidden part on `[0, D]^n`, and the attempt passes if the sum lies in `[0, w]^n`. -/
def onBox (n D w : ℕ) : Attempt Unit n where
  view := .pure ()
  times _ := id
  known _ := 0
  hidden := .uniformOfFinset (box n D) (box_ne n D)
  nonce _ := (PMF.uniformOfFinset (box n (w + D)) (box_ne n _)).map (· - fun _ => (D : ℤ))
  passes _ u y := ind (y + u ∈ box n w)
  event _ u y := ind (y + u ∈ box n w)
  outs _ := box n w

theorem onBox_measure {n D w : ℕ} {u : Fin n → ℤ} (hu : u ∈ box n D) (z : Fin n → ℤ) :
    (onBox n D w).measure () u z = (((w + D + 1) ^ n : ℕ) : ℝ≥0∞)⁻¹ * ind (z ∈ box n w) := by
  simp only [Attempt.measure, Attempt.shift, onBox, id, zero_add, sub_add_cancel]
  by_cases hz : z ∈ box n w
  · congr 1
    rw [← mean_ind_eq, mean_map]
    simp only [sub_eq_iff_eq_add]
    rw [mean_ind_eq]
    refine (PMF.uniformOfFinset_apply_of_mem (box_ne n _) (Fintype.mem_piFinset.2 fun i => ?_)).trans (by rw [card_box])
    have := mem_Icc.1 (Fintype.mem_piFinset.1 hu i)
    have := mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
    exact mem_Icc.2 ⟨by simp only [Pi.add_apply, Pi.sub_apply]; omega, by simp only [Pi.add_apply, Pi.sub_apply]; omega⟩
  · rw [ind_neg hz, mul_zero, mul_zero]

/-- The premises hold with `Ω = (w + 1)^n`, and the chance of a pass times `(1 + D/(w + 1))^n` is exactly 1. -/
theorem box_meets (n D w : ℕ) : (onBox n D w).Sound ((w + 1) ^ n) ∧ (onBox n D w).KeyFree ∧ (onBox n D w).HoldsBox D ∧
    (onBox n D w).rate.toReal * (1 + D / (w + 1 : ℕ)) ^ n = 1 := by
  have supp : ∀ u, u ∈ (onBox n D w).hidden.support ↔ u ∈ box n D := PMF.mem_support_uniformOfFinset_iff (box_ne n D)
  refine ⟨⟨fun _ _ _ => ⟨le_rfl, ind_le_one _⟩, fun _ u y h => by_contra fun e => h (ind_neg ?_),
    fun _ => (card_box n w).le⟩, ⟨fun _ z => _, fun _ _ u hu => funext (onBox_measure ((supp u).1 hu))⟩,
    ⟨0, fun u hu => (supp _).2 (by simpa using hu)⟩, ?_⟩
  · simpa [Attempt.shift, onBox] using e
  · have : (onBox n D w).rate = ((w + 1) ^ n : ℕ) * (((w + D + 1) ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      refine (mean_pure _ _).trans ((mean_congr _ fun u hu => ?_).trans (mean_const _ _))
      rw [mean, ← (Equiv.subRight ((onBox n D w).shift () u)).tsum_eq]
      refine (tsum_congr (onBox_measure ((supp u).1 hu))).trans ?_
      rw [tsum_eq_sum (s := box n w) fun z hz => by rw [ind_neg hz, mul_zero],
        sum_congr rfl fun z hz => by rw [ind_pos hz, mul_one], sum_const, card_box, nsmul_eq_mul]
    rw [this, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    rw [show (1 : ℝ) + D / (w + 1) = (w + D + 1) / (w + 1) by field_simp; ring, div_pow]
    field_simp

theorem box_row {n Ω : ℕ} (n1 : (6345 + 1) ^ n ≤ Ω) (n2 : 199 * 6354 ^ n ≤ 1000 * 6346 ^ n) : (onBox n 8 6345).KeyFree ∧
    (onBox n 8 6345).HoldsBox 8 ∧ (onBox n 8 6345).Sound Ω ∧ 199 / 1000 ≤ (onBox n 8 6345).rate.toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := box_meets n 8 6345
  refine ⟨h2, h3, ⟨h1.inside, h1.lands, fun v => (h1.few v).trans n1⟩, ?_⟩
  have n3 : (199 : ℝ) * 6354 ^ n ≤ 1000 * 6346 ^ n := by exact_mod_cast n2
  rw [show (1 : ℝ) + (8 : ℕ) / (6345 + 1 : ℕ) = 6354 / 6346 by norm_num, div_pow, ← mul_div_assoc,
    div_eq_one_iff_eq (by positivity)] at h4
  have p : (0 : ℝ) < 6354 ^ n := by positivity
  rw [div_le_iff₀ (by norm_num)]
  exact le_of_mul_le_mul_right (by nlinarith) p

/-- At 1,280 coefficients and the challenge 1, rejection on a box of 6,346 values meets the premises of the row for 2,021
bytes, and passes with chance above 0.199, against the bound 1/5. -/
theorem mldsa_met : (onBox (5 * 256) 8 6345).times () = scale (n := 5) (Pi.single 0 1) ∧ (onBox (5 * 256) 8 6345).KeyFree ∧
    (onBox (5 * 256) 8 6345).HoldsBox 8 ∧ (onBox (5 * 256) 8 6345).Sound (2 ^ (8 * 2021 + 1)) ∧
    199 / 1000 ≤ (onBox (5 * 256) 8 6345).rate.toReal :=
  ⟨funext fun v => (one_scale v).symm, box_row (by decide +kernel) (by decide +kernel)⟩

/-- No nonce and no rejection: the response is the hidden bit itself. -/
def bare : Attempt Unit 1 where
  view := .pure ()
  times _ := id
  known _ := 0
  hidden := .uniformOfFinset (box 1 1) (box_ne 1 1)
  nonce _ := .pure 0
  passes _ u y := ind (y + u ∈ box 1 1)
  event _ _ _ := 1
  outs _ := box 1 1

/-- Control: with two possible outputs the attempt always passes, against the bound `2/3`. -/
theorem key_free_needed : bare.Sound 2 ∧ bare.HoldsBox 1 ∧ ¬ bare.rate.toReal * (1 + (1 : ℕ) / 2) ^ 1 ≤ 1 := by
  have supp : ∀ u, u ∈ bare.hidden.support ↔ u ∈ box 1 1 := PMF.mem_support_uniformOfFinset_iff (box_ne 1 1)
  refine ⟨⟨fun _ _ _ => ⟨ind_le_one _, le_rfl⟩, fun _ u y h => by_contra fun e => h (ind_neg ?_),
    fun _ => (card_box 1 1).le⟩, ⟨0, fun u hu => (supp _).2 (by simpa using hu)⟩, ?_⟩
  · simpa [Attempt.shift, bare] using e
  · have : bare.rate = 1 := (mean_pure _ _).trans ((mean_congr _ fun u hu =>
      (mean_pure 0 (bare.passes () u)).trans (ind_pos (p := 0 + u ∈ box 1 1) (by simpa using (supp u).1 hu))).trans
        (mean_const _ _))
    rw [this]; norm_num

end LowerBounds.Bytes.Exact.Witness
