import Glaze.Proof.KeyCheck

/-! # Glaze: the key check can be passed, and admissibility is needed

A challenge of 49 signs is admissible at `(49, 44.76)`. A rest of 11 nonzero polynomials passes the check at `B` of the row 8 of 8 and at its total
deviations over `√8`. The design's second deviation is smaller, 6,852 in place of 7,247, since it leaves out the rounding of the commitments. As a control, a passing rest meets the challenge `1 + X + … + X^48`, which has the right length and is not
admissible, with `‖κ c‖ > B`. -/
noncomputable section
namespace Glaze.Witness
open Finset Real Glaze Glaze.Proof Matrix
open scoped ComplexConjugate

/-! ## Integer polynomials -/

/-- Integer coefficients as an element. -/
def real (a : Fin 256 → ℤ) : Elt := fun k => a k
/-- The product modulo `X^256 + 1`. -/
def zmul (a f : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * f e
/-- The conjugate `a(X⁻¹)`. -/
def zconj (a : Fin 256 → ℤ) (m : Fin 256) : ℤ := if m = 0 then a 0 else -a (-m)
/-- `a a* - t`. -/
def spread (a : Fin 256 → ℤ) (t : ℤ) (k : Fin 256) : ℤ := zmul a (zconj a) k - if k = 0 then t else 0

lemma times_real (a f : Fin 256 → ℤ) : times (real a) *ᵥ real f = real (zmul a f) := by
  funext k
  simp only [mulVec, dotProduct, times, real, zmul, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma value_zconj (a : Fin 256 → ℤ) (j : Fin 256) : value (real (zconj a)) j = conj (value (real a) j) := by
  unfold value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · subst hk; simp [real, zconj]
  · have h1 : (-k).val + k.val = 256 := by
      have := k.2
      have : k.val ≠ 0 := fun e => hk (Fin.ext e)
      rw [Fin.val_neg, if_neg hk]; omega
    have h2 : root j ^ (-k).val * root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
    have h3 := conj_root_pow j k
    simp only [real, zconj, neg_eq_zero, hk, if_false, neg_neg]
    push_cast
    linear_combination (-(a k : ℂ) * conj (root j ^ k.val)) * h2 + ((a k : ℂ) * root j ^ (-k).val) * h3

/-- The constant polynomial. -/
def const (t : ℝ) : Elt := fun k => if k = 0 then t else 0

lemma value_const (t : ℝ) (j : Fin 256) : value (const t) j = t := by
  unfold value const
  rw [Finset.sum_eq_single 0] <;> simp +contextual

lemma value_sub (a b : Elt) (j : Fin 256) : value (a - b) j = value a j - value b j := by
  simp [value, sub_mul, Finset.sum_sub_distrib]

/-- The mean square of `|a(ζ)|² - t` is the squared length of `a a* - t`. -/
lemma avg_spread (a : Fin 256 → ℤ) (t : ℤ) :
    avg (fun j => (‖value (real a) j‖ ^ 2 - t) ^ 2) = ((∑ k, spread a t k ^ 2 : ℤ) : ℝ) := by
  have e : real (spread a t) = times (real a) *ᵥ real (zconj a) - const t := by
    rw [times_real]
    funext k
    simp only [real, spread, const, Pi.sub_apply]
    split_ifs <;> simp
  have h := avg_value_sq (real (spread a t))
  push_cast
  refine Eq.trans ?_ h
  congr 1
  funext j
  rw [e, value_sub, value_times, value_zconj, value_const, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma sum_sq_real (a : Fin 256 → ℤ) : ∑ k, real a k ^ 2 = ((∑ k, a k ^ 2 : ℤ) : ℝ) := by
  simp [real]

lemma sd_const (t : ℝ) : sd (fun _ => t) = 0 := by
  simp [sd, avg]

/-! ## An admissible challenge -/

/-- A challenge of 49 signs, by the places of its ones and of its minus ones. -/
def challenge (k : Fin 256) : ℤ :=
  if Nat.testBit 1768788182583948841376734356866260069182579574013850277172562590773282304 k then 1
  else if Nat.testBit 120256460561493517288662275973681317698569414273595042225281074984256536640 k then -1 else 0

/-- The challenge has 49 coefficients in `{-1, 1}` and zeros elsewhere, and it is admissible. -/
theorem challenge_admissible : (∀ k, challenge k = 1 ∨ challenge k = -1 ∨ challenge k = 0) ∧
    (univ.filter fun k => challenge k ≠ 0).card = 49 ∧ Admissible 49 44.76 (real challenge) := by
  refine ⟨fun k => ?_, by decide +kernel, ?_, ?_⟩
  · unfold challenge; split_ifs <;> simp
  · rw [sum_sq_real, show ∑ k, challenge k ^ 2 = 49 by decide +kernel]; norm_num
  · have h := avg_spread challenge 49
    rw [show ∑ k, spread challenge 49 k ^ 2 = 1598 by decide +kernel] at h
    push_cast at h
    rw [h, Real.sqrt_le_iff]
    norm_num

/-! ## A rest that passes at the row 8 of 8 -/

/-- One party's deviations are the totals of the row over `√8`, the reserve is `1200²/σ₂²`, `B = 0.089`, and the rest is made of
constant polynomials whose values have the size of a rest's values at widths `(7.2, 1.475)`. -/
def rowRest : Checked 11 where
  poly p := const (if p.val < 5 then 115 else 24)
  kappa := const 0.0105
  dev p := if p.val < 5 then 40658 else 7247
  round := 16
  reserve := 1200 ^ 2 / 7247 ^ 2
  len := 0.089

lemma selfAdjoint_const (t : ℝ) : SelfAdjoint (const t) := fun m hm => by simp [const, hm]

/-- The rest passes with `D₀ = 0.016`, and its reserve is the larger of the two that smoothing asks. -/
theorem row_passes : rowRest.InRange ∧ rowRest.Passes 49 44.76 0.016 ∧ (∀ p, rowRest.poly p ≠ 0) ∧
    32 * 1183 ^ 2 / 40658 ^ 2 ≤ rowRest.reserve := by
  have hk : rowRest.kappaSq = fun _ => 0.0105 ^ 2 := funext fun j => by
    simp only [Checked.kappaSq, rowRest, value_const, Complex.ofReal_re]
  have hl : rowRest.load = fun _ => 5 * (115 ^ 2 / 40658 ^ 2) + 6 * (24 ^ 2 / 7247 ^ 2) := funext fun j => by
    simp only [Checked.load, rowRest, value_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [Fin.sum_univ_succ]
    ring
  refine ⟨⟨fun p => ?_, ?_, ?_, ?_⟩, ⟨selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_, ?_⟩, fun p h => ?_, ?_⟩
  · simp only [rowRest]; split_ifs <;> norm_num
  · simp only [rowRest]; norm_num
  · simp only [rowRest]; norm_num
  · simp only [rowRest]; norm_num
  · simp only [rowRest, value_const, Complex.ofReal_re]; norm_num
  · rw [hk, hl]; simp only [rowRest]; norm_num
  · rw [hk, avg_const, sd_const]; simp only [rowRest]; norm_num
  · rw [hl, avg_const, sd_const]; simp only [rowRest]; norm_num
  · have := congrFun h 0
    simp only [rowRest, const, if_true, Pi.zero_apply] at this
    split_ifs at this <;> norm_num at this
  · simp only [rowRest]; norm_num

/-- So the premises of the padded latent hold for this rest and this challenge. -/
theorem row_party : (rowRest.party (real challenge)).Ok ∧
    (rowRest.party (real challenge)).shiftSq ≤ 0.089 ^ 2 - 0.016 ^ 2 :=
  let h := keyCheck 11 rowRest 49 44.76 0.016 _ row_passes.1 row_passes.2.1 challenge_admissible.2.2
  ⟨h.1, h.2.1⟩

/-! ## Control: a challenge that is not admissible -/

/-- `κ = 3 + X + X⁻¹`. -/
def peak (k : Fin 256) : ℤ := if k = 0 then 3 else if k = 1 then 1 else if k = 255 then -1 else 0
/-- `1 + X + … + X^48`. -/
def ones (k : Fin 256) : ℤ := if k.val < 49 then 1 else 0

/-- A rest of one constant polynomial, with this `κ` and `B = 31`. -/
def peakRest : Checked 1 := ⟨fun _ => const 1, real peak, fun _ => 1, 0, 0, 31⟩

lemma le_re_value (a : Fin 256 → ℤ) (j : Fin 256) :
    ((a 0 - ∑ k ∈ univ.erase 0, |a k| : ℤ) : ℝ) ≤ (value (real a) j).re := by
  unfold value
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Complex.add_re, Complex.re_sum]
  have h : ∀ k ∈ univ.erase (0 : Fin 256), -|(a k : ℝ)| ≤ ((real a k : ℂ) * root j ^ (k : ℕ)).re := fun k _ => by
    refine (neg_le.1 ?_)
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul, norm_pow, norm_root, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, real]
  have h2 := Finset.sum_le_sum h
  rw [Finset.sum_neg_distrib] at h2
  have h3 : ((real a 0 : ℂ) * root j ^ ((0 : Fin 256) : ℕ)).re = a 0 := by simp [real]
  push_cast
  linarith

lemma peak_ones : ‖(peakRest.party (real ones)).kc‖ ^ 2 = 1209 := by
  have h1 : ∑ k, zmul peak ones k ^ 2 = 1209 := by decide +kernel
  have h2 : ∑ k, (times (real peak) *ᵥ real ones) k ^ 2 = 1209 := by
    rw [times_real, sum_sq_real, h1]; norm_num
  exact (norm_kc_sq (R := peakRest) (real ones)).trans h2

/-- Control: the rest passes, the challenge has 49 ones, and `‖κ c‖ > B`. So the bound needs an admissible challenge. -/
theorem admissible_needed : peakRest.InRange ∧ peakRest.Passes 49 44.76 0.016 ∧ ∑ k, real ones k ^ 2 = 49 ∧
    peakRest.len < ‖(peakRest.party (real ones)).kc‖ := by
  have hs : SelfAdjoint (real peak) := fun m hm => by
    have : ∀ m : Fin 256, m ≠ 0 → peak (-m) = -peak m := by decide +kernel
    simp [real, this m hm]
  have hf : ∀ j, (1 : ℝ) ≤ (value (real peak) j).re := fun j => by
    have h := le_re_value peak j
    rw [show peak 0 - ∑ k ∈ univ.erase 0, |peak k| = 1 by decide +kernel] at h
    simpa using h
  have hl : peakRest.load = fun _ => 1 := funext fun j => by simp [Checked.load, peakRest, value_const]
  have hk : peakRest.kappaSq = fun j => ‖value (real peak) j‖ ^ 2 := funext fun j => (norm_sq_value hs j).symm
  have hm : avg peakRest.kappaSq = 11 := by
    rw [hk, avg_value_sq, sum_sq_real, show ∑ k, peak k ^ 2 = 11 by decide +kernel]; norm_num
  have hd : sd peakRest.kappaSq ≤ 9 := by
    have h := avg_spread peak 11
    rw [show ∑ k, spread peak 11 k ^ 2 = 74 by decide +kernel] at h
    push_cast at h
    rw [sd, hm, hk, h, Real.sqrt_le_iff]
    norm_num
  refine ⟨⟨fun _ => one_pos, le_rfl, one_pos, by simp [peakRest]⟩, ⟨hs, fun j => ?_, fun j => ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (by norm_num) (hf j)
  · rw [hl]
    have := hf j
    simp only [peakRest, Checked.kappaSq]
    nlinarith
  · rw [hm]; simp only [peakRest] at hd ⊢; norm_num at hd ⊢; linarith
  · rw [hl, avg_const, sd_const]; simp only [peakRest]; norm_num
  · rw [sum_sq_real, show ∑ k, ones k ^ 2 = 49 by decide +kernel]; norm_num
  · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [peak_ones, show peakRest.len = 31 from rfl]; norm_num)

end Glaze.Witness
