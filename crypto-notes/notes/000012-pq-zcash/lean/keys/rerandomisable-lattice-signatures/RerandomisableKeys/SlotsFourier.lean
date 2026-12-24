import RerandomisableKeys.SlotsNorm
/-! Lemma 3 (a): the collision probability as a sum over the characters of R / I_S. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset Matrix
open Real
noncomputable abbrev χ : AddChar Fq ℂ := ZMod.stdAddChar
/-- the squared distance of c / q to the nearest integer -/
noncomputable def dist2 (c : Fq) : ℝ := ((c.valMinAbs : ℝ) / q) ^ 2
theorem cos_le {x : ℝ} (h : |x| ≤ 1 / 2) : cos (π * x) ≤ 1 - 4 * x ^ 2 := by
  have := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, pi_pos.le⟩ : 0 ∈ Set.Icc 0 π) (⟨by positivity, by linarith [pi_pos]⟩ : π / 4 ∈ Set.Icc 0 π)
    (by linarith : 0 ≤ 1 - 2 * |x|) (by positivity : 0 ≤ 2 * |x|) (by ring)
  simp only [sin_zero, sin_pi_div_four, smul_eq_mul, mul_zero, zero_add] at this
  have s := pow_le_pow_left₀ (by positivity) this 2
  rw [← cos_abs, abs_mul, abs_of_pos pi_pos, show π * |x| = 2 * (2 * |x| * (π / 4)) by ring, cos_two_mul, cos_sq']
  rw [mul_pow, mul_pow, div_pow, sq_sqrt (by norm_num), sq_abs] at s; linarith
theorem one_add_χ (c : Fq) : ‖1 + χ c‖ ^ 2 ≤ 4 * exp (-8 * dist2 c) := by
  have h : |(c.valMinAbs : ℝ) / q| ≤ 1 / 2 := by
    have : (|c.valMinAbs| : ℤ) ≤ 4190208 := by have := c.natAbs_valMinAbs_le; rw [Int.abs_eq_natAbs]; exact_mod_cast this
    have : |(c.valMinAbs : ℝ)| ≤ 4190208 := by exact_mod_cast this
    rw [abs_div, div_le_iff₀ (by norm_num)]; norm_num; linarith
  have e : χ c = Complex.exp ((2 * (π * (c.valMinAbs / q)) : ℝ) * Complex.I) := by
    conv_lhs => rw [← c.coe_valMinAbs, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  rw [e, dist2]; generalize (c.valMinAbs : ℝ) / q = x at h
  have c0 : 0 ≤ cos (π * x) := cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_le.1 h, pi_pos], by nlinarith [abs_le.1 h, pi_pos]⟩
  have := pow_le_pow_left₀ c0 ((cos_le h).trans (one_sub_le_exp_neg _)) 2
  rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(4 * x ^ 2) = -8 * x ^ 2 by push_cast; ring] at this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [sin_sq_add_cos_sq (2 * (π * x)), cos_two_mul (π * x)]
theorem geom_χ (b r : ℕ) : ∀ c : Fq, ‖∑ v ∈ range (2 ^ b * r), χ (c * v)‖ ^ 2 ≤ (2 ^ b * r : ℕ) ^ 2 * exp (-8 * ∑ j ∈ range b, dist2 (2 ^ j * c)) := by
  induction b with
  | zero => exact fun c => by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le (range r) (n := fun _ => 1) fun v _ => (χ.norm_apply (c * v)).le) 2
  | succ b ih =>
    intro c
    have e (n) : ∑ v ∈ range (2 * n), χ (c * v) = (1 + χ c) * ∑ v ∈ range n, χ (2 * c * v) := by
      induction n with
      | zero => simp
      | succ n h =>
        rw [Nat.mul_succ, sum_range_succ, sum_range_succ, h, sum_range_succ, mul_add, add_mul _ _ (χ _), ← AddChar.map_add_eq_mul, add_assoc]
        push_cast; ring_nf
    rw [show 2 ^ (b + 1) * r = 2 * (2 ^ b * r) by ring, e, norm_mul, mul_pow, sum_range_succ']
    refine (mul_le_mul (one_add_χ c) (ih _) (by positivity) (by positivity)).trans_eq ?_
    simp only [pow_succ, mul_assoc, pow_zero, one_mul, mul_add, exp_add]; push_cast; ring
variable {S : Finset (Fin 256)}
/-- the coefficients of the character with weights y on the slots -/
def dual (y : S → Fq) (i : Fin 256) : Fq := ∑ s : S, y s * ω s ^ i.val
/-- Lemma 2 for characters: for y ≠ 0 and κ ^ 128 * q ^ |S| ≤ 1, the squared distances to the nearest integer of the coefficients of dual y, divided by q, sum to at least κ (via the centred lift, which vanishes on the slots whose inverses are outside S) -/
theorem dual_ge {y : S → Fq} (y0 : y ≠ 0) {κ : ℝ} (h : κ ^ 128 * q ^ S.card ≤ 1) : κ ≤ ∑ i, dist2 (dual y i) := by
  let T := univ.filter fun t => ∀ s ∈ S, ω s * ω t ≠ 1
  have hT : 256 ≤ T.card + S.card := by
    have (t : Fin 256) : ∃ s, t ∉ T → s ∈ S ∧ ω s * ω t = 1 := by
      by_cases h : t ∈ T
      · exact ⟨t, (absurd h ·)⟩
      · obtain ⟨s, h⟩ : ∃ s ∈ S, ω s * ω t = 1 := by simpa [T] using h
        exact ⟨s, fun _ => h⟩
    choose f hf using this
    have := card_le_card_of_injOn (s := Tᶜ) (t := S) f (fun t h => (hf t (by simpa using h)).1) fun t h t' h' e =>
      ω_inj (left_inv_eq_right_inv (by rw [mul_comm, ← e]; exact (hf t (by simpa using h)).2) (hf t' (by simpa using h')).2)
    rw [card_compl, Fintype.card_fin] at this; omega
  have n := norm_ge (a := fun i => (dual y i).valMinAbs) (S := T) (fun e => y0 (by
      have := eq_zero_of_vecMul_eq_zero vand_ne (v := fun s => if h : s ∈ S then y ⟨s, h⟩ else 0) (funext fun i => by
        refine .trans ?_ ((ZMod.valMinAbs_eq_zero _).1 (congrFun e i))
        simp only [dual, vecMul, dotProduct, vandermonde_apply, dite_mul, zero_mul]
        rw [← sum_subset (subset_univ S) fun s _ h => dif_neg h, ← sum_attach]; simp)
      exact funext fun s => by simpa using congrFun this s)) fun t ht => by
    simp only [slotOf, ZMod.coe_valMinAbs, dual, sum_mul, mul_assoc, ← mul_pow]
    rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ω s * ω t) ^ i), geom_sum_eq ((mem_filter.1 ht).2 s s.2), mul_pow, ω_256, ω_256]; simp
  have n : (q : ℝ) ^ T.card ≤ (∑ i, ((dual y i).valMinAbs : ℝ) ^ 2) ^ 128 := by exact_mod_cast n
  simp only [dist2, div_pow, ← sum_div]
  refine le_of_pow_le_pow_left₀ (n := 128) (by norm_num) (by positivity) ?_
  rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul]
  calc _ ≤ κ ^ 128 * (q ^ S.card * q ^ T.card) := by rw [← pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (Even.pow_nonneg (by decide) _)
    _ ≤ _ := by rw [← mul_assoc]; exact (mul_le_of_le_one_left (by positivity) h).trans n
theorem χ_sum {I : Type} (T : Finset I) (f : I → Fq) : χ (∑ i ∈ T, f i) = ∏ i ∈ T, χ (f i) :=
  T.cons_induction (by simp) fun _ _ _ h => by rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, h]
theorem ind_χ (z : S → Fq) : (q : ℂ) ^ S.card * ind (∀ s, z s = 0) = ∑ y : S → Fq, χ (∑ s, y s * z s) := by
  simp only [χ_sum]
  rw [← Fintype.prod_sum fun s y => χ (y * z s)]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ind]
  split_ifs with h
  · simp [h]
  · obtain ⟨s, h⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ s) (by simp [h])]; simp
theorem col_eq (N : ℕ) : q ^ S.card * col N S = (∑ y : S → Fq, ∏ i, ‖∑ v ∈ range N, χ (dual y i * v)‖ ^ 2) / (N ^ 256) ^ 2 := by
  rw [col, Pr, avg, ← mul_div_assoc, show (Fintype.card _ : ℝ) = (N ^ 256) ^ 2 by simp [sq], mul_sum]
  congr 1
  apply Complex.ofReal_injective
  push_cast
  have e (p : (Fin 256 → Fin N) × (Fin 256 → Fin N)) := ind_χ fun s : S => slotOf (fun i => (p.1 i : ℕ)) s - slotOf (fun i => (p.2 i : ℕ)) s
  simp only [sub_eq_zero, Subtype.forall] at e
  refine (sum_congr rfl fun p _ => e p).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← Complex.mul_conj', prod_mul_distrib, ← Fin.sum_univ_eq_sum_range (fun v => χ (dual y _ * v)), map_sum, Fintype.prod_sum, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr (by ext; simp) fun a _ => sum_congr (by ext; simp) fun b _ => ?_
  simp only [← AddChar.map_neg_eq_conj, ← χ_sum, ← AddChar.map_add_eq_mul]
  refine congrArg _ ?_
  simp only [slotOf, dual, mul_sub, sum_sub_distrib, mul_sum, sum_mul, sum_neg_distrib, ← sub_eq_add_neg]
  refine congrArg₂ _ ?_ ?_ <;> rw [sum_comm] <;> simp [mul_comm, mul_left_comm]
/-- (a) -/
theorem col_a {b r k : ℕ} (r0 : 0 < r) {κ : ℝ} (h : κ ^ 128 * q ^ S.card ≤ 1) (hk : k * 0.6932 ≤ 8 * b * κ) :
    q ^ S.card * col (2 ^ b * r) S ≤ 1 + q ^ S.card / 2 ^ k := by
  have g (y : S → Fq) : ∏ i, ‖∑ v ∈ range (2 ^ b * r), χ (dual y i * v)‖ ^ 2 ≤ ((2 ^ b * r : ℕ) ^ 256) ^ 2 * ((if y = 0 then 1 else 0) + 1 / 2 ^ k) := by
    refine (prod_le_prod₀ (fun i _ => by positivity) fun i _ => geom_χ b r _).trans ?_
    rw [prod_mul_distrib, prod_const, ← exp_sum, ← mul_sum, sum_comm, card_univ, Fintype.card_fin, pow_right_comm]
    gcongr
    split_ifs with y0
    · simp [y0, dual, dist2]
    · have := card_nsmul_le_sum (range b) (fun j => ∑ i, dist2 (2 ^ j * dual y i)) κ fun j _ => by
        simpa [dual, mul_sum, mul_assoc] using dual_ge (y := (2 : Fq) ^ j • y) (smul_ne_zero (pow_ne_zero _ (by decide +kernel)) y0) h
      rw [card_range, nsmul_eq_mul] at this
      rw [zero_add, one_div, ← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_nat_mul, ← exp_neg, exp_le_exp]
      nlinarith [log_two_lt_d9, (k.cast_nonneg : (0 : ℝ) ≤ k)]
  rw [col_eq, div_le_iff₀' (by positivity)]
  refine (sum_le_sum fun y _ => g y).trans_eq ?_
  rw [← mul_sum, sum_add_distrib]; simp [div_eq_mul_inv]
theorem col_one (s) : col 384 {s} ≤ (1 + 1 / 2 ^ 20) / q := by
  have := col_a (S := {s}) (b := 7) (r := 3) (k := 43) (κ := 0.77) (by norm_num) (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by norm_num)]; norm_num at this ⊢; linarith
#print axioms col_one
end EitherOrderSigning.ManyMessageSet.Slots
