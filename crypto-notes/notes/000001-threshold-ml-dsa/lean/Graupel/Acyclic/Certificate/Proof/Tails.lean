import Graupel.Acyclic.Certificate.Statement.Keys
import Graupel.Proof.NoiseTailLine
import Graupel.Proof.NoiseTailPeak
/-! # Graupel with no key cycle: the three tails of one large key -/
noncomputable section
namespace Graupel.Acyclic.Certificate
open Classical Finset Real Common Graupel.Proof Graupel.Proof.Rows Graupel.Proof.Noise Graupel.Proof.Noise.Tail
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance_eq chance_mono chance_exists_le chance_or)
open scoped ENNReal Nat

theorem inv_le_two {c : ℚ} {x : ℝ} (p : ℕ) (e : x * (10 : ℕ) = p) (pos : 0 < c) (h : 2 ^ p ≤ c ^ 10) : (1 / c : ℝ) ≤ 2 ^ (-x) := by
  have c0 : (0 : ℝ) < c := by exact_mod_cast pos
  rw [rpow_neg zero_le_two, one_div]
  refine inv_anti₀ (by positivity) (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) c0.le ?_)
  rw [← rpow_natCast, ← rpow_mul zero_le_two, e, rpow_natCast]
  exact_mod_cast h
theorem union_ratio {L y : ℝ} (N n d : ℕ) (c q : ℚ) (hL : L ≤ n / 1000) (hq : 0 ≤ q) (hy : q ≤ y) (pos : 0 < c)
    (check : N * expQ n * c ≤ besselQ d q) : (N : ℝ≥0∞) * .ofReal (exp L / bessel d y) ≤ .ofReal (1 / c) := by
  have q0 : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have c0 : (0 : ℝ) < c := by exact_mod_cast pos
  have B := one_pos.trans_le (one_le_bessel d (q0.trans hy))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_div_iff₀ B c0, one_mul]
  refine le_trans ?_ ((bessel_cast d q).ge.trans (bessel_mono d q0 hy))
  refine le_trans ?_ (show (N * expQ n * c : ℝ) ≤ besselQ d q by exact_mod_cast check)
  gcongr
  exact exp_le_cast n hL

/-! ## One embedding of each conjugate pair -/
def flip (σ : Emb) : Emb := (starRingEnd ℂ).comp σ
theorem kept_or (σ : Emb) : Kept σ ∨ Kept (flip σ) := by
  obtain ⟨a, ha⟩ := root_onto (n := 4) (by norm_num) (prim_map σ (by norm_num) zeta5_prim)
  have prim := unitRoot_prim (m := 5) (by norm_num)
  have unit : ‖unitRoot 5‖ = 1 := prim.norm'_eq_one (by norm_num)
  have conj (k l : ℕ) (h : k + l = 5) : (starRingEnd ℂ) (unitRoot 5 ^ k) = unitRoot 5 ^ l := by
    have one : unitRoot 5 ^ k * (starRingEnd ℂ) (unitRoot 5 ^ k) = 1 := by rw [Complex.mul_conj', norm_pow, unit]; simp
    have two : unitRoot 5 ^ k * unitRoot 5 ^ l = 1 := by rw [← pow_add, h, prim.pow_eq_one]
    exact mul_left_cancel₀ (pow_ne_zero _ (prim.ne_zero (by norm_num))) (one.trans two.symm)
  fin_cases a
  · exact .inl (.inl (by simpa using ha))
  · exact .inl (.inr (by simpa using ha))
  · exact .inr (.inr ((congrArg (starRingEnd ℂ) ha).trans (conj 3 2 rfl)))
  · exact .inr (.inl ((congrArg (starRingEnd ℂ) ha).trans ((conj 4 1 rfl).trans (pow_one _))))
theorem peak : Reshare.Range.chance (partsOf sparseTernary) (fun v => ∃ σ : Emb, smax < ‖σ (RingSk.element v)‖) ≤
    .ofReal (2 ^ (-137.3 : ℝ)) := by
  refine le_trans (chance_mono _ fun v _ ⟨σ, h⟩ => ?_)
    ((chance_exists_le _ (fun (σ : {σ : Emb // Kept σ}) v => smax ^ 2 < ‖σ.1 (RingSk.element v)‖ ^ 2) _ fun σ =>
      radial _ (fun v => σ.1 (RingSk.element v)) 170 (u := 0.332) (sq_nonneg _) fun e he =>
        peak_tilt σ.1 he (by norm_num [abs_le])).trans ?_)
  · rw [Fintype.card_subtype, card_held.2.1]
    exact (union_ratio 30720 106637 170 (2 ^ 137 * (154 / 125)) 11642 (by norm_num [growth]) (by norm_num) (by norm_num [smax])
      (by norm_num) (by decide +kernel)).trans (ENNReal.ofReal_le_ofReal (inv_le_two 1373 (by norm_num) (by norm_num) (by decide +kernel)))
  · have up {τ : Emb} (e : ‖τ (RingSk.element v)‖ = ‖σ (RingSk.element v)‖) : smax ^ 2 < ‖τ (RingSk.element v)‖ ^ 2 :=
      e ▸ pow_lt_pow_left₀ h (by norm_num [smax]) two_ne_zero
    rcases kept_or σ with k | k
    exacts [⟨⟨σ, k⟩, up rfl⟩, ⟨⟨_, k⟩, up (Complex.norm_conj _)⟩]

/-! ## All kept embeddings -/
theorem weight_tail : Reshare.Range.chance (partsOf sparseTernary) (fun v => 4704 ≤ Rows.size v ^ 2) ≤ .ofReal (2 ^ (-140.1 : ℝ)) := by
  have t : 0 ≤ log (41 / 33) := log_nonneg (by norm_num)
  rw [chance_eq]
  refine (mean_mono _ (g' := fun v => .ofReal (exp (-(log (41 / 33) * 4704))) *
    ∏ a, ∏ k, .ofReal (exp (log (41 / 33) * (v a k : ℝ) ^ 2))) fun v _ => ?_).trans ?_
  · by_cases c : 4704 ≤ Rows.size v ^ 2
    swap; · simp [ind, c]
    simp only [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← size_square]
    exact (ind_le_one _).trans (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  · rw [mean_mul, mean_parts sparseTernary fun _ _ z => .ofReal (exp (log (41 / 33) * (z : ℝ) ^ 2)),
      mean_sparse (f := fun z => exp (log (41 / 33) * (z : ℝ) ^ 2)) fun _ => (exp_pos _).le]
    simp only [prod_const, card_univ, Fintype.card_fin, Int.cast_zero, Int.cast_one, Int.cast_neg, neg_sq, one_pow, mul_one,
      exp_log (show (0 : ℝ) < 41 / 33 by norm_num), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
    rw [← pow_mul, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le, exp_neg, mul_comm (log _),
      show (4704 : ℝ) = (4704 : ℕ) by norm_num, exp_nat_mul, exp_log (by norm_num),
      show (15 / 16 + (41 / 33 + 41 / 33) / 32 : ℝ) = 67 / 66 by norm_num]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_
      (inv_le_two (c := 2 ^ 140 * (134 / 125)) 1401 (by norm_num) (by norm_num) (by decide +kernel)))
    have : 33 ^ 4704 * 67 ^ (15360 * 4) * (2 ^ 140 * 134) ≤ 125 * (41 ^ 4704 * 66 ^ (15360 * 4)) := by decide +kernel
    rw [show ((2 ^ 140 * (134 / 125) : ℚ) : ℝ) = 2 ^ 140 * 134 / 125 by push_cast; ring]
    rw [div_pow, div_pow, inv_div, div_mul_div_comm, one_div, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast this
theorem heavy : Reshare.Range.chance (partsOf sparseTernary) (fun v => etot < ∑ σ : Emb with Kept σ, ‖σ (RingSk.element v)‖ ^ 2) ≤
    .ofReal (2 ^ (-140.1 : ℝ)) := by
  refine le_trans (chance_mono _ fun v _ h => ?_) weight_tail
  have := (kept_half (RingSk.element v)).trans (frame_held v).2
  have big : (4703 : ℝ) < Rows.size v ^ 2 := by unfold etot at h; linarith
  rw [size_square] at big ⊢
  have : (4703 : ℤ) < ∑ a, ∑ k, v a k ^ 2 := by exact_mod_cast big
  exact_mod_cast this

/-! ## Sets of 256 embeddings -/
def expFine (n : ℕ) : ℚ := expQ (n / 1000) * (10000010000006 / 10 ^ 13) ^ (n % 1000)
theorem exp_le_fine {x : ℝ} (n : ℕ) (h : x ≤ n / 10 ^ 6) : exp x ≤ expFine n := by
  have small : exp (1 / 10 ^ 6) ≤ 10000010000006 / 10 ^ 13 :=
    (exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num)).trans (by simp [sum_range_succ, Nat.factorial]; norm_num)
  have e : (n : ℝ) / 10 ^ 6 = (n / 1000 : ℕ) / 1000 + (n % 1000 : ℕ) * (1 / 10 ^ 6) := by
    conv_lhs => rw [← Nat.div_add_mod n 1000]
    push_cast; ring
  refine (exp_le_exp.2 h).trans ?_
  rw [e, exp_add, exp_nat_mul, expFine]
  push_cast
  have a := exp_le_cast (n / 1000) le_rfl
  exact mul_le_mul a (pow_le_pow_left₀ (exp_pos _).le small _) (by positivity) ((exp_pos _).le.trans a)
def reach : Fin 9 → ℚ := ![15 / 100, 35 / 100, 55 / 100, 80 / 100, 110 / 100, 145 / 100, 185 / 100, 235 / 100, 325 / 100]
def share : Fin 9 → ℚ := ![3988 / 10 ^ 4, 4124 / 10 ^ 4, 1682 / 10 ^ 4, 2075 / 10 ^ 5, 3288 / 10 ^ 7, 399 / 10 ^ 9, 1361 / 10 ^ 14,
  2504 / 10 ^ 21, 1571 / 10 ^ 37]
def cost : Fin 9 → ℕ := ![84861, 465268, 1163360, 2518585, 4944540, 9089103, 15993103, 28880686, 69350669]
def mixed (m : ℕ) : ℚ := ∑ i, share i * ((reach i ^ 2 / 4) ^ m / (m ! : ℚ) ^ 2)
theorem checks : (∀ m ∈ range 98, (31 / 1000) ^ m / (m ! : ℚ) ≤ mixed m) ∧ expQ 97650 / 3150 ^ 98 ≤ mixed 98 ∧
    (∀ i, 0 ≤ share i ∧ |reach i| ≤ 5 ∧ 241 / 2 * (reach i ^ 2 / 32 + 22 / 10000 * (reach i ^ 2) ^ 2) ≤ cost i / 10 ^ 6) ∧
    ∑ i, share i * expFine (cost i) ≤ 19368 / 10000 := by decide +kernel
theorem exp_le_mix {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 3150) :
    exp (0.031 * t) ≤ ∑ i, share i * bessel 98 (reach i ^ 2 * t / 4) := by
  have e : ∑ i, share i * bessel 98 (reach i ^ 2 * t / 4) = ∑ m ∈ range 99, mixed m * t ^ m := by
    simp only [bessel, mixed, mul_sum, Rat.cast_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by push_cast; ring
  rw [e, sum_range_succ]
  refine (exp_cut 98 (Y := 0.031 * 3150) (by positivity) (by linarith) (by norm_num)).trans
    (add_le_add (sum_le_sum fun m hm => ?_) ?_)
  · have : ((31 / 1000) ^ m / m ! : ℝ) ≤ mixed m := by simpa using (Rat.cast_le (K := ℝ)).2 (checks.1 m hm)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (pow_nonneg h0 m))
    rw [mul_pow, show (0.031 : ℝ) = 31 / 1000 by norm_num]; ring
  · have : (expQ 97650 / 3150 ^ 98 : ℝ) ≤ mixed 98 := by exact_mod_cast checks.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (pow_nonneg h0 98))
    rw [mul_div_mul_left _ _ (by norm_num), div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
    gcongr
    exact exp_le_cast _ (by norm_num)
def portion (x : Fin 9 × Turn 98) : ℝ := share x.1 * (1 / (2 * (2 * (98 : ℕ) + 1)))
theorem share_pos (i : Fin 9) : (0 : ℝ) ≤ share i := by exact_mod_cast (checks.2.2.1 i).1
theorem exp_le_turns {w : ℂ} (h : ‖w‖ ^ 2 ≤ 3150) :
    exp (0.031 * ‖w‖ ^ 2) ≤ ∑ x : Fin 9 × Turn 98, portion x * exp (reach x.1 * (turn x.2 * w).re) := by
  refine (exp_le_mix (sq_nonneg _) h).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (bessel_le ..) (share_pos i)).trans (le_of_eq ?_)
  simp only [mul_sum, portion, mul_assoc]
theorem mixture_mean : ∑ x : Fin 9 × Turn 98, portion x * exp (120.5 * growth (reach x.1 ^ 2)) ≤ 1.9368 := by
  have top : (∑ i, share i * expFine (cost i) : ℝ) ≤ 19368 / 10000 := by
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 checks.2.2.2
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => ?_).trans (top.trans (by norm_num))
  have : (241 / 2 * (reach i ^ 2 / 32 + 22 / 10000 * (reach i ^ 2) ^ 2) : ℝ) ≤ cost i / 10 ^ 6 := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).2 (checks.2.2.1 i).2.2
  have := mul_le_mul_of_nonneg_left (exp_le_fine (x := 120.5 * growth (reach i ^ 2)) (cost i) (by unfold growth; linarith))
    (share_pos i)
  simp only [portion, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; linarith
theorem below_cut (σ : Emb) : Reshare.Range.chance (partsOf sparseTernary) (fun v => (∀ i, ‖Tail.column σ v i‖ ^ 2 ≤ 3150) ∧
    ex < 256 * ∑ i, ‖Tail.column σ v i‖ ^ 2) ≤ .ofReal (exp (-273.066) * 1.9368 ^ 256) := by
  have pos (x) : 0 ≤ portion x := mul_nonneg (share_pos _) (by positivity)
  have := mean_mixed (partsOf sparseTernary) (fun k (x : Fin 9 × Turn 98) v => reach x.1 * (turn x.2 * Tail.column σ v k).re)
    (L := fun x => 120.5 * growth (reach x.1 ^ 2)) pos fun g => columns_tilt σ
      (fun k => by exact_mod_cast (checks.2.2.1 (g k).1).2.1) fun k => norm_turn (g k).2
  rw [chance_eq, ENNReal.ofReal_mul (exp_pos _).le]
  refine (mean_mono _ fun v _ => ?_).trans ((mean_mul ..).trans_le (mul_le_mul_right (this.trans ?_) _))
  · refine (Classical.em _).elim (fun c => (ind_le_one _).trans ?_) fun c => (if_neg c).trans_le zero_le
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.one_le_ofReal.2 (le_trans ?_ (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun k _ => exp_le_turns (c.1 k)) (exp_pos _).le))
    rw [← exp_sum, ← exp_add, ← mul_sum]
    exact one_le_exp (by have := c.2; unfold ex at this; linarith)
  · rw [Fintype.card_fin]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (pos x) (exp_pos _).le) mixture_mean _)
theorem column_flip (σ : Emb) (v : Parts) (i) : ‖Tail.column (flip σ) v i‖ = ‖Tail.column σ v i‖ := by
  rw [← Complex.norm_conj (Tail.column σ v i)]
  simp only [Tail.column, flip, RingHom.comp_apply, map_sum, map_mul, map_intCast]
theorem line : Reshare.Range.chance (partsOf sparseTernary)
    (fun v => ∃ σ : Emb, ex < ∑ τ : Emb with odd τ = odd σ, ‖τ (RingSk.element v)‖ ^ 2) ≤ .ofReal (2 ^ (-142.1 : ℝ)) := by
  let at0 (r : Fin 2 × Fin 6 × Fin 10) : Emb := emb (r.1.castLE (by norm_num), r.2, 0)
  have wide := chance_exists_le (partsOf sparseTernary) (fun (x : (Fin 2 × Fin 6 × Fin 10) × Fin 256) v =>
    3150 < ‖Tail.column (at0 x.1) v x.2‖ ^ 2) _ fun x => radial _ (fun v => Tail.column (at0 x.1) v x.2) 130 (u := 3.13) (by norm_num)
      fun e he => column_tilt _ _ (by norm_num [abs_le]) he
  have rows := chance_exists_le (partsOf sparseTernary) _ _ fun r => below_cut (at0 r)
  refine le_trans (chance_mono _ fun v _ h => ?_) ((chance_or ..).trans ((add_le_add wide rows).trans ?_))
  · obtain ⟨σ, h⟩ := h
    obtain ⟨τ, k, h⟩ : ∃ τ, Kept τ ∧ ex < ∑ ρ : Emb with odd ρ = odd τ, ‖ρ (RingSk.element v)‖ ^ 2 := by
      rcases kept_or σ with k | k
      · exact ⟨σ, k, h⟩
      · exact ⟨_, k, by simpa only [row_energy, column_flip] using h⟩
    obtain ⟨t, rfl⟩ := emb_bijective.2 τ
    obtain ⟨a, e⟩ : ∃ a : Fin 2, t.1 = a.castLE (by norm_num) := by
      rcases k with k | k <;> rw [emb5] at k
      · exact ⟨0, root_inj (n := 4) (b := 0) (k.trans (pow_one _).symm)⟩
      · exact ⟨1, root_inj (n := 4) (b := 1) k⟩
    rw [show odd (emb t) = odd (at0 (a, t.2.1)) from odd_emb.2 ⟨e, rfl⟩, row_energy] at h
    by_cases c : ∀ i, ‖Tail.column (at0 (a, t.2.1)) v i‖ ^ 2 ≤ 3150
    · exact .inr ⟨_, c, h⟩
    · obtain ⟨i, hi⟩ := not_forall.1 c
      exact .inl ⟨(_, i), not_le.1 hi⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    refine (add_le_add (union_ratio _ 62336 130 (2 ^ 143 * (29 / 20)) 7715 (by norm_num [growth]) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)) (d := .ofReal (1 / (2 ^ 142 * (9 / 5)))) ?_).trans ?_
    · have low : (2.7182818283 : ℝ) ^ 273 * 1.066 ≤ exp 273.066 := by
        rw [show (273.066 : ℝ) = (273 : ℕ) * 1 + 0.066 by norm_num, exp_add, exp_nat_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 273) (by linarith [add_one_le_exp (0.066 : ℝ)])
          (by norm_num) (by positivity)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), exp_neg]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) low) (by positivity)) (by positivity)) ?_)
      have : ((2 * (6 * 10) : ℕ) * (((27182818283 / 10 ^ 10) ^ 273 * (1066 / 1000))⁻¹ * (19368 / 10000) ^ 256) : ℚ) ≤
          1 / (2 ^ 142 * (9 / 5)) := by decide +kernel
      rw [show (2.7182818283 : ℝ) = 27182818283 / 10 ^ 10 by norm_num, show (1.9368 : ℝ) = 19368 / 10000 by norm_num,
        show (1.066 : ℝ) = 1066 / 1000 by norm_num]
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
        using (Rat.cast_le (K := ℝ)).2 this
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_
        (inv_le_two (c := 2 ^ 142 * (134 / 125)) 1421 (by norm_num) (by norm_num) (by decide +kernel)))
      push_cast; norm_num
theorem tails : Tails := ⟨peak, line, heavy⟩
end Graupel.Acyclic.Certificate
