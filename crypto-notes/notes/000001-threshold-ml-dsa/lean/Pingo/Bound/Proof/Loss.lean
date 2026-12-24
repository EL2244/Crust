import Pingo.Bound.Proof.Chain
/-! # Pingo: the loss of the reduction

Factors are bounded by exponentials, so that the loss on a row is one linear inequality between rationals. -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Bound.Proof
open Real
open Glaze.Terms (bits es)
open Glaze.Proof
open Pingo.Scores (cutFactor cut)
open Pingo.Coin (Row rows eps)

variable {t : Terms}

lemma tilt_le (c : t.Caps) (hZ : 1 ≤ t.Z) {z : ℝ} (hz : t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ z) :
    t.Z ^ t.Qa * cutFactor ^ (t.active * t.Qa) ≤ exp (z + 0.00000011) := by
  have r := realCaps c
  have a := pow_le_exp (by linarith) (show t.Z ≤ exp (t.Z - 1) by linarith [add_one_le_exp (t.Z - 1)]) t.Qa
  have b := pow_le_exp (by linarith [one_le_cut]) cut_le_exp (t.active * t.Qa)
  have m : (t.active : ℝ) * t.Qa ≤ 17 * 2 ^ 72 := mul_le_mul r.active r.Qa t.Qa.cast_nonneg (by norm_num)
  refine (mul_le_mul a b (pow_nonneg (by linarith [one_le_cut]) _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, Nat.cast_mul]
  rw [bits_lit] at hz
  linarith

lemma tables_le (c : t.Caps) (ha : t.α' = 26900) : 0.51 * t.Qs * t.α' * eps ^ 2 ≤ 0.004958 := by
  have := (realCaps c).Qs
  have := eps_sq
  rw [ha]
  calc _ ≤ (0.51 : ℝ) * 2 ^ 64 * 26900 * (0.7579 / 2 ^ 85) := by gcongr
    _ ≤ _ := by norm_num

lemma factor_le (c : t.Caps) (hZ : 1 ≤ t.Z) {z : ℝ} (hz : t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ z)
    (ha : t.α' = 26900) : t.factor ≤ exp (z + 0.004959) := by
  have r := realCaps c
  have s := pow_le_exp (by linarith [one_le_es]) es_le_exp ((2 * t.active + 2) * t.Qa)
  have m : (2 * (t.active : ℝ) + 2) * t.Qa ≤ 36 * 2 ^ 72 :=
    mul_le_mul (by linarith [r.active]) r.Qa t.Qa.cast_nonneg (by norm_num)
  have e0 : 0 ≤ es ^ ((2 * t.active + 2) * t.Qa) := pow_nonneg (by linarith [one_le_es]) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (tilt_le c hZ hz) s e0 (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  push_cast
  linarith [tables_le c ha]

lemma factor_nonneg (hZ : 1 ≤ t.Z) : 0 ≤ t.factor := by
  have := one_le_cut; have := one_le_es
  unfold Terms.factor; positivity

lemma mid_range (c : t.Caps) : 0 ≤ t.mid ∧ t.mid ≤ 1 / 2 ^ 277 := by
  have r := realCaps c
  have := r.Qa; have := r.Qh; have := far_le; have := es_le_two; have := (bits_pos 6000).le
  have : 0 ≤ es := by linarith [one_le_es]
  rw [Terms.mid, bits_lit 350]
  refine ⟨by positivity, ?_⟩
  calc _ ≤ (2 : ℝ) ^ 72 * 2 * (2 ^ 180 + 64 * 2 ^ 72) * (1 / 2 ^ 700) + 2 ^ 72 * (1 / 2 ^ 350) := by gcongr
    _ ≤ _ := by norm_num

lemma post_range (c : t.Caps) : 0 ≤ t.post ∧ t.post ≤ 1 / 2 ^ 295 := by
  have := (realCaps c).Qa
  rw [Terms.post, bits_lit 368, bits_lit 417]
  exact ⟨by positivity, by linarith⟩

lemma Λs_le (c : t.Caps) (hK : t.ΛK ≤ bits 66) : t.Λs ≤ t.active * (0.6598 / 512) + 0.0000002 := by
  have r := realCaps c
  have a0 : (0 : ℝ) ≤ t.active := t.active.cast_nonneg
  have v0 : 0 ≤ (t.active : ℝ) ^ 2 - t.active + t.f + 1 := by rw [← vectors_cast]; positivity
  have v : (t.active : ℝ) ^ 2 - t.active + t.f + 1 ≤ 298 := by nlinarith [r.active, r.f]
  have a := mul_le_mul (mul_le_mul_of_nonneg_right r.Qa a0) up_81_6 (bits_pos _).le (by positivity)
  have b := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul r.Qs v v0 (by norm_num)) (show (0 : ℝ) ≤ 1280 by norm_num))
    (bits_floor (x := 105.1) 105 (by norm_num)) (bits_pos _).le (by norm_num)
  rw [bits_lit] at hK
  rw [Terms.Λs, Terms.Λfix]
  linarith

/-- The core at a value `x ≥ 2⁻¹⁹²` that bounds the sum of the advantages. -/
lemma core_le (c : t.Caps) (hZ : 1 ≤ t.Z) {z x : ℝ} (hz : t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ z)
    (ha : t.α' = 26900) (hη : 0 ≤ t.ηK ∧ t.ηK ≤ 1 + bits 13.9) (h0 : 0 ≤ t.advK + t.advST) (h1 : t.advK + t.advST ≤ x)
    (hx : bits 192 ≤ x) : 0 ≤ t.core ∧ t.core ≤ exp (z + 0.005025) * x ^ (1 - 1 / 26900 : ℝ) := by
  obtain ⟨m0, m1⟩ := mid_range c
  obtain ⟨p0, p1⟩ := post_range c
  have f0 := factor_nonneg hZ
  have x0 : 0 < x := (bits_pos _).trans_le hx
  have y0 : 0 ≤ t.post + t.ηK * (t.advK + t.advST) := add_nonneg p0 (mul_nonneg hη.1 h0)
  have z0 : 0 ≤ z := le_trans (add_nonneg (mul_nonneg t.Qa.cast_nonneg (by linarith))
    (mul_nonneg (by positivity) (bits_pos _).le)) hz
  have low : bits 192 ≤ x ^ (1 - 1 / 26900 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (bits_pos _).le hx (by norm_num))
    conv_lhs => rw [← rpow_one (bits 192)]
    exact rpow_le_rpow_of_exponent_ge (bits_pos _) (bits_lt_one (by norm_num)).le (by norm_num)
  rw [bits_lit] at hx low
  have y1 : t.post + t.ηK * (t.advK + t.advST) ≤ exp 0.0000655 * x := by
    have a : t.ηK * (t.advK + t.advST) ≤ (1 + 0.5359 / 2 ^ 13) * x :=
      mul_le_mul (by linarith [hη.2, up_13_9]) h1 h0 (by norm_num)
    have b := mul_le_mul_of_nonneg_right (add_one_le_exp (0.0000655 : ℝ)) x0.le
    linarith
  have y2 : (t.post + t.ηK * (t.advK + t.advST)) ^ (1 - 1 / 26900 : ℝ) ≤ exp 0.0000655 * x ^ (1 - 1 / 26900 : ℝ) := by
    refine (rpow_le_rpow y0 y1 (by norm_num)).trans ?_
    rw [mul_rpow (exp_pos _).le x0.le, ← exp_mul]
    gcongr
    norm_num
  rw [Terms.core, ha]
  refine ⟨add_nonneg m0 (mul_nonneg f0 (rpow_nonneg y0 _)), ?_⟩
  have a := mul_le_mul (factor_le c hZ hz ha) y2 (rpow_nonneg y0 _) (exp_pos _).le
  rw [← mul_assoc, ← exp_add] at a
  have b : exp (z + 0.004959 + 0.0000655) + 0.0000005 ≤ exp (z + 0.005025) := by
    rw [show z + 0.005025 = z + 0.004959 + 0.0000655 + 0.0000005 by ring, exp_add _ 0.0000005]
    nlinarith [add_one_le_exp (0.0000005 : ℝ), one_le_exp (show 0 ≤ z + 0.004959 + 0.0000655 by linarith)]
  have := mul_le_mul_of_nonneg_right b (rpow_nonneg x0.le (1 - 1 / 26900 : ℝ))
  linarith

/-- The exponent of `outer` at `e^u`. -/
lemma outer_exp (u : ℝ) : t.outer (exp u) = exp (t.α₁ * t.c₀ + bits 9 + (t.Λs + u * (1 - bits 14)) * (1 - 1 / t.α₁)) := by
  rw [Terms.outer, ← exp_mul, ← exp_add, ← exp_mul, ← exp_add]

/-- The linear inequality behind a loss of `B` bits, for the lack `z`, `T' = n`, `c₀ ≤ c` and the order `a`. -/
def Budget (z n c a B : ℝ) : Prop := 2 ≤ a ∧ 0 ≤ B - 192 * (1 - (1 - 1 / 26900) * (1 - 1 / 2 ^ 14) * (1 - 1 / a)) ∧
  a * c + 1 / 2 ^ 9 + (n * (0.6598 / 512) + 0.0000002 + (z + 0.005025) * (1 - 1 / 2 ^ 14)) * (1 - 1 / a) ≤
    (B - 192 * (1 - (1 - 1 / 26900) * (1 - 1 / 2 ^ 14) * (1 - 1 / a))) * 0.6931471803

lemma loss_of {ρ : Row} (h : t.OnRow ρ) {z c B x : ℝ} (hz : t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ z)
    (ha : t.α' = 26900) (hc : t.c₀ ≤ c) (b : Budget z t.active c t.α₁ B) (h0 : 0 ≤ t.advK + t.advST)
    (h1 : t.advK + t.advST ≤ x) (hx : bits 192 ≤ x) : t.outer t.core ≤ (2 : ℝ) ^ B * x := by
  obtain ⟨a2, b0, b⟩ := b
  obtain ⟨c0, c1⟩ := core_le h.caps h.Z hz ha h.ηK h0 h1 hx
  obtain ⟨i0, i1⟩ := inv_range (show 1 < t.α₁ by linarith)
  have x0 : 0 < x := (bits_pos _).trans_le hx
  have hl : -192 * log 2 ≤ log x := by rw [le_log_iff_exp_le x0, ← bits_eq_exp]; exact hx
  refine (outer_mono (by linarith) c0 c1).trans ?_
  rw [rpow_def_of_pos x0, ← exp_add, outer_exp, rpow_def_of_pos two_pos]
  conv_rhs => rw [← exp_log x0, ← exp_add]
  rw [exp_le_exp, bits_lit 9, bits_lit 14]
  have l := mul_le_mul_of_nonneg_right (Λs_le h.caps h.ΛK.2) i0
  have m := mul_le_mul_of_nonneg_left hc (show 0 ≤ t.α₁ by linarith)
  have g := mul_le_mul_of_nonneg_left log_two_gt_d9.le b0
  generalize 1 - 1 / t.α₁ = i at *
  have θ : 0 ≤ 1 - (1 - 1 / 26900) * (1 - 1 / 2 ^ 14) * i := by linarith
  have u := mul_le_mul_of_nonneg_left hl θ
  linarith

/-! ## The rows -/

/-- `c₀` at the caps, with the sums of the table as rationals. -/
def capOf (ρ : Row) : ℝ := 0.51 * (1 / 7.988) *
  (2 ^ 64 * (max ((min ρ.active (ρ.T - ρ.f) : ℕ) * (304.08 : ℝ)) (ρ.active * (167.0405 : ℝ)) / 4 ^ 43) + 2 ^ 62 * sPool ρ)

lemma J_nonneg : 0 ≤ Masks.J := (lt_trans (by norm_num) Masks.jValue.1).le

lemma c₀_le {ρ : Row} (h : t.OnRow ρ) : t.c₀ ≤ capOf ρ := by
  have r := realCaps h.caps
  have s : t.sBlock ≤ max ((min ρ.active (ρ.T - ρ.f) : ℕ) * (304.08 : ℝ)) (ρ.active * (167.0405 : ℝ)) / 4 ^ 43 := by
    refine h.sBlock.2.trans ?_
    rw [sBlock, proofSum_eq]; gcongr; exact halvedSum_le
  have := J_nonneg; have := Masks.jValue.2.le; have := h.sBlock.1; have := h.sPool.1; have := h.sPool.2; have := r.Qs; have := r.Qp
  rw [Terms.c₀, h.J, capOf]
  gcongr

/-- What is computed on a row. -/
def Fact (x : Row × Printed) : Prop := ∃ c : ℝ, capOf x.1 ≤ c ∧ c ≤ 182.37 / 2 ^ 22 ∧ c ≤ bits ((x.2.mask1 - 0.5) / 10) ∧
  pieces x.1 (2 ^ 64) (2 ^ 62) ≤ 5831 * 2 ^ 65 ∧ ((x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14 : ℝ) ≤ 0.2621 ∧
  (2 ≤ x.2.order ∧ x.2.order ≤ 2 ^ 12 ∧ x.2.order * c + 1 / 2 ^ 9 ≤ (0.225 - 192 / x.2.order) * 0.6931471803) ∧
  Budget ((x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14) x.1.active c x.2.order ((x.2.lost2 + 0.5) / 100) ∧
  Budget ((x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14) x.1.active c x.2.order 0.59

lemma fact_of {x : Row × Printed} (c : ℝ) (n m : ℕ) (h1 : capOf x.1 ≤ c / 2 ^ 22) (h2 : c ≤ 182.37)
    (h3 : (((x.2.mask1 : ℝ) - 0.5) / 10 - n) * (20 : ℕ) = m) (h4 : (c / 2 ^ 22 * 2 ^ n) ^ 20 ≤ 1 / 2 ^ m)
    (h5 : pieces x.1 (2 ^ 64) (2 ^ 62) ≤ 5831 * 2 ^ 65) (h6 : ((x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14 : ℝ) ≤ 0.2621)
    (h7 : 2 ≤ x.2.order ∧ x.2.order ≤ 2 ^ 12 ∧
      x.2.order * (c / 2 ^ 22) + 1 / 2 ^ 9 ≤ (0.225 - 192 / x.2.order) * 0.6931471803)
    (h8 : Budget ((x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14) x.1.active (c / 2 ^ 22) x.2.order ((x.2.lost2 + 0.5) / 100))
    (h9 : Budget ((x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14) x.1.active (c / 2 ^ 22) x.2.order 0.59) : Fact x := by
  refine ⟨c / 2 ^ 22, h1, by gcongr, ?_, h5, h6, h7, h8, h9⟩
  have := bits_low n 20 m (by norm_num) h3 h4
  rwa [mul_div_cancel_right₀ _ (by positivity)] at this

lemma keys_ne : Coin.Key.ramp ≠ .family ∧ Coin.Key.stock ≠ .family ∧ Coin.Key.covering ≠ .family := by decide

theorem facts : ∀ x ∈ lines, Fact x := by
  intro x hx
  simp only [lines, rows, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fact_of 59.98 16 1 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 60.19 16 1 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 58.49 16 1 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 60.3 16 1 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 82.74 15 11 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 78.04 15 13 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 102.98 15 5 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 97.58 15 7 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 139.41 14 17 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 182.37 14 9 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 62.74 15 19 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 63.65 15 19 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 65.2 15 19 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 68.41 15 17 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 78.95 15 13 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])
  · exact fact_of 99.37 15 7 (by norm_num [capOf, sPool, turns, kappaSum, keys_ne]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pieces, turns, entries_eq, keys_ne]) (by norm_num) (by norm_num) (by norm_num [Budget]) (by norm_num [Budget])

lemma lines_fst : lines.map Prod.fst = rows := List.map_fst_zip (by decide)

lemma lack_le {x : Row × Printed} (h : t.OnLine x) :
    t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ (x.2.lack3 + 0.5) / 1000 + x.1.active / 2 ^ 14 := by
  have a := mul_le_mul_of_nonneg_left (realCaps h.row.caps).Qa (t.active.cast_nonneg (α := ℝ))
  rw [bits_lit, ← h.row.sizes.2.2]
  linarith [h.lack]

lemma three_le : ∀ ρ ∈ rows, 3 ≤ min ρ.active (ρ.T - ρ.f) := by decide

theorem maskFigures : MaskFigures := by
  intro x hx t h
  obtain ⟨c, c1, c2, c3, p, -⟩ := facts x hx
  have := (c₀_le h).trans c1
  refine ⟨this.trans c3, (this.trans c2).trans (le_trans (by norm_num) low_14_48), fun e1 e2 => ?_, le_trans ?_ low_77_6⟩
  · have m : (3 : ℝ) ≤ (min x.1.active (x.1.T - x.1.f) : ℕ) := by exact_mod_cast three_le _ (lines_fst ▸ List.mem_map_of_mem hx)
    have s : 3 * 304.08 / 4 ^ 43 ≤ sBlock x.1 := by
      refine div_le_div_of_nonneg_right (le_max_of_le_left ?_) (by positivity)
      rw [proofSum_eq]; gcongr
    have u : 912.24 / 2 ^ 22 ≤ t.Qs * t.sBlock + t.Qp * t.sPool := by
      rw [e1, e2]; push_cast
      linarith [mul_nonneg (t.Qp.cast_nonneg (α := ℝ)) h.sPool.1]
    have b := mul_le_mul (mul_le_mul_of_nonneg_left Masks.jValue.1.le (show (0 : ℝ) ≤ 0.51 by norm_num)) u (by positivity)
      (mul_nonneg (by norm_num) J_nonneg)
    rw [Terms.c₀, h.J]
    exact (bits_up (c := 0.871) 16 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (le_trans (by norm_num) b)
  have q : pieces x.1 t.Qs t.Qp ≤ pieces x.1 (2 ^ 64) (2 ^ 62) := by
    have := h.caps.Qs; have := h.caps.Qp
    unfold pieces; gcongr
  have : (pieces x.1 t.Qs t.Qp : ℝ) ≤ ((5831 * 2 ^ 65 : ℕ) : ℝ) := Nat.cast_le.2 (q.trans p)
  refine this.trans ?_
  norm_num

theorem ranges : Ranges := by
  refine ⟨by decide, lines_fst, fun x hx t h => ?_⟩
  obtain ⟨c, -, -, -, -, l, ⟨o1, o2, -⟩, -⟩ := facts x hx
  have a := (lack_le h).trans l
  have b : 0 ≤ t.active * t.Qa * bits 86 := mul_nonneg (by positivity) (bits_pos _).le
  refine ⟨by linarith, ⟨h.row.Z, by linarith⟩, h.row.J ▸ J_nonneg, ⟨h.row.ηK.1, h.row.ΛK.1⟩, ?_, ?_⟩
  · rw [h.orders.1]; exact ⟨by exact_mod_cast o1, by exact_mod_cast o2⟩
  · rw [h.orders.2]; norm_num

/-- The loss on a row, at any `y ≥ 2⁻¹⁹²` that bounds the sum of the advantages. -/
lemma loss_line {x : Row × Printed} (hx : x ∈ lines) (h : t.OnLine x) {y : ℝ} (h0 : 0 ≤ t.advK + t.advST)
    (h1 : t.advK + t.advST ≤ y) (hy : bits 192 ≤ y) :
    t.outer t.core ≤ (2 : ℝ) ^ ((x.2.lost2 + 0.5 : ℝ) / 100) * y ∧ t.outer t.core ≤ (2 : ℝ) ^ (0.59 : ℝ) * y := by
  obtain ⟨c, c1, -, -, -, -, -, b1, b2⟩ := facts x hx
  have e : (t.active : ℝ) = x.1.active := by rw [h.row.sizes.2.2]
  have hc := (c₀_le h.row).trans c1
  exact ⟨loss_of h.row (lack_le h) h.orders.2 hc (by rw [h.orders.1, e]; exact b1) h0 h1 hy,
    loss_of h.row (lack_le h) h.orders.2 hc (by rw [h.orders.1, e]; exact b2) h0 h1 hy⟩

theorem loss : Loss := fun _ hx _ h hy => loss_line hx h ((bits_pos _).le.trans hy) le_rfl hy

theorem onRows : OnRows := by
  intro x hx t G y h hops h0 h1 hy
  refine (chain t G h.row.caps (ranges.2.2 x hx t h).2 hops).trans ?_
  have := (loss_line hx h h0 h1 hy).2
  unfold Terms.bound Terms.perKey
  gcongr

theorem parts : Parts := by
  intro x hx t h y hy
  obtain ⟨c, c1, -, -, -, l, ⟨o1, -, o3⟩, -⟩ := facts x hx
  have g := log_two_gt_d9
  refine ⟨(tilt_le h.row.caps h.row.Z ((lack_le h).trans l)).trans ?_, ?_, ?_, ?_⟩
  · rw [rpow_def_of_pos two_pos, exp_le_exp]; linarith
  · have := tables_le h.row.caps h.orders.2
    refine power_loss hy (by rw [h.orders.2]; norm_num) ?_
    conv_lhs => rw [add_comm, h.orders.2]
    rw [h.orders.2] at this
    linarith
  · refine power_loss hy (bits_pos _).le ?_
    rw [bits_lit]
    linarith [Λs_le h.row.caps h.row.ΛK.2, (realCaps h.row.caps).active]
  · have o : (2 : ℝ) ≤ x.2.order := by exact_mod_cast o1
    have m := mul_le_mul_of_nonneg_left ((c₀_le h.row).trans c1) (show (0 : ℝ) ≤ x.2.order by linarith)
    have c0 : 0 ≤ x.2.order * t.c₀ := by
      have := J_nonneg; have := h.row.sBlock.1; have := h.row.sPool.1
      rw [Terms.c₀, h.row.J]; positivity
    have d : 0 ≤ (0.225 : ℝ) - 192 / x.2.order := by
      by_contra n
      nlinarith [not_le.1 n]
    refine power_loss hy (by rw [h.orders.1]; positivity) ?_
    rw [h.orders.1, bits_lit, mul_one_div]
    nlinarith [mul_le_mul_of_nonneg_left g.le d]

theorem lossAtCap : LossAtCap := by
  intro ρ hρ t h hz a1 a2 hx
  rw [← lines_fst, List.mem_map] at hρ
  obtain ⟨x, hx', rfl⟩ := hρ
  obtain ⟨c, c1, c2, -⟩ := facts x hx'
  refine loss_of h hz a2 (((c₀_le h).trans c1).trans c2) ?_ ((bits_pos _).le.trans hx) le_rfl hx
  have := (realCaps h.caps).active
  rw [a1]
  refine ⟨by norm_num, by norm_num, ?_⟩
  linarith

/-- The bound at `q` calls, for advantages in the core that sum to at most `2⁻¹⁵⁰`. -/
lemma bound_at {x : Row × Printed} (hx : x ∈ lines) {k : Keys} (h : t.OnLine x) (hN : k.N ≤ 25) (hR : k.R₀ ≤ 2 ^ 32)
    (ho : t.onceK ≤ k.once t.Qh + k.oneSeed t.Qh) (hr : t.runK = k.run t.Qh) (e1 : k.euf = 0) (e2 : k.cca = 0)
    (e3 : 0 ≤ t.advK + t.advST) (e4 : t.advK + t.advST ≤ bits 150) {u : ℝ} (q : (t.Qh : ℝ) ≤ u) :
    t.bound ≤ (0.27 / 2 ^ 127 + u * (1.001 / 2 ^ 255) + u ^ 2 / 2 ^ 510) +
      t.R * (0.565 / 2 ^ 90 + u * (37.53 / 2 ^ 256) + u ^ 2 / 2 ^ 512) := by
  have c := h.row.caps
  have u0 : 0 ≤ u := t.Qh.cast_nonneg.trans q
  have n : (k.N : ℝ) ≤ 25 := by exact_mod_cast hN
  have r : (k.R₀ : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hR
  have core := (loss_line hx h e3 e4 (bits_anti (by norm_num))).2
  have two : (2 : ℝ) ^ (0.59 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
  have core' := core.trans (mul_le_mul_of_nonneg_right two (bits_pos _).le)
  have sum := (smallTerms t k c hN hr).1
  have lin : t.Qh * t.perCall ≤ u * (37.53 / 2 ^ 256) :=
    (mul_le_mul_of_nonneg_left (perCall_le c) t.Qh.cast_nonneg).trans (by gcongr)
  have sq : (t.Qh : ℝ) ^ 2 ≤ u ^ 2 := by gcongr
  have key : t.perKey ≤ 0.565 / 2 ^ 90 + u * (37.53 / 2 ^ 256) + u ^ 2 / 2 ^ 512 := by
    rw [bits_lit] at core' sum
    unfold Terms.perKey
    linarith [free_le c hN, (mid_range c).1, (post_range c).1]
  have ct : (k.ciphertexts : ℝ) ≤ 2 ^ 32 * 25 * 25 := by
    have : k.ciphertexts ≤ 2 ^ 32 * 25 * 25 := by
      unfold Keys.ciphertexts
      exact Nat.mul_le_mul (Nat.mul_le_mul hR (by omega)) (by omega)
    exact_mod_cast this
  have once : t.once ≤ 0.27 / 2 ^ 127 + u * (1.001 / 2 ^ 255) + u ^ 2 / 2 ^ 510 := by
    have := (realCaps c).Qn
    refine (add_le_add_left ho _).trans ?_
    rw [Keys.once, Keys.oneSeed, Terms.digests, e1, e2, mul_zero, zero_add, zero_add]
    simp only [bits_num]
    calc _ ≤ (2 : ℝ) ^ 32 * 25 * 25 * (1 / 2 ^ 174) + u * (1 / 2 ^ 255) + u ^ 2 * (1 / 2 ^ 511) +
          25 ^ 3 * (2 ^ 32) ^ 2 * (1 / 2 ^ 256) +
          (25 * (2 ^ 32 + 1) * u * (1 / 2 ^ 512) + 25 ^ 2 * (2 ^ 32 + 1) ^ 2 * (1 / 2 ^ 512)) +
          ((2 ^ 64) ^ 2 * (1 / 2 ^ 257) + u * (1 / 2 ^ 448) + 3 * u ^ 2 * (1 / 2 ^ 513)) := by gcongr
      _ ≤ _ := by linarith [sq_nonneg u]
  exact add_le_add once (mul_le_mul_of_nonneg_left key t.R.cast_nonneg)

lemma bound_small {x : Row × Printed} (hx : x ∈ lines) {k : Keys} (h : t.OnLine x) (hN : k.N ≤ 25) (hR : k.R₀ ≤ 2 ^ 32)
    (ho : t.onceK ≤ k.once t.Qh + k.oneSeed t.Qh) (hr : t.runK = k.run t.Qh) (e1 : k.euf = 0) (e2 : k.cca = 0)
    (e3 : 0 ≤ t.advK + t.advST) (e4 : t.advK + t.advST ≤ bits 150) (hq : t.Qh ≤ 2 ^ 128) :
    t.bound ≤ bits 126.5 + t.R * bits 90.8 :=
  (bound_at hx h hN hR ho hr e1 e2 e3 e4 (u := 2 ^ 128) (by exact_mod_cast hq)).trans (add_le_add
    (le_trans (by norm_num) low_126_5) (mul_le_mul_of_nonneg_left (le_trans (by norm_num) low_90_8) t.R.cast_nonneg))

theorem noAdvantage : NoAdvantage := by
  intro x hx t k h hN hR ho hr e1 e2 e3 e4
  have a : 0 ≤ t.advK + t.advST := by rw [e3, e4, add_zero]
  have b : t.advK + t.advST ≤ bits 150 := by rw [e3, e4, add_zero]; exact (bits_pos _).le
  refine ⟨bound_small hx h hN hR ho hr e1 e2 a b, (bound_at hx h hN hR ho hr e1 e2 a b (realCaps h.row.caps).Qh).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ t.R.cast_nonneg))⟩
  · exact le_trans (by norm_num) (bits_low (c := 0.5358) 74 10 9 (by norm_num) (by norm_num) (by norm_num))
  · exact le_trans (by norm_num) (bits_low (c := 0.6155) 70 10 7 (by norm_num) (by norm_num) (by norm_num))

end Pingo.Bound.Proof
