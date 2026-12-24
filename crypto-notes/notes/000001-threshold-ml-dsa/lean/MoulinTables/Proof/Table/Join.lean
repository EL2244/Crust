import MoulinTables.Proof.Table.Tails
import MoulinCores.Proof.Moment.Product

/-! # Lemma 6 from the bound at one place -/
noncomputable section
namespace MoulinTables.Moment
open Common Common.Gauss Finset Real Classical
open MoulinCores (bits exp_le_bits bits_le_exp bits_natCast bits_pos one_sub_sum_le_prod)
open MoulinCores.Moment (prod_div_of_ne_top)
open scoped ENNReal
set_option exponentiation.threshold 500
variable (r : Row) (ν : Pair) (o : Vec 5 ℝ × Vec 6 ℝ)

theorem plainMass_eq (z : Pair) : plainMass r o z = (∏ i, plainAt (Row.signed r.wideMasses) r.smooth₁ r.step₁ (o.1 i) (z.1 i)) *
    ∏ i, plainAt (Row.signed r.narrowMasses) r.smooth₂ r.step₂ (o.2 i) (z.2 i) := by
  simp only [plainMass, smoothed, indep₂_apply, plainAt]
  exact mean_table_prod r (fun i x => gauss √r.smooth₁ (r.step₁ * x + o.1 i) (z.1 i)) fun i x => gauss √r.smooth₂ (r.step₂ * x + o.2 i) (z.2 i)
theorem tiltedMass_eq (z : Pair) : tiltedMass r ν o z =
    (∏ i, tiltedAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i) (z.1 i)) *
      ∏ i, tiltedAt (Row.signed r.narrowMasses) r.v₂ r.smooth₂ r.step₂ (ν.2 i) (o.2 i) (z.2 i) := by
  have e := exp_logRatio r ν (s := 1)
  simp only [one_mul] at e
  simp only [tiltedMass, tiltedAt]
  rw [← mean_table_prod r
    (fun i x => .ofReal (exp (ratioAt r.v₁ r.step₁ (ν.1 i) x)) * gauss √r.smooth₁ (r.step₁ * x + o.1 i) (z.1 i - ν.1 i))
    fun i x => .ofReal (exp (ratioAt r.v₂ r.step₂ (ν.2 i) x)) * gauss √r.smooth₂ (r.step₂ * x + o.2 i) (z.2 i - ν.2 i)]
  refine congrArg _ (funext fun x => ?_)
  rw [e, smoothed, indep₂_apply, prod_mul_distrib, prod_mul_distrib, mul_mul_mul_comm]; rfl
theorem tiltTotal_eq : tiltTotal r ν = (∏ i, totalAt (Row.signed r.wideMasses) r.v₁ r.step₁ (ν.1 i)) *
    ∏ i, totalAt (Row.signed r.narrowMasses) r.v₂ r.step₂ (ν.2 i) := by
  have e := exp_logRatio r ν (s := 1)
  simp only [one_mul] at e
  simp only [tiltTotal, e, totalAt]
  rw [mean_table_prod r (fun i x => .ofReal (exp (ratioAt r.v₁ r.step₁ (ν.1 i) x))) fun i x => .ofReal (exp (ratioAt r.v₂ r.step₂ (ν.2 i) x)),
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
theorem plainAt_ne_top (μ : PMF ℤ) (V Δ o : ℝ) (z : ℤ) : plainAt μ V Δ o z ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc plainAt μ V Δ o z ≤ ∑' x, μ x := ENNReal.tsum_le_tsum fun x => mul_le_of_le_one_right' (PMF.coe_le_one _ _)
    _ = 1 := μ.tsum_coe
theorem tsum_ratio {n : ℕ} (T P : Fin n → ℤ → ℝ≥0∞) (hP : ∀ i z, P i z ≠ ⊤) :
    ∑' z : Fin n → ℤ, (∏ i, T i (z i)) ^ (256 : ℝ) / (∏ i, P i (z i)) ^ (255 : ℝ) = ∏ i, ∑' z, T i z ^ (256 : ℝ) / P i z ^ (255 : ℝ) := by
  rw [← Subgaussian.tsum_pi (B := fun _ : Fin n => ℤ) fun i z => T i z ^ (256 : ℝ) / P i z ^ (255 : ℝ)]
  refine tsum_congr fun z => ?_
  rw [← ENNReal.prod_rpow_of_nonneg (by norm_num), ← ENNReal.prod_rpow_of_nonneg (by norm_num),
    prod_div_of_ne_top _ _ _ fun i => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hP _ _)]
theorem tsum_pair {A B : Type} (T P : A → ℝ≥0∞) (T' P' : B → ℝ≥0∞) (hP : ∀ a, P a ≠ ⊤) (hP' : ∀ b, P' b ≠ ⊤) :
    ∑' z : A × B, (T z.1 * T' z.2) ^ (256 : ℝ) / (P z.1 * P' z.2) ^ (255 : ℝ) =
      (∑' a, T a ^ (256 : ℝ) / P a ^ (255 : ℝ)) * ∑' b, T' b ^ (256 : ℝ) / P' b ^ (255 : ℝ) := by
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hP' b))) (.inl (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hP a)))]
  ring

/-- One part: the product of the bounds of its places, and of their totals. -/
theorem part_le {n : ℕ} {N d ψ : Fin n → ℝ} (d1 : ∀ i, d i ≤ 1 / 1000) (lo : ∀ i, 1 - d i ≤ N i) (hi : ∀ i, N i ≤ 1) (hψ : ∀ i, 0 ≤ ψ i) :
    (∀ i, 0 ≤ 1 + 256 * (N i - 1) + ψ i) ∧ ∏ i, (1 + 256 * (N i - 1) + ψ i) ≤ exp (∑ i, ψ i - 256 * ∑ i, (1 - N i)) ∧
    1 - ∑ i, (1 - N i) ≤ ∏ i, N i ∧ ∏ i, N i ≤ 1 ∧ 0 ≤ ∑ i, (1 - N i) ∧ ∑ i, (1 - N i) ≤ ∑ i, d i := by
  have p (i) : 0 ≤ 1 + 256 * (N i - 1) + ψ i := by linarith [d1 i, lo i, hψ i]
  have q (i) : 0 ≤ N i := by linarith [d1 i, lo i]
  refine ⟨p, ?_, one_sub_sum_le_prod _ (fun i => sub_nonneg.2 (hi i)) q fun i => by simp, prod_le_one₀ (fun i _ => q i) fun i _ => hi i,
    sum_nonneg fun i _ => sub_nonneg.2 (hi i), sum_le_sum fun i _ => by linarith [lo i]⟩
  rw [mul_sum, ← sum_sub_distrib, exp_sum]
  exact prod_le_prod₀ (fun i _ => p i) fun i _ => by linarith [add_one_le_exp (ψ i - 256 * (1 - N i))]

theorem spread_le : spread r ≤ 0.002 := by cases r <;> norm_num [spread, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n]
theorem bits_add (x y : ℝ) : bits (x + y) = bits x * bits y := by rw [bits, bits, bits, ← rpow_add two_pos, neg_add]
theorem bits_anti {x y : ℝ} (h : x ≤ y) : bits y ≤ bits x := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
theorem excess_le {ν : Pair} (h : ShortShift ν) : excess ν ≤ bits 59.4 := by
  have h1 : ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) + 12 * (∑ i, ν.2 i ^ 2 : ℤ) ≤ 3140 ^ 2 := by exact_mod_cast h.1
  have n1 : (0 : ℝ) ≤ (∑ i, ν.2 i ^ 2 : ℤ) := Int.cast_nonneg (sum_nonneg fun i _ => sq_nonneg _)
  have a : bits 23.3 ≤ 9.69 / 10 ^ 8 := by
    have : bits 23.3 ^ 10 = 1 / 2 ^ 233 := by rw [← bits_natCast, bits, bits, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by rw [this]; norm_num)
  have b : bits 81 ≤ 4 * bits 82.7 := by
    have := bits_anti (x := 82.7) (y := 83) (by norm_num)
    have e1 := bits_natCast 81; have e2 := bits_natCast 83
    have : bits 83 ≤ bits 82.7 := this
    push_cast at e1 e2; rw [e1]; rw [e2] at this; norm_num at this ⊢; linarith
  have c : bits 20.6 ≤ 1 / 2 ^ 20 := (bits_anti (x := (20 : ℕ)) (by norm_num)).trans_eq (bits_natCast 20)
  have e1 : bits 82.7 = bits 59.4 * bits 23.3 := by rw [← bits_add]; norm_num
  have e2 : bits 80 = bits 59.4 * bits 20.6 := by rw [← bits_add]; norm_num
  have p := bits_pos 59.4; have p2 := bits_pos 82.7
  have s : bits 82.7 * (∑ i, ν.1 i ^ 2 : ℤ) + bits 81 * (∑ i, ν.2 i ^ 2 : ℤ) ≤ bits 82.7 * 3140 ^ 2 := by nlinarith
  unfold excess
  nlinarith

/-- Lemma 6 from the bound at one place. -/
theorem tableBounds_of (H : Places) : TableBounds := by
  intro r ν ω₀ h hω
  have u₁ := under_wide r; have u₂ := under_narrow r
  have sm := half_small (r := r) h
  have p82 := bits_pos 82.7; have p81 := bits_pos 81
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := part_le (ψ := fun i => bits 82.7 * (ν.1 i : ℝ) ^ 2) (fun i => by linarith [sm.1 i])
    (fun i => u₁.low _ (ν.1 i) (step₁_pos r) (sm.1 i)) (fun i => u₁.total_le (step₁_pos r) _) fun i => mul_nonneg (bits_pos _).le (sq_nonneg _)
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := part_le (ψ := fun i => bits 81 * (ν.2 i : ℝ) ^ 2) (fun i => by linarith [sm.2 i])
    (fun i => u₂.low _ (ν.2 i) (step₂_pos r) (sm.2 i)) (fun i => u₂.total_le (step₂_pos r) _) fun i => mul_nonneg (bits_pos _).le (sq_nonneg _)
  have s := (sum_half_le (r := r) h).trans (spread_le r)
  rw [← sum_div] at a5 b5
  have ex := excess_le h
  have e52 : bits 52 = 1 / 2 ^ 52 := by simpa using bits_natCast 52
  have e80 : bits 80 = 1 / 2 ^ 80 := by simpa using bits_natCast 80
  have e59 : bits 59.4 ≤ 1 / 2 ^ 59 := (bits_anti (x := (59 : ℕ)) (by norm_num)).trans_eq (bits_natCast 59)
  have xs : excess ν = ∑ i, bits 82.7 * (ν.1 i : ℝ) ^ 2 + ∑ i, bits 81 * (ν.2 i : ℝ) ^ 2 + bits 80 := by
    simp only [excess, ← mul_sum]; push_cast; rfl
  have c0 : 0 ≤ ∑ i, bits 82.7 * (ν.1 i : ℝ) ^ 2 := sum_nonneg fun i _ => mul_nonneg p82.le (sq_nonneg _)
  have d0 : 0 ≤ ∑ i, bits 81 * (ν.2 i : ℝ) ^ 2 := sum_nonneg fun i _ => mul_nonneg p81.le (sq_nonneg _)
  have moment (o : Vec 5 ℝ × Vec 6 ℝ) : ∑' z, tiltedMass r ν o z ^ (256 : ℝ) / plainMass r o z ^ (255 : ℝ) ≤ .ofReal
      ((∏ i, (1 + 256 * (totalAt (Row.signed r.wideMasses) r.v₁ r.step₁ (ν.1 i) - 1) + bits 82.7 * (ν.1 i : ℝ) ^ 2)) *
        ∏ i, (1 + 256 * (totalAt (Row.signed r.narrowMasses) r.v₂ r.step₂ (ν.2 i) - 1) + bits 81 * (ν.2 i : ℝ) ^ 2)) := by
    simp only [tiltedMass_eq, plainMass_eq]
    rw [tsum_pair (fun z : Vec 5 ℤ => ∏ i, tiltedAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i) (z i)) (fun z => ∏ i, plainAt (Row.signed r.wideMasses) r.smooth₁ r.step₁ (o.1 i) (z i))
        (fun z : Vec 6 ℤ => ∏ i, tiltedAt (Row.signed r.narrowMasses) r.v₂ r.smooth₂ r.step₂ (ν.2 i) (o.2 i) (z i)) (fun z => ∏ i, plainAt (Row.signed r.narrowMasses) r.smooth₂ r.step₂ (o.2 i) (z i))
        (fun _ => ENNReal.prod_ne_top fun _ _ => plainAt_ne_top _ _ _ _ _) (fun _ => ENNReal.prod_ne_top fun _ _ => plainAt_ne_top _ _ _ _ _),
      tsum_ratio (fun i => tiltedAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i)) (fun i => plainAt (Row.signed r.wideMasses) r.smooth₁ r.step₁ (o.1 i)) fun _ _ => plainAt_ne_top _ _ _ _ _,
      tsum_ratio (fun i => tiltedAt (Row.signed r.narrowMasses) r.v₂ r.smooth₂ r.step₂ (ν.2 i) (o.2 i)) (fun i => plainAt (Row.signed r.narrowMasses) r.smooth₂ r.step₂ (o.2 i)) fun _ _ => plainAt_ne_top _ _ _ _ _,
      ENNReal.ofReal_mul (prod_nonneg fun i _ => a0 i), ENNReal.ofReal_prod_of_nonneg fun i _ => a0 i, ENNReal.ofReal_prod_of_nonneg fun i _ => b0 i]
    exact mul_le_mul' (prod_le_prod' fun i _ => (H r).1 _ _ (by exact_mod_cast size_le_iff_abs.1 h.2.1 i))
      (prod_le_prod' fun i _ => (H r).2 _ _ (by exact_mod_cast size_le_iff_abs.1 h.2.2 i))
  have up := mul_le_mul a1 b1 (prod_nonneg fun i _ => b0 i) (exp_pos _).le
  rw [← exp_add] at up
  rw [tiltTotal_eq, xs]
  rw [xs] at ex
  generalize ∑ i, (1 - totalAt (Row.signed r.wideMasses) r.v₁ r.step₁ (ν.1 i)) = A at *
  generalize ∑ i, (1 - totalAt (Row.signed r.narrowMasses) r.v₂ r.step₂ (ν.2 i)) = B at *
  generalize ∏ i, totalAt (Row.signed r.wideMasses) r.v₁ r.step₁ (ν.1 i) = N at *
  generalize ∏ i, totalAt (Row.signed r.narrowMasses) r.v₂ r.step₂ (ν.2 i) = M at *
  generalize ∑ i, bits 82.7 * (ν.1 i : ℝ) ^ 2 = C at *
  generalize ∑ i, bits 81 * (ν.2 i : ℝ) ^ 2 = D at *
  have AB : A + B ≤ 1 / 2 ^ 52 := by norm_num at *; linarith
  have low : 1 - A - B ≤ N * M := by nlinarith [mul_le_mul a2 b2 (by linarith) (by linarith), mul_nonneg a4 b4]
  have top : N * M ≤ 1 := mul_le_one₀ a3 (by linarith) b3
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun o => (moment o).trans (ENNReal.ofReal_le_ofReal (up.trans ?_)), ex, lack_le h hω, far_le h hω⟩
  have y : |C - 256 * A + (D - 256 * B)| ≤ 1 / 2 ^ 43 := abs_le.2 ⟨by linarith, by linarith⟩
  have t := (abs_le.1 (abs_exp_sub_one_sub_id_le (y.trans (by norm_num)))).2
  have q : (C - 256 * A + (D - 256 * B)) ^ 2 ≤ (1 / 2 ^ 43) ^ 2 := by rw [← sq_abs]; gcongr
  linarith

end MoulinTables.Moment
