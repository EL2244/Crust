import Common.Regularity.Proof.WindowsFew
/-! # The mean of the bound for windows is at most 2^-200

Above 85 slots the sums of squares decide. A run of s coefficients takes two neighbouring exponents that sum to 256. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem total_le_mixed (R : Runs) {psi : Fq → ℝ} (hs : Shape psi) {J : Finset (Fin 256)} {m : ℕ} (h1 : m * #J ≤ 256)
    (h2 : 256 ≤ (m + 1) * #J) {u v : ℝ} (hu : power psi m ≤ u) (hv : power psi (m + 1) ≤ v) :
    total psi J ≤ u ^ ((m + 1) * #J - 256) * v ^ (256 - m * #J) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 256 - m * #J := ⟨_, rfl⟩
  have e1 : (m + 1) * #J = m * #J + #J := by ring
  have bs : b ≤ #J := by omega
  have cb : #{p : Fin #J | (p : ℕ) < b} = b := by rw [Fin.card_filter_val_lt, min_eq_right bs]
  have cn : #{p : Fin #J | ¬(p : ℕ) < b} = #J - b := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin #J))) (fun p => (p : ℕ) < b)
    rw [card_univ, Fintype.card_fin, cb] at this
    omega
  refine (R psi J (fun p => if (p : ℕ) < b then m + 1 else m) hs ?_).trans ?_
  · rw [sum_ite, sum_const, sum_const, cb, cn, smul_eq_mul, smul_eq_mul]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le bs
    rw [ha, Nat.add_sub_cancel_left]
    rw [ha] at h1 hb
    have : m * (b + a) + b = 256 := by omega
    nlinarith
  · simp only [apply_ite (power psi)]
    rw [prod_ite, prod_const, prod_const, cb, cn, ← hb, show (m + 1) * #J - 256 = #J - b by omega, mul_comm]
    have := power_nonneg hs m
    have := power_nonneg hs (m + 1)
    have := this.trans hv
    gcongr
    exact pow_nonneg (‹0 ≤ power psi m›.trans hu) _

/-- The check of one range of slot counts, on whole numbers in units of 1/16. -/
def Fits (m a b u v u' v' E : ℕ) : Prop := ∀ s ∈ Icc a b, (u ^ ((m + 1) * s - 256) * v ^ (256 - m * s)) ^ 5 *
  (u' ^ ((m + 1) * s - 256) * v' ^ (256 - m * s)) ^ 6 * 2 ^ E ≤ 8380417 ^ (5 * s) * 16 ^ (11 * s)
instance {m a b u v u' v' E : ℕ} : Decidable (Fits m a b u v u' v' E) := by unfold Fits; infer_instance

theorem mean_many (R : Runs) (P : PartMean) {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW)
    {m a b u v u' v' E : ℕ} (a0 : 0 < a) (h1 : m * b ≤ 256) (h2 : 256 ≤ (m + 1) * a) (hu : power psiY m ≤ u / 16)
    (hv : power psiY (m + 1) ≤ v / 16) (hu' : power psiW m ≤ u' / 16) (hv' : power psiW (m + 1) ≤ v' / 16)
    (fits : Fits m a b u v u' v' E) : 𝔼 A, part a b psiY psiW A ≤ (b + 1 - a : ℕ) * (2 ^ 256 / 2 ^ E) := by
  refine (P a b psiY psiW (fun _ => 1 / 2 ^ E) hY hW a0 fun J ha hb => ?_).trans ?_
  · have k1 : m * #J ≤ 256 := (Nat.mul_le_mul_left m hb).trans h1
    have k2 : 256 ≤ (m + 1) * #J := h2.trans (Nat.mul_le_mul_left _ ha)
    refine (both_le hY hW (total_le_mixed R hY k1 k2 hu hv) (total_le_mixed R hW k1 k2 hu' hv')).trans ?_
    have f := fits #J (mem_Icc.2 ⟨ha, hb⟩)
    have e1 : (m + 1) * #J = m * #J + #J := by ring
    have ij : ((m + 1) * #J - 256) + (256 - m * #J) = #J := by omega
    generalize (m + 1) * #J - 256 = i at *
    generalize 256 - m * #J = j at *
    have f' : ((u : ℝ) ^ i * v ^ j) ^ 5 * ((u' : ℝ) ^ i * v' ^ j) ^ 6 * 2 ^ E ≤ 8380417 ^ (5 * #J) * 16 ^ (11 * #J) := by
      exact_mod_cast f
    have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
    have d (x y : ℝ) : (x / 16) ^ i * (y / 16) ^ j = x ^ i * y ^ j / 16 ^ #J := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, ij]
    rw [eq, d, d, le_div_iff₀ (by positivity)]
    generalize (u : ℝ) ^ i * v ^ j = X at *
    generalize (u' : ℝ) ^ i * v' ^ j = Y at *
    rw [show (X / 16 ^ #J / 8380417 ^ #J) ^ 5 * (Y / 16 ^ #J) ^ 6 * 2 ^ E =
      X ^ 5 * Y ^ 6 * 2 ^ E / (8380417 ^ (5 * #J) * 16 ^ (11 * #J)) by
        rw [mul_comm 5, mul_comm 11, pow_mul, pow_mul]; field_simp]
    exact div_le_one_of_le₀ f' (by positivity)
  · refine (sum_le_card_nsmul _ _ (2 ^ 256 / 2 ^ E) fun s _ => ?_).trans_eq (by rw [Nat.card_Icc, nsmul_eq_mul])
    have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    rw [mul_one_div]
    gcongr

theorem zero_le_part {a b : ℕ} {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) (A : Mat) :
    0 ≤ part a b psiY psiW A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => (hW.2 _).1) (prod_nonneg fun _ _ => (hY.2 _).1)

/-- The mean of a square root, by the inequality between the two means of X/c and c. -/
theorem expect_sqrt_le {α : Type} [Fintype α] [Nonempty α] {X : α → ℝ} (X0 : ∀ a, 0 ≤ X a) {k c y : ℝ} (k0 : 0 ≤ k)
    (c0 : 0 < c) (hX : 𝔼 a, X a ≤ y) (h : k * y ≤ c ^ 2) : 𝔼 a, √(k * X a) ≤ c := by
  have pt (a : α) : √(k * X a) ≤ k / (2 * c) * X a + c / 2 := by
    have e := Real.sq_sqrt (mul_nonneg k0 (X0 a))
    rw [show k / (2 * c) * X a + c / 2 = (k * X a + c ^ 2) / (2 * c) by field_simp, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(k * X a) - c)]
  refine (expect_le_expect fun a _ => pt a).trans ?_
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have : k / (2 * c) * 𝔼 a, X a ≤ c / 2 := by
    refine (mul_le_mul_of_nonneg_left hX (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem meanEta_of (R : Runs) (P : PartMean) (D : Dirichlet) : MeanEta := by
  intro G hG
  obtain ⟨g4, g2, -⟩ := sumsG D
  obtain ⟨f4, f2, -⟩ := sumsF D
  obtain ⟨s1, s2, s3⟩ := spread_powers D hG
  have lg {t : ℝ} (t0 : 0 ≤ t) := lift_powers (shapeG D) t0 g4 g2
  have lf {t : ℝ} (t0 : 0 ≤ t) := lift_powers (shapeF D) t0 f4 f2
  have sg {t : ℝ} (t0 : 0 ≤ t) := shape_lift t0 (shapeG D)
  have sf {t : ℝ} (t0 : 0 ≤ t) := shape_lift t0 (shapeF D)
  have t8 : (0 : ℝ) ≤ 1 / 2 ^ 8 := by positivity
  have t16 : (0 : ℝ) ≤ 1 / 2 ^ 16 := by positivity
  have t7 : (0 : ℝ) ≤ 1 / 2 ^ 7 := by positivity
  have t13 : (0 : ℝ) ≤ 1 / 2 ^ 13 := by positivity
  have t14 : (0 : ℝ) ≤ 1 / 2 ^ 14 := by positivity
  have c0 : (0 : ℝ) < 1 / 2 ^ 205 := by positivity
  have m1 := expect_sqrt_le (zero_le_part (sg t8) (sf t8)) (k := 2 ^ 976) (by positivity) c0
    (mean_many R P (sg t8) (sf t8) (m := 2) (a := 86) (b := 128) (u := 4807) (v := 2769) (u' := 13087) (v' := 11049)
      (E := 1660) (by norm_num) (by norm_num) (by norm_num) ((lg t8).2.1.trans (by norm_num))
      ((lg t8).2.2.trans (by norm_num)) ((lf t8).2.1.trans (by norm_num)) ((lf t8).2.2.trans (by norm_num))
      (by decide +kernel)) (by norm_num)
  have m2 := expect_sqrt_le (zero_le_part (sg t16) (sf t16)) (k := 2 ^ 1921) (by positivity) c0
    (mean_many R P (sg t16) (sf t16) (m := 1) (a := 129) (b := 256) (u := 6139) (v := 2729) (u' := 18415) (v' := 10913)
      (E := 2600) (by norm_num) (by norm_num) (by norm_num) ((lg t16).1.trans (by norm_num))
      ((lg t16).2.1.trans (by norm_num)) ((lf t16).1.trans (by norm_num)) ((lf t16).2.1.trans (by norm_num))
      (by decide +kernel)) (by norm_num)
  have m3 := expect_sqrt_le (zero_le_part hG.1 (sf t7)) (k := 2 ^ 1033) (by positivity) c0
    (mean_many R P hG.1 (sf t7) (m := 2) (a := 86) (b := 128) (u := 2985) (v := 2985) (u' := 19353) (v' := 11236)
      (E := 1710) (by norm_num) (by norm_num) (by norm_num) (s2.trans (by norm_num)) (s3.trans (by norm_num))
      ((lf t7).2.1.trans (by norm_num)) ((lf t7).2.2.trans (by norm_num)) (by decide +kernel)) (by norm_num)
  have m4 := expect_sqrt_le (zero_le_part hG.1 (sf t13)) (k := 2 ^ 1886) (by positivity) c0
    (mean_many R P hG.1 (sf t13) (m := 1) (a := 129) (b := 160) (u := 4093) (v := 2985) (u' := 32737) (v' := 10919)
      (E := 2557) (by norm_num) (by norm_num) (by norm_num) (s1.trans (by norm_num)) (s2.trans (by norm_num))
      ((lf t13).1.trans (by norm_num)) ((lf t13).2.1.trans (by norm_num)) (by decide +kernel)) (by norm_num)
  have m5 := expect_sqrt_le (zero_le_part hG.1 (sf t14)) (k := 2 ^ 2031) (by positivity) c0
    (mean_many R P hG.1 (sf t14) (m := 1) (a := 161) (b := 256) (u := 4093) (v := 2985) (u' := 24553) (v' := 10915)
      (E := 2704) (by norm_num) (by norm_num) (by norm_num) (s1.trans (by norm_num)) (s2.trans (by norm_num))
      ((lf t14).1.trans (by norm_num)) ((lf t14).2.1.trans (by norm_num)) (by decide +kernel)) (by norm_num)
  have m0 := mean_few D P
  refine ⟨fun A => ?_, ?_⟩
  · have := zero_le_part (a := 1) (b := 85) (shape_gz D) (shape_fr D) A
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) this) (mul_nonneg (by norm_num)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) (by norm_num)
  · simp only [eta, expect_add_distrib, ← mul_expect, Fintype.expect_const]
    refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left m0 (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add m1 m2) (by norm_num))) (add_le_add (add_le_add m3 m4) m5)) le_rfl).trans ?_
    norm_num

end Common.Regularity.Windows
