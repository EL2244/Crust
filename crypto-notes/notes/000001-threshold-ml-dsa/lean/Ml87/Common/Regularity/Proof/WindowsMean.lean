import Ml87.Common.Regularity.Proof.WindowsFew
-- A copy of `Common.Regularity.Proof.WindowsMean` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The mean of the bound for windows -/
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
def Fits (m a b u v u' v' E : ℕ) : Prop := ∀ s ∈ Icc a b, (u ^ ((m + 1) * s - 256) * v ^ (256 - m * s)) ^ 7 *
  (u' ^ ((m + 1) * s - 256) * v' ^ (256 - m * s)) ^ 8 * 2 ^ E ≤ 8380417 ^ (7 * s) * 16 ^ (15 * s)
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
    have f' : ((u : ℝ) ^ i * v ^ j) ^ 7 * ((u' : ℝ) ^ i * v' ^ j) ^ 8 * 2 ^ E ≤ 8380417 ^ (7 * #J) * 16 ^ (15 * #J) := by
      exact_mod_cast f
    have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
    have d (x y : ℝ) : (x / 16) ^ i * (y / 16) ^ j = x ^ i * y ^ j / 16 ^ #J := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, ij]
    rw [eq, d, d, le_div_iff₀ (by positivity)]
    generalize (u : ℝ) ^ i * v ^ j = X at *
    generalize (u' : ℝ) ^ i * v' ^ j = Y at *
    rw [show (X / 16 ^ #J / 8380417 ^ #J) ^ 7 * (Y / 16 ^ #J) ^ 8 * 2 ^ E =
      X ^ 7 * Y ^ 8 * 2 ^ E / (8380417 ^ (7 * #J) * 16 ^ (15 * #J)) by
        rw [mul_comm 7, mul_comm 15, pow_mul, pow_mul]; field_simp]
    exact div_le_one_of_le₀ f' (by positivity)
  · refine (sum_le_card_nsmul _ _ (2 ^ 256 / 2 ^ E) fun s _ => ?_).trans_eq (by rw [Nat.card_Icc, nsmul_eq_mul])
    have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    rw [mul_one_div]
    gcongr

theorem zero_le_part {a b : ℕ} {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) (A : Mat) :
    0 ≤ part a b psiY psiW A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => (hW.2 _).1) (prod_nonneg fun _ _ => (hY.2 _).1)

end Common.Regularity.Windows
