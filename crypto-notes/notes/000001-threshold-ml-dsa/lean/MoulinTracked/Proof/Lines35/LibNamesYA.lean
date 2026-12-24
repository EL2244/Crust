import MoulinTracked.Proof.Lines35.LibNamesExp
import Moulin.Proof.Renyi.LpNelson

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical Nat NNReal

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi

def evn (n : ℕ) : ℕ := 2 * ((n + 1) / 2)

noncomputable def Gn (n : ℕ) : ℝ := if n = 1 then 0 else (((evn n : ℝ) - 1) / √2) ^ n / n !

lemma Gn_nonneg (n : ℕ) : 0 ≤ Gn n := by
  unfold Gn
  split_ifs with h
  · exact le_rfl
  · rcases n with _ | n
    · simp
    · have : (1 : ℝ) ≤ evn (n + 1) := by exact_mod_cast (by unfold evn; omega : 1 ≤ evn (n + 1))
      have : (0 : ℝ) ≤ evn (n + 1) - 1 := by linarith
      positivity

lemma mom_h (q k : ℕ) (hq : 1 ≤ q) : ∫ y, h k y ^ (2 * q) ∂γ1 ≤ (√(2 * q - 1) ^ k) ^ (2 * q) := by
  have h1 := nelson1 q hq k (fun m => if m = k then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, Nat.lt_succ_self, if_true, ite_pow, one_pow, mul_ite,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
  have h2 := nrm_pow_nat (μ := γ1) (even_two_mul q) (by omega) (h k)
  push_cast at h2
  rw [← h2]
  exact pow_le_pow_left₀ (nrm_nonneg _ _) (abs_le_of_sq_le_sq' h1 (by positivity)).2 _

lemma amgm_pad {κ : Type} (I : Finset κ) (g : κ → ℝ) {e : ℕ} (he : Even e) (h0 : 0 < e) (hI : I.card ≤ e) :
    |∏ i ∈ I, g i| ≤ ((e : ℝ) - I.card) / e + ∑ i ∈ I, g i ^ e / e := by
  have e0 : (0 : ℝ) < e := by exact_mod_cast h0
  have hI' : (I.card : ℝ) ≤ e := by exact_mod_cast hI
  have h := Real.geom_mean_le_arith_mean_weighted (insertNone I) (fun o => o.elim (((e : ℝ) - I.card) / e) fun _ => 1 / e)
    (fun o => o.elim 1 fun i => |g i| ^ e)
    (fun o _ => by cases o <;> simp only [Option.elim] <;> [exact div_nonneg (by linarith) e0.le; positivity])
    (by rw [sum_insertNone]; simp only [Option.elim, sum_const, nsmul_eq_mul]; field_simp; ring)
    (fun o _ => by cases o <;> simp only [Option.elim] <;> positivity)
  rw [prod_insertNone, sum_insertNone] at h
  simp only [Option.elim, Real.one_rpow, one_mul, mul_one, one_div, Real.pow_rpow_inv_natCast (abs_nonneg _) h0.ne'] at h
  simp only [he.pow_abs] at h
  rw [abs_prod]
  refine h.trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma fac_two (m : ℕ) : 2 ^ m * (m ! : ℝ) ^ 2 ≤ (2 * m)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : (0 : ℝ) ≤ 2 ^ m * (m ! : ℝ) ^ 2 := by positivity
    calc (2 : ℝ) ^ (m + 1) * ((m + 1) * m !) ^ 2 = (2 * (m + 1) * (m + 1)) * (2 ^ m * (m ! : ℝ) ^ 2) := by ring
      _ ≤ ((2 * m + 1 + 1) * (2 * m + 1)) * ((2 * m)! : ℝ) := mul_le_mul (by nlinarith) ih h2 (by positivity)
      _ = _ := by ring

theorem mixed {κ : Type} [Fintype κ] (m : κ → ℕ) :
    |∫ y, ∏ i, h (2 * m i) y ∂γ1| / ∏ i, √((2 * m i)! : ℝ) ≤ Gn (∑ i, m i) * Nat.multinomial univ m := by
  set I := univ.filter fun i => m i ≠ 0 with hI
  have hp : ∀ y, ∏ i, h (2 * m i) y = ∏ i ∈ I, h (2 * m i) y := fun y =>
    (prod_subset (subset_univ I) fun i _ hi => by
      have : m i = 0 := by simpa [hI] using hi
      rw [this, h_zero]).symm
  have hs : ∑ i, m i = ∑ i ∈ I, m i := (sum_subset (subset_univ I) fun i _ hi => by simpa [hI] using hi).symm
  have hc : I.card ≤ ∑ i, m i := by
    rw [hs, card_eq_sum_ones]; exact sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hi).2
  have r0 := mul_nonneg (Gn_nonneg (∑ i, m i)) (Nat.cast_nonneg (Nat.multinomial univ m))
  by_cases h1 : I.card = 1
  · obtain ⟨i, hi⟩ := card_eq_one.1 h1
    have hm : m i ≠ 0 := (mem_filter.1 (hi ▸ mem_singleton_self i : i ∈ I)).2
    have := herm_ortho (2 * m i) 0
    simp only [h_zero, mul_one, if_neg (show 2 * m i ≠ 0 by omega)] at this
    simp only [hp, hi, prod_singleton, this, abs_zero, zero_div]
    exact r0
  by_cases h0 : I.card = 0
  · have : ∀ i, m i = 0 := fun i => by_contra fun h => by
      have : 0 < I.card := card_pos.2 ⟨i, (mem_filter.2 ⟨mem_univ i, h⟩ : i ∈ I)⟩
      omega
    obtain rfl : m = fun _ => 0 := funext this
    simp [h_zero, Gn, Nat.multinomial]
  set n := ∑ i, m i with hn
  obtain ⟨q, hq⟩ : ∃ q, q = (n + 1) / 2 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set N : κ → ℝ := fun i => √(2 * q - 1) ^ (2 * m i) with hN
  have N0 : ∀ i, 0 < N i := fun i => pow_pos (Real.sqrt_pos.2 (by linarith)) _
  have ai : ∀ i, AllMom γ1 fun y => (N i)⁻¹ * h (2 * m i) y := fun i => (allMom_h _).const_mul _
  have k1 : |∫ y, ∏ i ∈ I, ((N i)⁻¹ * h (2 * m i) y) ∂γ1| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (AllMom.prod I fun i _ => ai i).integrable.abs
      ((integrable_const _).add (integrable_finsetSum I fun i _ => ((ai i).pow (2 * q)).integrable.div_const _))
      fun y => amgm_pad I _ (even_two_mul q) (by omega) (by omega)).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (integrable_finsetSum I fun i _ => ((ai i).pow (2 * q)).integrable.div_const _),
      integral_finsetSum I fun i _ => ((ai i).pow (2 * q)).integrable.div_const _]
    have k2 : ∀ i ∈ I, ∫ y, ((N i)⁻¹ * h (2 * m i) y) ^ (2 * q) / ((2 * q : ℕ) : ℝ) ∂γ1 ≤ 1 / ((2 * q : ℕ) : ℝ) := fun i _ => by
      rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      simp only [mul_pow]
      rw [integral_const_mul, inv_pow, inv_mul_le_iff₀ (pow_pos (N0 i) _), mul_one]
      exact mom_h q _ hq1
    refine (add_le_add le_rfl (sum_le_sum k2)).trans (le_of_eq ?_)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sum_const, nsmul_eq_mul]
    have : ((2 * q : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  simp only [prod_mul_distrib] at k1
  rw [integral_const_mul, abs_mul, abs_of_pos (prod_pos fun i _ => inv_pos.2 (N0 i)), prod_inv_distrib,
    inv_mul_le_iff₀ (prod_pos fun i _ => N0 i), mul_one] at k1
  have k3 : ∏ i ∈ I, N i = (2 * q - 1 : ℝ) ^ n := by
    simp only [hN, pow_mul, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * q - 1 by linarith)]
    rw [prod_pow_eq_pow_sum, ← hs]
  have k4 : √2 ^ n * ∏ i, ((m i)! : ℝ) ≤ ∏ i, √((2 * m i)! : ℝ) := by
    rw [hn, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← pow_mul, mul_comm (m i) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    exact fac_two _
  have k5 : (∏ i, ((m i)! : ℝ)) * Nat.multinomial univ m = n ! := by exact_mod_cast Nat.multinomial_spec univ m
  have p0 : 0 < ∏ i, ((m i)! : ℝ) := prod_pos fun i _ => by positivity
  simp only [hp]
  rw [Gn, if_neg (by omega), show (evn n : ℝ) = 2 * q by rw [evn, ← hq]; push_cast; ring, ← k5, div_pow]
  calc _ ≤ (2 * q - 1 : ℝ) ^ n / (√2 ^ n * ∏ i, ((m i)! : ℝ)) :=
        div_le_div₀ (pow_nonneg (by linarith) _) (k3 ▸ k1) (by positivity) k4
    _ = _ := by
        have : (Nat.multinomial univ m : ℝ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos _ _).ne'
        field_simp

end MoulinTracked.Proof.Signs35.Names
