import Common.Tools.Subgaussian
import Common.Tools.QuadraticBasis
/-! # The largest stretch of a matrix of subgaussian entries

A top eigenvector, scaled and rounded, is a short integer vector that is stretched almost as much. A union bound over the
short integer vectors then bounds the chance of a large stretch. -/
noncomputable section
namespace Graupel.Keygen.Whole.MatrixTail
open Classical Finset Real Common Common.Subgaussian
open scoped ENNReal
variable {X ι κ : Type} [Fintype ι] [Fintype κ] {P : PMF X} {v : ℝ}

/-- A real vector with a large stretch gives a short integer vector with almost this stretch. -/
theorem exists_int (U : ι → κ → ℝ) {lam K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : (Fintype.card ι : ℝ) / 4 ≤ ρ ^ 2)
    (hK : ρ < K) (h : ∃ y : ι → ℝ, lam * ∑ i, y i ^ 2 < ∑ j, (∑ i, y i * U i j) ^ 2) :
    ∃ y : ι → ℤ, ∑ i, (y i : ℝ) ^ 2 ≤ (K + ρ) ^ 2 ∧ 0 < ∑ i, (y i : ℝ) ^ 2 ∧
      lam * (1 - ρ ^ 2 / K ^ 2) * ∑ i, (y i : ℝ) ^ 2 < ∑ j, (∑ i, y i * U i j) ^ 2 := by
  set M : ι → ι → ℝ := fun i l => ∑ j, U i j * U l j with hMdef
  obtain ⟨e, μ, he, pars, form, -⟩ := diagonal M (L := ∑ i, ∑ l, |M i l|)
    (fun i => single_le_sum (f := fun i => ∑ l, |M i l|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
    (fun l => sum_le_sum fun i _ => single_le_sum (f := fun l => |M i l|) (fun _ _ => abs_nonneg _) (mem_univ l))
  have hM (x : ι → ℝ) : ∑ j, (∑ i, x i * U i j) ^ 2 = ∑ k, μ k * (∑ i, e k i * x i) ^ 2 := by
    rw [← form]
    calc ∑ j, (∑ i, x i * U i j) ^ 2 = ∑ j, ∑ i, ∑ l, U i j * U l j * x i * x l := by
          refine sum_congr rfl fun j _ => ?_
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
      _ = ∑ i, ∑ l, ∑ j, U i j * U l j * x i * x l := sum_comm.trans (sum_congr rfl fun i _ => sum_comm)
      _ = _ := by simp only [hMdef, sum_mul]
  have hμ (k : ι) : 0 ≤ μ k := by
    have h1 := hM (e k)
    have h2 : ∑ l, μ l * (∑ i, e l i * e k i) ^ 2 = μ k := by simp [he]
    rw [← h2, ← h1]
    exact sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨x, hx⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, lam < μ k := by
    by_contra hn
    push Not at hn
    rw [hM, pars, mul_sum] at hx
    exact absurd (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hn k) (sq_nonneg _)) (not_le.2 hx)
  set y : ι → ℤ := fun i => round (K * e k i) with hy
  set N := ∑ i, (y i : ℝ) ^ 2 with hN
  set p := ∑ i, e k i * (y i : ℝ) with hp
  have unit : ∑ i, e k i * e k i = 1 := by simpa using he k k
  have near : N - 2 * K * p + K ^ 2 ≤ ρ ^ 2 := by
    calc N - 2 * K * p + K ^ 2 = N - 2 * K * p + K ^ 2 * ∑ i, e k i * e k i := by rw [unit, mul_one]
      _ = ∑ i, (K * e k i - y i) ^ 2 := by
          rw [hN, hp, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ _i : ι, (1 / 4 : ℝ) := sum_le_sum fun i _ => by
          have h1 := abs_le.1 (abs_sub_round (K * e k i))
          have h2 : (y i : ℝ) = round (K * e k i) := rfl
          rw [h2]; nlinarith [h1.1, h1.2]
      _ ≤ ρ ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; linarith
  have hpN : p ^ 2 ≤ N := by
    rw [hN, pars]
    exact single_le_sum (f := fun l => (∑ i, e l i * (y i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
  have hK0 : 0 < K := hρ0.trans_lt hK
  have hD : 0 < K ^ 2 - ρ ^ 2 := by nlinarith
  have hN0 : 0 ≤ N := (sq_nonneg p).trans hpN
  have hp0 : 0 < p := by
    by_contra hn
    nlinarith [mul_nonneg hK0.le (neg_nonneg.2 (not_lt.1 hn))]
  have hNpos : 0 < N := (pow_pos hp0 2).trans_le hpN
  refine ⟨y, ?_, hNpos, ?_⟩
  · have h1 : p ≤ √N := Real.le_sqrt_of_sq_le hpN
    have h2 : √N ^ 2 = N := Real.sq_sqrt hN0
    have h3 : (√N - K) ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h4 : √N - K ≤ ρ := (abs_le_of_sq_le_sq' h3 hρ0).2
    rw [← hN, ← h2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  · have h1 : N + (K ^ 2 - ρ ^ 2) ≤ 2 * K * p := by linarith
    have h2 : (N + (K ^ 2 - ρ ^ 2)) ^ 2 ≤ (2 * K * p) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : (K ^ 2 - ρ ^ 2) * N ≤ p ^ 2 * K ^ 2 := by nlinarith [sq_nonneg (N - (K ^ 2 - ρ ^ 2))]
    have h4 : (1 - ρ ^ 2 / K ^ 2) * N = (K ^ 2 - ρ ^ 2) * N / K ^ 2 := by field_simp
    have h5 : (1 - ρ ^ 2 / K ^ 2) * N ≤ p ^ 2 := by rw [h4, div_le_iff₀ (by positivity)]; exact h3
    have h6 : 0 < (1 - ρ ^ 2 / K ^ 2) * N := by rw [h4]; positivity
    rw [← hN, hM, mul_assoc]
    calc lam * ((1 - ρ ^ 2 / K ^ 2) * N) < μ k * ((1 - ρ ^ 2 / K ^ 2) * N) := mul_lt_mul_of_pos_right hk h6
      _ ≤ μ k * p ^ 2 := mul_le_mul_of_nonneg_left h5 (hμ k)
      _ ≤ _ := single_le_sum (f := fun l => μ l * (∑ i, e l i * (y i : ℝ)) ^ 2)
          (fun l _ => mul_nonneg (hμ l) (sq_nonneg _)) (mem_univ k)

/-- The number of integer points in a ball, by a Gaussian weight. -/
theorem count {s : ℝ} (hs : 0 < s) (B : ℝ) : ∑' y : ι → ℤ, ind (∑ i, (y i : ℝ) ^ 2 ≤ B) ≤
    .ofReal (exp (B / (2 * s ^ 2)) * Gauss.theta s 0 ^ Fintype.card ι) := by
  have ht := Gauss.theta_pos hs 0
  calc ∑' y : ι → ℤ, ind (∑ i, (y i : ℝ) ^ 2 ≤ B)
      ≤ ∑' y : ι → ℤ, ENNReal.ofReal (exp (B / (2 * s ^ 2))) * ∏ i, ENNReal.ofReal (Gauss.rho s ((y i : ℝ) - 0)) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        by_cases h : ∑ i, (y i : ℝ) ^ 2 ≤ B
        · simp only [Gauss.rho, sub_zero]
          rw [ind_pos h, ← ofReal_exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (one_le_exp ?_)
          rw [← sum_div, sum_neg_distrib, ← add_div]
          exact div_nonneg (by linarith) (by positivity)
        · rw [ind_neg h]; exact zero_le
    _ = _ := by
        rw [ENNReal.tsum_mul_left, tsum_pi fun (_ : ι) (b : ℤ) => ENNReal.ofReal (Gauss.rho s ((b : ℝ) - 0)),
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Gauss.rho_pos _ _).le) (Gauss.summable_rho hs 0), prod_const, card_univ,
          ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_pow ht.le]
        rfl

/-- A proxy passes to some of the coordinates. -/
theorem proxy_comp {φ : X → ι → ℝ} (h : Proxy P φ v) {e : κ → ι} (he : Function.Injective e) :
    Proxy P (fun x k => φ x (e k)) v := by
  intro a
  have key (g : ℝ → ι → ℝ) (g0 : ∀ i, g 0 i = 0) : ∑ k, g (a k) (e k) = ∑ i, g (Function.extend e a 0 i) i :=
    Fintype.sum_of_injective e he _ _
      (fun i hi => by rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi ⟨k, hk⟩]; exact g0 i)
      fun k => by rw [he.extend_apply]
  have h1 := h (Function.extend e a 0)
  rw [← key (fun t _ => t ^ 2) fun _ => by simp] at h1
  refine le_of_eq_of_le ?_ h1
  congr 1; funext x
  rw [key (fun t i => t * φ x i) fun _ => zero_mul _]

theorem proxy_transpose {U : X → ι → κ → ℝ} (h : Proxy P (fun x (p : ι × κ) => U x p.1 p.2) v) :
    Proxy P (fun x (p : κ × ι) => U x p.2 p.1) v :=
  proxy_comp (φ := fun x (p : ι × κ) => U x p.1 p.2) h (e := Prod.swap) Prod.swap_injective

/-- A fixed combination of the rows has the proxy of the entries times its squared length. -/
theorem proxy_rows {U : X → ι → κ → ℝ} (h : Proxy P (fun x (p : ι × κ) => U x p.1 p.2) v) (y : ι → ℝ) :
    Proxy P (fun x j => ∑ i, y i * U x i j) (v * ∑ i, y i ^ 2) := by
  intro a
  have h1 := h fun p => y p.1 * a p.2
  have e1 (x : X) : ∑ p : ι × κ, y p.1 * a p.2 * U x p.1 p.2 = ∑ j, a j * ∑ i, y i * U x i j := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ p : ι × κ, (y p.1 * a p.2) ^ 2 = (∑ i, y i ^ 2) * ∑ j, a j ^ 2 := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e1, e2, ← mul_assoc] at h1
  exact h1

/-- The chance that some real vector is stretched by more than the root of lam. -/
theorem tail [Countable X] {U : X → ι → κ → ℝ} (h : Proxy P (fun x (p : ι × κ) => U x p.1 p.2) v) (hv : 0 < v)
    {lam K ρ s t : ℝ} (hρ0 : 0 ≤ ρ) (hρ : (Fintype.card ι : ℝ) / 4 ≤ ρ ^ 2) (hK : ρ < K) (hs : 0 < s)
    (ht : 0 ≤ t) (hT : Fintype.card κ * v * (1 + t) ≤ lam * (1 - ρ ^ 2 / K ^ 2)) :
    mean P (fun x => ind (∃ y : ι → ℝ, lam * ∑ i, y i ^ 2 < ∑ j, (∑ i, y i * U x i j) ^ 2)) ≤
      .ofReal (exp ((K + ρ) ^ 2 / (2 * s ^ 2)) * Gauss.theta s 0 ^ Fintype.card ι *
        exp (-(Fintype.card κ * t ^ 2 / (4 * (1 + t))))) := by
  set c := lam * (1 - ρ ^ 2 / K ^ 2)
  set E : (ι → ℤ) → X → Prop := fun y x =>
    0 < ∑ i, (y i : ℝ) ^ 2 ∧ c * ∑ i, (y i : ℝ) ^ 2 < ∑ j, (∑ i, y i * U x i j) ^ 2 with hE
  have one (y : ι → ℤ) : mean P (fun x => ind (E y x)) ≤ .ofReal (exp (-(Fintype.card κ * t ^ 2 / (4 * (1 + t))))) := by
    by_cases hy : 0 < ∑ i, (y i : ℝ) ^ 2
    · refine le_trans (mean_mono P fun x _ => ?_) ((proxy_rows h fun i => (y i : ℝ)).len (mul_pos hv hy) ht
        (T := c * ∑ i, (y i : ℝ) ^ 2) (by nlinarith [mul_le_mul_of_nonneg_right hT hy.le]))
      split_ifs with hx
      · exact (ind_neg fun hh => absurd hx (not_le.2 hh.2)).le
      · exact ind_le_one _
    · exact (mean_le P fun x _ => (ind_neg fun hh => hy hh.1).le).trans zero_le
  calc mean P (fun x => ind (∃ y : ι → ℝ, lam * ∑ i, y i ^ 2 < ∑ j, (∑ i, y i * U x i j) ^ 2))
      ≤ mean P fun x => ∑' y : ι → ℤ, ind (∑ i, (y i : ℝ) ^ 2 ≤ (K + ρ) ^ 2) * ind (E y x) := by
        refine mean_mono P fun x _ => ?_
        by_cases hx : ∃ y : ι → ℝ, lam * ∑ i, y i ^ 2 < ∑ j, (∑ i, y i * U x i j) ^ 2
        · obtain ⟨y, h1, h2⟩ := exists_int (U x) hρ0 hρ hK hx
          refine le_trans ?_ (ENNReal.le_tsum y)
          rw [ind_pos hx, ind_pos h1, ind_pos (show E y x from h2), mul_one]
        · rw [ind_neg hx]; exact zero_le
    _ = ∑' y : ι → ℤ, ind (∑ i, (y i : ℝ) ^ 2 ≤ (K + ρ) ^ 2) * mean P fun x => ind (E y x) := by
        simp only [← mean_mul]
        unfold mean
        simp only [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' y : ι → ℤ, ind (∑ i, (y i : ℝ) ^ 2 ≤ (K + ρ) ^ 2) *
          .ofReal (exp (-(Fintype.card κ * t ^ 2 / (4 * (1 + t))))) :=
        ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (one y)
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (pow_nonneg (Gauss.theta_pos hs 0).le _))]
        exact mul_le_mul' (count hs _) le_rfl

/-- A matrix and its transpose have the same largest stretch. -/
theorem dual (U : ι → κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ y : ι → ℝ, ∑ j, (∑ i, y i * U i j) ^ 2 ≤ lam * ∑ i, y i ^ 2) (w : κ → ℝ) :
    ∑ i, (∑ j, U i j * w j) ^ 2 ≤ lam * ∑ j, w j ^ 2 := by
  set y : ι → ℝ := fun i => ∑ j, U i j * w j with hy
  set N := ∑ i, y i ^ 2 with hN
  have hw : 0 ≤ ∑ j, w j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : N = ∑ j, (∑ i, y i * U i j) * w j := by
    calc N = ∑ i, ∑ j, y i * U i j * w j := sum_congr rfl fun i _ => by
          rw [sq]; nth_rewrite 2 [hy]; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_comm]; simp only [sum_mul]
  have cs : N ^ 2 ≤ (∑ j, (∑ i, y i * U i j) ^ 2) * ∑ j, w j ^ 2 := by
    rw [e]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : N * N ≤ N * (lam * ∑ j, w j ^ 2) := by nlinarith [mul_le_mul_of_nonneg_right (h y) hw]
  rcases (sum_nonneg fun i _ => sq_nonneg (y i) : 0 ≤ N).eq_or_lt with h0 | h0
  · exact h0.ge.trans (mul_nonneg hlam hw)
  · exact le_of_mul_le_mul_left h1 h0
end Graupel.Keygen.Whole.MatrixTail
