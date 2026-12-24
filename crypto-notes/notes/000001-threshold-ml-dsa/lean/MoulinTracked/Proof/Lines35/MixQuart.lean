import MoulinTracked.Proof.Lines35.MixVec

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Mix

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}

def Four (U : Matrix ι ι ℝ) (h : ℝ) : Prop := ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
  |∑ c, U c i * U c j * (U c k * U c l)| ≤ h / Fintype.card ι

lemma pair_sum (hU : Flat U) (i k l : ι) :
    ∑ c, U c i * U c i * (U c k * U c l) = (if k = l then 1 else 0) / (Fintype.card ι : ℝ) := by
  have h := congrFun (congrFun hU.orth k) l
  simp only [Matrix.mul_apply, transpose_apply, one_apply] at h
  simp only [← pow_two, hU.flat, ← mul_sum, h]
  ring

lemma four_le (hU : Flat U) {h : ℝ} (h0 : 0 ≤ h) (h4 : Four U h) (p q : ι × ι) :
    |∑ c, U c p.1 * U c p.2 * (U c q.1 * U c q.2)| ≤ ((if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0) +
      (if q = p then 1 else 0) + (if q = p.swap then 1 else 0) + h) / Fintype.card ι := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  have key : ∀ a b d : ι, (∀ c, U c i * U c j * (U c k * U c l) = U c a * U c a * (U c b * U c d)) →
      |∑ c, U c i * U c j * (U c k * U c l)| = (if b = d then 1 else 0) / (Fintype.card ι : ℝ) := fun a b d e => by
    rw [sum_congr rfl fun c _ => e c, pair_sum hU, abs_of_nonneg (by positivity)]
  simp only [Prod.mk.injEq, Prod.swap]
  have fin : ∀ {x y : ℝ}, x ≤ y → x / Fintype.card ι ≤ y / Fintype.card ι := fun hx =>
    div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)
  have ind : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
  have n1 := mul_nonneg (ind (i = j)) (ind (k = l))
  have n2 := ind (k = i ∧ l = j)
  have n3 := ind (k = j ∧ l = i)
  by_cases h1 : i = j
  · subst h1; rw [key i k l fun c => rfl]; refine fin ?_; rw [if_pos (rfl : i = i), one_mul]; linarith
  by_cases h2 : i = k
  · subst h2; rw [key i j l fun c => by ring]; refine fin ?_
    rw [show (if j = l then (1 : ℝ) else 0) = if i = i ∧ l = j then 1 else 0 by simp [eq_comm]]; linarith
  by_cases h3 : i = l
  · subst h3; rw [key i j k fun c => by ring]; refine fin ?_
    rw [show (if j = k then (1 : ℝ) else 0) = if k = j ∧ i = i then 1 else 0 by simp [eq_comm]]; linarith
  by_cases h5 : j = k
  · subst h5; rw [key j i l fun c => by ring, if_neg h3]; exact fin (by linarith)
  by_cases h6 : j = l
  · subst h6; rw [key j i k fun c => by ring, if_neg h2]; exact fin (by linarith)
  by_cases h7 : k = l
  · subst h7; rw [key k i j fun c => by ring, if_neg h1]; exact fin (by rw [if_neg h1] at n1; linarith)
  exact (h4 i j k l h1 h2 h3 h5 h6 h7).trans (fin (by linarith))

theorem quartic (hU : Flat U) {h : ℝ} (h0 : 0 ≤ h) (h4 : Four U h) (θ : ι → ℝ) :
    ∑ c, ((U *ᵥ θ) c ^ 2) ^ 2 ≤ (3 * (∑ a, θ a ^ 2) ^ 2 + h * ((∑ a, |θ a|) ^ 2) ^ 2) / Fintype.card ι := by
  set a : ι × ι → ℝ := fun p => θ p.1 * θ p.2 with ha
  have e1 : ∀ c, (U *ᵥ θ) c ^ 2 = ∑ p : ι × ι, a p * (U c p.1 * U c p.2) := fun c => by
    rw [pow_two, mulVec, dotProduct, sum_mul_sum, ← Fintype.sum_prod_type']
    exact sum_congr rfl fun p _ => by simp only [ha]; ring
  have e2 : ∑ c, ((U *ᵥ θ) c ^ 2) ^ 2 = ∑ p : ι × ι, ∑ q : ι × ι, a p * a q * ∑ c, U c p.1 * U c p.2 * (U c q.1 * U c q.2) := by
    simp only [e1]
    simp only [pow_two, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun c _ => by ring
  have s1 : ∑ p : ι × ι, |a p| * (if p.1 = p.2 then 1 else 0) = ∑ i, θ i ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simp [ha, pow_two]
  have s2 : ∑ p : ι × ι, |a p| * |a p| = (∑ i, θ i ^ 2) ^ 2 := by
    rw [pow_two (∑ i, θ i ^ 2), sum_mul_sum, ← Fintype.sum_prod_type']
    exact sum_congr rfl fun p _ => by rw [abs_mul_abs_self]; simp only [ha]; ring
  have s3 : ∑ p : ι × ι, |a p| = (∑ i, |θ i|) ^ 2 := by
    rw [pow_two, sum_mul_sum, ← Fintype.sum_prod_type']
    exact sum_congr rfl fun p _ => abs_mul _ _
  have s4 : ∀ p : ι × ι, a p.swap = a p := fun p => mul_comm _ _
  rw [e2]
  calc _ ≤ ∑ p : ι × ι, ∑ q : ι × ι, |a p| * |a q| * (((if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0) +
        (if q = p then 1 else 0) + (if q = p.swap then 1 else 0) + h) / Fintype.card ι) :=
        sum_le_sum fun p _ => sum_le_sum fun q _ => (le_abs_self _).trans (by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (four_le hU h0 h4 p q) (by positivity))
    _ = ((∑ p : ι × ι, |a p| * (if p.1 = p.2 then 1 else 0)) * (∑ q : ι × ι, |a q| * (if q.1 = q.2 then 1 else 0)) +
        ∑ p : ι × ι, |a p| * |a p| + ∑ p : ι × ι, |a p| * |a p.swap| + h * ((∑ p, |a p|) * ∑ q, |a q|)) / Fintype.card ι := by
        rw [sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div]
        refine sum_congr rfl fun p _ => ?_
        have t1 : |a p| * |a p| = ∑ q, |a p| * |a q| * if q = p then 1 else 0 := by simp
        have t2 : |a p| * |a p.swap| = ∑ q, |a p| * |a q| * if q = p.swap then 1 else 0 := by simp
        rw [t1, t2, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ = _ := by simp only [s4]; rw [s1, s2, s3]; ring

lemma row_le (hU : Flat U) (θ : ι → ℝ) (c : ι) : (U *ᵥ θ) c ^ 2 ≤ (∑ a, |θ a|) ^ 2 / Fintype.card ι := by
  have e : ∀ a, |U c a| = √(1 / (Fintype.card ι : ℝ)) := fun a => by rw [← hU.flat c a, Real.sqrt_sq_eq_abs]
  have h1 : |(U *ᵥ θ) c| ≤ √(1 / (Fintype.card ι : ℝ)) * ∑ a, |θ a| := by
    rw [mulVec, dotProduct, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => by rw [abs_mul, e]))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma abs_sq_le (θ : ι → ℝ) : (∑ a, |θ a|) ^ 2 ≤ (univ.filter fun a => θ a ≠ 0).card * ∑ a, θ a ^ 2 := by
  rw [← sum_filter_of_ne (s := univ) (p := fun a => θ a ≠ 0) (f := fun a => |θ a|) fun a _ h e => h (by rw [e, abs_zero]),
    ← sum_filter_of_ne (s := univ) (p := fun a => θ a ≠ 0) (f := fun a => θ a ^ 2) fun a _ h e => h (by rw [e]; simp)]
  simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := univ.filter fun a => θ a ≠ 0) (f := fun a => |θ a|)

def PolOK (N J p : ℕ) (h z Lam : ℝ) : Prop := 0 ≤ Lam ∧ 0 ≤ z ∧ ∀ n ≤ 2 * J, ∃ u R : ℝ, 0 < u ∧ 0 ≤ R ∧
  (∀ x, 0 ≤ x → x ≤ u * n / N → ∑ k ∈ range (p * J + 1), Gn k * x ^ k ≤ 1 + x ^ 2 * R) ∧
  Nat.multinomial univ (fun _ : Fin p => J) * Real.exp (u ^ 2 * (3 + h * n ^ 2) / N * R) *
    ((J / Real.exp 1) ^ J / u ^ J) ^ p ≤ (Lam * z ^ n) ^ p

lemma pow_le_exp {A : ℝ} (hA : 0 ≤ A) {J : ℕ} (hJ : 1 ≤ J) : A ^ J ≤ (J / Real.exp 1) ^ J * Real.exp A := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : A ≤ J / Real.exp 1 * Real.exp (A / J) := by
    have := Real.add_one_le_exp (A / J - 1)
    rw [Real.exp_sub, sub_add_cancel, div_le_iff₀ hJ'] at this
    exact this.trans_eq (by ring)
  refine (pow_le_pow_left₀ hA h1 J).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hJ'.ne']

theorem vec_le (hU : Flat U) {h z Lam : ℝ} (h0 : 0 ≤ h) (h4 : Four U h) {J p : ℕ} (hJ : 1 ≤ J) (hp : Even p)
    (hp0 : p ≠ 0) (hL : PolOK (Fintype.card ι) J p h z Lam) (θ : ι → ℝ)
    (hn : (univ.filter fun a => θ a ≠ 0).card ≤ 2 * J) :
    nrm (γ ι) p (wick (piP (lf (U *ᵥ θ) ^ (2 * J)))) ≤
      (2 * J)! * (Lam * (Real.exp (∑ a, θ a ^ 2) * z ^ (univ.filter fun a => θ a ≠ 0).card)) := by
  obtain ⟨L0, z0, hL⟩ := hL
  set n := (univ.filter fun a => θ a ≠ 0).card
  set A := ∑ a, θ a ^ 2 with hA
  obtain ⟨u, R, u0, R0, hS, hM⟩ := hL n hn
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_pow_le_pow_left₀ hp0 (by positivity) ?_
  rw [nrm_pow_nat hp hp0]
  rcases A0.eq_or_lt with e | Ap
  · have : θ = 0 := funext fun a => pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 e.symm a (mem_univ a))
    have z : wick (piP (lf (U *ᵥ θ) ^ (2 * J))) = fun _ => 0 := by
      funext y; simp [this, lf, piP, wick, show J ≠ 0 by omega]
    rw [z]; simp only [zero_pow hp0, integral_zero]; positivity
  have hB : (∑ a, |θ a|) ^ 2 ≤ n * A := abs_sq_le θ
  have B0 : 0 ≤ (∑ a, |θ a|) ^ 2 := sq_nonneg _
  have hx : ∀ c, u / A * (U *ᵥ θ) c ^ 2 ≤ u * n / Fintype.card ι := fun c =>
    (mul_le_mul_of_nonneg_left ((row_le hU θ c).trans (div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)))
      (by positivity)).trans_eq (by field_simp)
  have hq : ∑ c, (u / A * (U *ᵥ θ) c ^ 2) ^ 2 ≤ u ^ 2 * (3 + h * n ^ 2) / Fintype.card ι := by
    simp only [mul_pow, ← mul_sum]
    have := (quartic hU h0 h4 θ).trans (div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ B0 hB 2) h0) _) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by rw [← hA]; field_simp)
  have hP : ∏ c, ∑ k ∈ range (p * J + 1), Gn k * (u / A * (U *ᵥ θ) c ^ 2) ^ k ≤
      Real.exp (u ^ 2 * (3 + h * n ^ 2) / Fintype.card ι * R) := by
    calc _ ≤ ∏ c, Real.exp ((u / A * (U *ᵥ θ) c ^ 2) ^ 2 * R) :=
          prod_le_prod₀ (fun c _ => sum_nonneg fun k _ => mul_nonneg (Gn_nonneg k) (by positivity)) fun c _ =>
            (hS _ (by positivity) (hx c)).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
      _ = Real.exp ((∑ c, (u / A * (U *ᵥ θ) c ^ 2) ^ 2) * R) := by rw [← Real.exp_sum, sum_mul]
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hq R0)
  refine (mom_vec _ J p (show 0 < u / A by positivity)).trans ?_
  rw [mul_pow ((2 * J)! : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hA' : (A ^ J / u ^ J) ^ p ≤ ((J / Real.exp 1) ^ J / u ^ J) ^ p * Real.exp A ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right (pow_le_exp A0 hJ) (by positivity)).trans_eq
      (by ring)) p
  calc _ ≤ (Nat.multinomial univ (fun _ : Fin p => J) : ℝ) * (Real.exp (u ^ 2 * (3 + h * n ^ 2) / Fintype.card ι * R) *
        (((J / Real.exp 1) ^ J / u ^ J) ^ p * Real.exp A ^ p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [div_eq_mul_inv _ ((u / A) ^ _), ← inv_pow, inv_div, mul_comm p J, pow_mul, div_pow, mul_comm J p]
        exact mul_le_mul hP hA' (by positivity) (Real.exp_pos _).le
    _ ≤ (Lam * z ^ n) ^ p * Real.exp A ^ p := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

end MoulinTracked.Proof.Lines35.Mix
