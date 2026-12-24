import Moulin.Proof.Renyi.HermAlg

open Finset PowerSeries
open scoped BigOperators Classical Nat

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi

noncomputable def HS (c y : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun k => c ^ k * He k y / k !

noncomputable def GQ (t : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun k => if Even k then t ^ (k / 2) / (2 ^ (k / 2) * (k / 2)!) else 0

def Ode (F : ℝ⟦X⟧) (a b : ℝ) : Prop := constantCoeff F = 1 ∧ d⁄dX F = (C a + C b * X) * F

lemma ode_coeff {F : ℝ⟦X⟧} {a b : ℝ} : d⁄dX F = (C a + C b * X) * F ↔
    coeff 1 F = a * coeff 0 F ∧ ∀ n, coeff (n + 2) F * (n + 2) = a * coeff (n + 1) F + b * coeff n F := by
  rw [PowerSeries.ext_iff]
  have e0 : coeff 0 ((C a + C b * X) * F) = a * coeff 0 F := by
    rw [add_mul, map_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_zero_X_mul]; ring
  have e1 : ∀ n, coeff (n + 1) ((C a + C b * X) * F) = a * coeff (n + 1) F + b * coeff n F := fun n => by
    rw [add_mul, map_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  constructor
  · intro h
    refine ⟨by simpa [coeff_derivative, e0] using h 0, fun n => ?_⟩
    have := h (n + 1)
    rw [coeff_derivative, e1] at this
    rw [← this]; push_cast; ring
  · rintro ⟨h0, h1⟩ n
    rcases n with _ | n
    · rw [coeff_derivative, e0, ← h0]; simp
    · rw [coeff_derivative, e1, ← h1]; push_cast; ring

lemma Ode.unique {F G : ℝ⟦X⟧} {a b : ℝ} (hF : Ode F a b) (hG : Ode G a b) : F = G := by
  obtain ⟨f1, f2⟩ := ode_coeff.1 hF.2
  obtain ⟨g1, g2⟩ := ode_coeff.1 hG.2
  have h0 : coeff 0 F = coeff 0 G := by simp only [coeff_zero_eq_constantCoeff_apply, hF.1, hG.1]
  have key : ∀ n, coeff n F = coeff n G ∧ coeff (n + 1) F = coeff (n + 1) G := by
    intro n
    induction n with
    | zero => exact ⟨h0, by rw [zero_add, f1, g1, h0]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := (f2 n).trans (by rw [ih.1, ih.2, ← g2 n] : _ = coeff (n + 2) G * (n + 2))
      exact mul_right_cancel₀ (by positivity) h
  exact PowerSeries.ext fun n => (key n).1

lemma Ode.mul {F G : ℝ⟦X⟧} {a b a' b' : ℝ} (hF : Ode F a b) (hG : Ode G a' b') : Ode (F * G) (a + a') (b + b') :=
  ⟨by rw [map_mul, hF.1, hG.1, one_mul], by
    rw [Derivation.leibniz, hF.2, hG.2, map_add, map_add, smul_eq_mul, smul_eq_mul]; ring⟩

lemma ode_prod {κ : Type} (s : Finset κ) (F : κ → ℝ⟦X⟧) (a b : κ → ℝ) (h : ∀ i ∈ s, Ode (F i) (a i) (b i)) :
    Ode (∏ i ∈ s, F i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma ode_HS (c y : ℝ) : Ode (HS c y) (c * y) (-c ^ 2) := by
  obtain ⟨r0, r1, r2⟩ := herm_rec
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply]; simp [HS, r0], ode_coeff.2 ⟨by simp [HS, r0, r1], fun n => ?_⟩⟩
  simp only [HS, coeff_mk, r2, Nat.factorial_succ]
  have : (n ! : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

lemma ode_GQ (t : ℝ) : Ode (GQ t) 0 t := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply]; simp [GQ], ode_coeff.2 ⟨by simp [GQ], fun n => ?_⟩⟩
  simp only [GQ, coeff_mk, zero_mul, zero_add]
  by_cases h : Even n
  · obtain ⟨j, rfl⟩ := h
    rw [if_pos ⟨j + 1, by ring⟩, if_pos ⟨j, rfl⟩, show (j + j + 2) / 2 = j + 1 by omega, show (j + j) / 2 = j by omega,
      Nat.factorial_succ]
    have : (j ! : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  · rw [if_neg h, if_neg fun h' => h ((Nat.even_add.1 h').2 even_two)]; simp

theorem HS_sum {κ : Type} (s : Finset κ) (c y : κ → ℝ) :
    HS 1 (∑ i ∈ s, c i * y i) = (∏ i ∈ s, HS (c i) (y i)) * GQ (∑ i ∈ s, c i ^ 2 - 1) := by
  have h := (ode_prod s _ _ _ fun i _ => ode_HS (c i) (y i)).mul (ode_GQ (∑ i ∈ s, c i ^ 2 - 1))
  refine (ode_HS 1 _).unique ?_
  convert h using 1
  · ring
  · rw [sum_neg_distrib]; ring

def Dom (F G : ℝ⟦X⟧) : Prop := ∀ n, |coeff n F| ≤ coeff n G

lemma Dom.mul {F G F' G' : ℝ⟦X⟧} (h : Dom F G) (h' : Dom F' G') : Dom (F * F') (G * G') := fun n => by
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

lemma dom_prod {κ : Type} (s : Finset κ) (F G : κ → ℝ⟦X⟧) (h : ∀ i ∈ s, Dom (F i) (G i)) :
    Dom (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => intro n; simp only [prod_empty, coeff_one]; split_ifs <;> simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma coeff_mul_nonneg {F G : ℝ⟦X⟧} (hF : ∀ n, 0 ≤ coeff n F) (hG : ∀ n, 0 ≤ coeff n G) (n : ℕ) : 0 ≤ coeff n (F * G) := by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (hF _) (hG _)

lemma coeff_prod_nonneg {κ : Type} (s : Finset κ) (F : κ → ℝ⟦X⟧) (h : ∀ i n, 0 ≤ coeff n (F i)) (n : ℕ) :
    0 ≤ coeff n (∏ i ∈ s, F i) :=
  (abs_nonneg _).trans (dom_prod s F F (fun i _ m => (abs_of_nonneg (h i m)).le) n)

lemma deriv_prod_le {κ : Type} (s : Finset κ) (F : κ → ℝ⟦X⟧) (h0 : ∀ i n, 0 ≤ coeff n (F i)) (h1 : ∀ i, coeff 0 (F i) = 1) :
    ∀ n, coeff n (d⁄dX (∏ i ∈ s, F i)) ≤ coeff n ((∑ i ∈ s, d⁄dX (F i)) * ∏ i ∈ s, F i) := by
  have hd : ∀ i n, 0 ≤ coeff n (d⁄dX (F i)) := fun i n => by
    rw [coeff_derivative]; exact mul_nonneg (h0 i _) (by positivity)
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | insert i s hi ih =>
    intro n
    have hP := coeff_prod_nonneg s F h0
    rw [prod_insert hi, sum_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul, map_add, map_add, add_comm]
    refine add_le_add ?_ ?_
    · rw [show d⁄dX (F i) * (F i * ∏ j ∈ s, F j) = ((∏ j ∈ s, F j) * d⁄dX (F i)) * F i by ring,
        coeff_mul n (_ * _) (F i)]
      have := single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 ((∏ j ∈ s, F j) * d⁄dX (F i)) * coeff p.2 (F i))
        (fun p _ => mul_nonneg (coeff_mul_nonneg hP (hd i) _) (h0 i _)) (mem_antidiagonal.2 (add_zero n) : (n, 0) ∈ antidiagonal n)
      simpa only [h1, mul_one] using this
    · rw [show (∑ j ∈ s, d⁄dX (F j)) * (F i * ∏ j ∈ s, F j) = F i * ((∑ j ∈ s, d⁄dX (F j)) * ∏ j ∈ s, F j) by ring,
        coeff_mul, coeff_mul n (F i)]
      exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ih _) (h0 i _)

theorem prod_le_exp {κ : Type} (s : Finset κ) (F : κ → ℝ⟦X⟧) (h0 : ∀ i n, 0 ≤ coeff n (F i)) (h1 : ∀ i, coeff 0 (F i) = 1)
    (p E : ℕ → ℝ) (N : ℕ) (hp : ∀ r, r < N → ∑ i ∈ s, coeff (r + 1) (F i) ≤ p (r + 1)) (hE0 : 1 ≤ E 0)
    (hE : ∀ n, n < N → ∑ r ∈ range (n + 1), p (r + 1) * (r + 1) * E (n - r) ≤ E (n + 1) * (n + 1)) :
    ∀ n, n ≤ N → coeff n (∏ i ∈ s, F i) ≤ E n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, map_prod, prod_eq_one fun i _ => by
        rw [← coeff_zero_eq_constantCoeff_apply, h1]]
      exact hE0
    · have h := deriv_prod_le s F h0 h1 n
      rw [coeff_derivative, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (∑ i ∈ s, d⁄dX (F i)) * coeff j (∏ i ∈ s, F i))] at h
      refine le_of_mul_le_mul_right (h.trans (le_trans (sum_le_sum fun r hr => ?_) (hE n (by omega)))) (by positivity)
      have hr' := mem_range.1 hr
      rw [map_sum]
      simp only [coeff_derivative, ← sum_mul]
      have h2 := hp r (by omega)
      have h3 : 0 ≤ ∑ i ∈ s, coeff (r + 1) (F i) := sum_nonneg fun i _ => h0 i _
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) (ih _ (by omega) (by omega))
        (coeff_prod_nonneg s F h0 _) (mul_nonneg (h3.trans h2) (by positivity))

end MoulinTracked.Proof.Signs35.Names
