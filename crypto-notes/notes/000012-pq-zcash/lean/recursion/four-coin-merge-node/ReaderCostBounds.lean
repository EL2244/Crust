import Mathlib
namespace AnchoredLines
open Finset

lemma exp_golden_lower : (5.04298:ℝ) ≤ Real.exp 1.618 := by
  have := Real.sum_le_exp_of_nonneg (x := 1.618) (by norm_num) 13
  refine le_trans ?_ this
  simp only [Finset.sum_range_succ, Nat.factorial]
  norm_num

lemma xx_le (x : ℝ) (hx : 0 ≤ x) : x * (1+x) ≤ 0.84 * Real.exp x := by
  have e1 : Real.exp x = Real.exp 1.618 * (Real.exp ((x-1.618)/2))^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h2 : 1 + (x-1.618)/2 ≤ Real.exp ((x-1.618)/2) := by
    have := Real.add_one_le_exp ((x-1.618)/2); linarith
  have h3 : (1 + (x-1.618)/2)^2 ≤ (Real.exp ((x-1.618)/2))^2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  have h4 : 5.04298 * (1 + (x-1.618)/2)^2 ≤ Real.exp x := by
    rw [e1]; exact mul_le_mul exp_golden_lower h3 (sq_nonneg _) (Real.exp_pos _).le
  nlinarith [sq_nonneg (x-1.617)]

lemma one_sub_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 - t ≤ Real.exp (-t - t^2/2) := by
  have hb := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Nat.factorial] at hb
  norm_num at hb
  have h2 : (1-t) * Real.exp t ≤ 1 - t^2/2 := by
    have := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1)
    have h3 : 0 ≤ t^3 := by positivity
    have h4 : 0 ≤ t^4 := by positivity
    nlinarith
  have h3 : 1 - t^2/2 ≤ Real.exp (-(t^2/2)) := by
    have := Real.add_one_le_exp (-(t^2/2)); linarith
  have e : Real.exp (-t - t^2/2) * Real.exp t = Real.exp (-(t^2/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have : (1-t) * Real.exp t ≤ Real.exp (-t - t^2/2) * Real.exp t := by rw [e]; linarith
  exact le_of_mul_le_mul_right this (Real.exp_pos _)

lemma core (M : ℕ) (hM : 4 ≤ M) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (M*τ) * ((1-τ)^M * (1 + M*τ + τ)) ≤ 0.84 := by
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  set x : ℝ := M*τ with hx
  have hx0 : 0 ≤ x := by positivity
  have hp : (1-τ)^M ≤ Real.exp (-x - x*τ/2) := by
    have := pow_le_pow_left₀ (sub_nonneg.2 h1) (one_sub_le τ h0 h1) M
    rw [← Real.exp_nat_mul] at this
    convert this using 2; rw [hx]; ring
  have hee : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hen := Real.exp_pos (-x)
  rcases le_total 1 x with h | h
  · have a1 : 1 + x + τ ≤ (1+x) * Real.exp (x*τ/2) := by
      have := Real.add_one_le_exp (x*τ/2)
      have b : (1+x) * (x*τ/2+1) ≤ (1+x) * Real.exp (x*τ/2) :=
        mul_le_mul_of_nonneg_left this (by linarith)
      have c : 0 ≤ τ * (x*(1+x) - 2) := mul_nonneg h0 (by nlinarith)
      nlinarith
    have a2 : (1-τ)^M * (1+x+τ) ≤ Real.exp (-x - x*τ/2) * ((1+x) * Real.exp (x*τ/2)) :=
      mul_le_mul hp a1 (by linarith) (Real.exp_pos _).le
    have e : Real.exp (-x - x*τ/2) * ((1+x) * Real.exp (x*τ/2)) = (1+x) * Real.exp (-x) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [e] at a2
    have a3 := mul_le_mul_of_nonneg_left a2 hx0
    have a4 := mul_le_mul_of_nonneg_right (xx_le x hx0) hen.le
    nlinarith
  · have hτ : τ ≤ 1/4 := by nlinarith
    have a1 : (1-τ)^M ≤ Real.exp (-x) :=
      hp.trans (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hx0 h0]))
    have a2 : x * Real.exp (-x) ≤ 0.37 := by
      have b1 : x ≤ Real.exp (x-1) := by have := Real.add_one_le_exp (x-1); linarith
      have b2 : Real.exp (x-1) * Real.exp (-x) = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      have b3 := Real.exp_neg_one_lt_d9
      have := mul_le_mul_of_nonneg_right b1 hen.le
      linarith
    have a3 : (1-τ)^M * (1+x+τ) ≤ Real.exp (-x) * 2.25 :=
      mul_le_mul a1 (by linarith) (by linarith) hen.le
    have a4 := mul_le_mul_of_nonneg_left a3 hx0
    nlinarith

theorem g_bound (m : ℕ) (hm : 6 ≤ m) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    τ * ((1-τ)^m + m*τ*(1-τ)^(m-1)) ≤ (1-τ) * (0.84/((m:ℝ)-2)) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 2 := ⟨m-2, by omega⟩
  have hM : 4 ≤ M := by omega
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hc := core M hM τ h0 h1
  have e1 : M + 2 - 1 = M + 1 := by omega
  rw [e1]
  have e2 : ((M+2:ℕ):ℝ) - 2 = M := by push_cast; ring
  rw [e2]
  have e3 : τ * ((1-τ)^(M+2) + ((M+2:ℕ):ℝ)*τ*(1-τ)^(M+1))
      = (1-τ) * (τ * ((1-τ)^M * (1 + M*τ + τ))) := by push_cast; ring
  rw [e3]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 h1)
  rw [le_div_iff₀ (by linarith)]
  linarith

open Classical in
noncomputable def cost {V} (o : Option V) (v : V) : ℕ :=
  if o = none then 1 else if o = some v then 0 else 2

lemma cost_add {V} (o : Option V) (v v' : V) (h : v ≠ v') : 2 ≤ cost o v + cost o v' := by
  unfold cost
  split_ifs with a b c <;> try omega
  exact absurd (Option.some.inj (b.symm.trans c)) h

theorem rs_unique {F V J} [Field F] [AddCommGroup V] [Module F V] [Fintype J] [DecidableEq J]
    (k : ℕ) (z : J → F) (hz : Function.Injective z) (hJ : Fintype.card J = 2*k)
    (y : J → Option V) (om om' : Fin k → V)
    (h : ∑ j, cost (y j) (∑ i : Fin k, z j ^ (i:ℕ) • om i) ≤ k)
    (h' : ∑ j, cost (y j) (∑ i : Fin k, z j ^ (i:ℕ) • om' i) ≤ k) : om = om' := by
  classical
  set A : Finset J := univ.filter
    (fun j => (∑ i : Fin k, z j ^ (i:ℕ) • om i) = ∑ i : Fin k, z j ^ (i:ℕ) • om' i) with hA
  have hD : 2 * (Aᶜ).card ≤ 2 * k := by
    calc 2 * (Aᶜ).card = ∑ _j ∈ Aᶜ, 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ Aᶜ, (cost (y j) (∑ i : Fin k, z j ^ (i:ℕ) • om i)
            + cost (y j) (∑ i : Fin k, z j ^ (i:ℕ) • om' i)) := by
          apply sum_le_sum; intro j hj
          apply cost_add; simpa [hA] using hj
      _ ≤ ∑ j, (cost (y j) (∑ i : Fin k, z j ^ (i:ℕ) • om i)
            + cost (y j) (∑ i : Fin k, z j ^ (i:ℕ) • om' i)) :=
          sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * k := by rw [sum_add_distrib]; omega
  have hAk : k ≤ A.card := by
    have := card_add_card_compl A; omega
  funext i0
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro φ
  let p : Polynomial F := ∑ i : Fin k, Polynomial.C (φ (om i - om' i)) * Polynomial.X ^ (i:ℕ)
  have hdeg : p.degree < k := Polynomial.degree_sum_fin_lt _
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (A.image z)
    · rw [card_image_of_injective _ hz]
      exact hdeg.trans_le (by exact_mod_cast hAk)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have hj' : (∑ i : Fin k, z j ^ (i:ℕ) • om i) = ∑ i : Fin k, z j ^ (i:ℕ) • om' i := by simpa [hA] using hj
      have := congrArg φ hj'
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, φ.map_sub, sub_mul, sum_sub_distrib]
      simp only [mul_comm] at this ⊢
      rw [this, sub_self]
  have := congrArg (fun q => Polynomial.coeff q i0) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
    Polynomial.coeff_zero] at this
  simpa using this

#print axioms g_bound
#print axioms rs_unique
end AnchoredLines
