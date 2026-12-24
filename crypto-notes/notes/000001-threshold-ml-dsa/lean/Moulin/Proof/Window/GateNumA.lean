import Moulin.Proof.Window.GateNumA2

namespace Moulin.Proof.Window.NumA
open Moulin.Proof.Window

variable {τ : Ty} {P : Par τ} {k : Cst}

lemma one_sub_pI_nn (i : Fin 11) : 0 ≤ 1 - pI k i := by
  unfold pI
  have := Real.exp_pos (k.lam * 2 ^ (31 + i.val))
  rw [sub_nonneg, div_le_one (by positivity)]; linarith

lemma cdig_nn : 0 ≤ Cdig k := by
  unfold Cdig tI
  exact mul_nonneg (Finset.prod_nonneg fun i _ => one_sub_pI_nn i) (by have := Real.exp_pos (-(k.lam * 2 ^ 42)); unfold xI; positivity)

lemma fh0_nn : 0 ≤ fh0 k := by unfold fh0; positivity

lemma cid_nn : 0 ≤ Cid k := by
  unfold Cid hU; exact div_nonneg (mul_nonneg cdig_nn fh0_nn) (by norm_num)

lemma cdigU (h : Bund P k) :
    Cdig k ≤ (∏ i, (1 - 1 / (1 + hiv i))) * (1 / (1 + 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 + (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2)) := by
  obtain ⟨ha, -⟩ := bx h
  have ha0 : (0 : ℝ) < 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 := by norm_num
  have hx0 : 0 < xI k := ha0.trans_le ha
  have hhiv : ∀ i, 0 ≤ hiv i := by intro i; fin_cases i <;> norm_num [hiv]
  unfold Cdig
  refine mul_le_mul ?_ ?_ ?_ ?_
  · refine Finset.prod_le_prod₀ (fun i _ => one_sub_pI_nn i) fun i _ => ?_
    unfold pI
    have hb := bEk h i
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + Real.exp (k.lam * 2 ^ (31 + i.val)))
      (by linarith : 1 + Real.exp (k.lam * 2 ^ (31 + i.val)) ≤ 1 + hiv i)
    linarith
  · unfold tI
    simp only [Fin.val_zero, pow_zero]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [ha, ha0])
  · unfold tI; positivity
  · refine Finset.prod_nonneg fun i _ => ?_
    have := hhiv i
    rw [sub_nonneg, div_le_one (by positivity)]; linarith

lemma cidU (h : Bund P k) : Cid k ≤ ((178288917243449132264163907439 : ℝ) / 500000000000000000000000000000000000000000) := by
  have h1 := cdigU h
  have h2 := fh0U h
  unfold Cid hU
  calc Cdig k * fh0 k / 2 ^ 31
      ≤ (∏ i, (1 - 1 / (1 + hiv i))) * (1 / (1 + 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 + (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2)) *
          ((((250189470742027039110481048053708520963 : ℝ) / 250000000000000000000000000000000000000) - 1) / (1 / 2834602974720) / 2 ^ 31) ^ 4 / 2 ^ 31 := by
        exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 fh0_nn (cdig_nn.trans h1)) (by norm_num)
    _ ≤ ((178288917243449132264163907439 : ℝ) / 500000000000000000000000000000000000000000) := by
        set_option maxRecDepth 100000 in
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, hiv, Matrix.cons_val_zero, Matrix.cons_val_succ]
        set_option maxRecDepth 100000 in norm_num

lemma eLam (h : Bund P k) : k.lam / (1 + k.lam) ≤ 1 - Real.exp (-k.lam) := by
  have hl0 : 0 < k.lam := by rw [hlam h]; norm_num
  have e := Real.add_one_le_exp k.lam
  rw [Real.exp_neg]
  have : (Real.exp k.lam)⁻¹ ≤ 1 / (1 + k.lam) := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have : 1 - 1 / (1 + k.lam) = k.lam / (1 + k.lam) := by field_simp; ring
  linarith

end Moulin.Proof.Window.NumA
