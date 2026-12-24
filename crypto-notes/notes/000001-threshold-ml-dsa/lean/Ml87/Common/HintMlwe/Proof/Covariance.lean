import Ml87.Common.Hardness
import Ml87.Common.Tools.Mean
import Ml87.Common.HintMlwe.Proof.Mix
-- A copy of `Common.HintMlwe.Proof.Covariance` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Lemmas on scaling and on indices split into blocks -/
noncomputable section
open Matrix Finset
open scoped MatrixOrder

namespace Common.Gauss

variable {n N : ℕ}

lemma scale_single (c : Fin 256 → ℤ) (y : Vec n ℝ) (a : Fin (n * 256)) :
    ∑ k, scale c (Pi.single k (1 : ℝ)) a * y k = scale c y a := by
  simp only [scale, ringMul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_mul, zero_mul]

lemma fpe_div {m : ℕ} (p : Fin m) (r : Fin 256) : (finProdFinEquiv (p, r)).divNat = p := by
  have h := finProdFinEquiv.symm_apply_apply (p, r)
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.fst h

lemma fpe_mod {m : ℕ} (p : Fin m) (r : Fin 256) : (finProdFinEquiv (p, r)).modNat = r := by
  have h := finProdFinEquiv.symm_apply_apply (p, r)
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.snd h

lemma sum_fpe {m : ℕ} (f : Fin (m * 256) → ℝ) : ∑ a, f a = ∑ p : Fin m, ∑ r : Fin 256, f (finProdFinEquiv (p, r)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

end Common.Gauss
