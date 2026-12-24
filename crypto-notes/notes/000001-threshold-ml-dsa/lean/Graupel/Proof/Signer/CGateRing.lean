import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.MoulinTrackedInstKB1
open Common Common.Smoothing Shared Shared.MldsaGraupel
noncomputable section
namespace Graupel.Proof.Signer.Gate
open Finset
open Common.Smoothing (rmul nega)

theorem cast_times (a b : Fin 256 → ℤ) :
    (fun k => ((polyMul a b k : ℤ) : ℝ)) = rmul (fun k => (a k : ℝ)) (fun k => (b k : ℝ)) := by
  funext k
  exact rmul_map (Int.castRingHom ℝ) a b k

theorem cast_conj (a : Fin 256 → ℤ) : (fun k => ((polyConj a k : ℤ) : ℝ)) = MldsaGraupel.Rime.C.conj (fun k => (a k : ℝ)) := by
  funext k
  simp only [polyConj, MldsaGraupel.Rime.C.conj]
  split_ifs <;> simp

theorem dot_times (x c y : Fin 256 → ℤ) : ∑ k, x k * polyMul c y k = ∑ i, c i * polyMul x (polyConj y) i := by
  have h (x c y : Fin 256 → ℝ) : ∑ k, x k * rmul c y k = ∑ i, c i * rmul x (MldsaGraupel.Rime.C.conj y) i := by
    rw [rmul_comm c y, rmul_comm x]
    change x ⬝ᵥ (nega y).mulVec c = c ⬝ᵥ (nega (MldsaGraupel.Rime.C.conj y)).mulVec x
    rw [← Mldsa.MoulinTracked.Inst.KB.nega_transpose, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  have := h (fun k => (x k : ℝ)) (fun k => (c k : ℝ)) fun k => (y k : ℝ)
  rw [← cast_conj, ← cast_times, ← cast_times] at this
  beta_reduce at this
  exact_mod_cast this

theorem sq_times (c y : Fin 256 → ℤ) : ∑ k, polyMul c y k ^ 2 = ∑ m, polyMul c (polyConj c) m * polyMul y (polyConj y) m := by
  have := Mldsa.MoulinTracked.Inst.KB.normsq_corr (fun k => (c k : ℝ)) fun k => (y k : ℝ)
  rw [← cast_conj, ← cast_conj, ← cast_times, ← cast_times, ← cast_times] at this
  beta_reduce at this
  exact_mod_cast this

theorem auto_anti (y : Fin 256 → ℤ) (m : Fin 256) (hm : m ≠ 0) : polyMul y (polyConj y) (-m) = -polyMul y (polyConj y) m := by
  have := Mldsa.MoulinTracked.Inst.KB.auto_neg (fun k => (y k : ℝ)) hm
  rw [← cast_conj, ← cast_times] at this
  beta_reduce at this
  exact_mod_cast this

theorem fold (a g : Fin 256 → ℤ) (ha : ∀ m, m ≠ 0 → a (-m) = -a m) (hg : ∀ m, m ≠ 0 → g (-m) = -g m) :
    ∑ m, a m * g m = a 0 * g 0 + 2 * sideSum fun m => a m * g m := by
  have h128 : a 128 = 0 := by
    have := ha 128 (by decide)
    rw [show (-(128 : Fin 256)) = 128 by decide] at this
    omega
  have neg (m : Fin 256) (hm : m.val ≠ 0) : ((-m : Fin 256) : ℕ) = 256 - m.val := by
    rw [Fin.val_neg']; have := m.isLt; omega
  have split (m : Fin 256) : a m * g m = (if m = 0 then a m * g m else 0) +
      (if 1 ≤ m.val ∧ m.val ≤ 127 then a m * g m else 0) + (if 129 ≤ m.val then a m * g m else 0) := by
    by_cases h : m = 128
    · rw [h, h128]; simp
    · have h' : m.val ≠ 128 := fun e => h (Fin.ext e)
      by_cases h0 : m = 0
      · subst h0; simp
      · have h0' : m.val ≠ 0 := fun e => h0 (Fin.ext e)
        rw [if_neg h0]
        split_ifs <;> omega
  have high : ∑ m : Fin 256, (if 129 ≤ m.val then a m * g m else 0) =
      ∑ m : Fin 256, if 1 ≤ m.val ∧ m.val ≤ 127 then a m * g m else 0 := by
    rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
    refine sum_congr rfl fun m _ => ?_
    by_cases h0 : m = 0
    · subst h0; simp
    · have h0' : m.val ≠ 0 := fun e => h0 (Fin.ext e)
      have := m.isLt
      rw [Equiv.neg_apply, neg m h0', ha m h0, hg m h0, neg_mul_neg]
      exact if_congr (by omega) rfl rfl
  rw [sum_congr rfl fun m _ => split m, sum_add_distrib, sum_add_distrib, high, sideSum, sum_filter, sum_ite_eq']
  simp only [mem_univ, if_true]
  ring

theorem scale_part {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) (j : Fin n) (k : Fin 256) :
    scale c v (finProdFinEquiv (j, k)) = polyMul c (part v j) k := by
  simp only [scale, ringMul]
  rw [show (finProdFinEquiv (j, k)).divNat = j from congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k)),
    show (finProdFinEquiv (j, k)).modNat = k from congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, k))]
  rfl

theorem sum_vec {n : ℕ} (f : Fin (n * 256) → ℤ) : ∑ i, f i = ∑ j : Fin n, ∑ k : Fin 256, f (finProdFinEquiv (j, k)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

end Graupel.Proof.Signer.Gate
