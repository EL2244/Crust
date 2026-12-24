import Moulin.Model.Nonce
import Moulin.Proof.Renyi.FlatChk

open Matrix Finset
open scoped Kronecker

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi Moulin.Proof.Renyi.FlatM

def palF (a b : ℕ) : ℤ := Pal a b

theorem chk_pal : hadChk 44 (rowsOf 44 palF) = true := by decide +kernel
theorem pm_pal : ∀ r < 44, ∀ c < 44, palF r c = 1 ∨ palF r c = -1 := by decide +kernel
theorem chk_syl_4 : hadChk 16 (rowsOf 16 (syl 4)) = true := by decide +kernel
theorem pm_syl_4 : ∀ r < 16, ∀ c < 16, syl 4 r c = 1 ∨ syl 4 r c = -1 := by decide +kernel

lemma pop_eq_pc : ∀ k x, pop x k = pc x k := by
  intro k
  induction k with
  | zero => intro x; simp [pop, pc]
  | succ k ih =>
    intro x
    simp only [pop, pc, ih, Nat.and_one_is_mod, Nat.shiftRight_one]

lemma pop_add : ∀ a b x, pop x (a + b) = pop x a + pop (x / 2 ^ a) b := by
  intro a
  induction a with
  | zero => intro b x; simp [pop]
  | succ a ih =>
    intro b x
    rw [show a + 1 + b = (a + b) + 1 by omega, pop, ih, pop, Nat.div_div_eq_div_mul, ← pow_succ']
    ring

lemma pop_mod : ∀ k x, pop x k = pop (x % 2 ^ k) k := by
  intro k
  induction k with
  | zero => intro x; simp [pop]
  | succ k ih =>
    intro x
    rw [pop, pop, ih (x / 2), ih (x % 2 ^ (k + 1) / 2)]
    congr 1
    · rw [pow_succ', Nat.mod_mul_right_mod]
    · congr 1
      rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]

lemma and_mod16 (i j : ℕ) : (i &&& j) % 16 = (i % 16) &&& (j % 16) := by
  apply Nat.eq_of_testBit_eq; intro n
  simp only [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_and]
  by_cases h : n < 4 <;> simp [h]

lemma and_div16 (i j : ℕ) : (i &&& j) / 16 = (i / 16) &&& (j / 16) := by
  apply Nat.eq_of_testBit_eq; intro n
  simp only [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    Nat.testBit_and]

theorem sgn_split (i j : ℕ) :
    (if pop (i &&& j) 8 % 2 = 0 then (1 : ℤ) else -1) =
      syl 4 (i / 16) (j / 16) * syl 4 (i % 16) (j % 16) := by
  have h := pop_add 4 4 (i &&& j)
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num, and_div16, pop_mod 4 (i &&& j), show (2 : ℕ) ^ 4 = 16 by norm_num,
    and_mod16] at h
  simp only [syl, ← pop_eq_pc]
  rw [show (4 + 4 : ℕ) = 8 by norm_num] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (pop (i / 16 &&& j / 16) 4) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (pop (i % 16 &&& j % 16) 4) with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

theorem flat_reindex {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    {A : Matrix n n ℝ} (h : Flat A) : Flat (A.submatrix e e) where
  orth := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h.orth, Matrix.submatrix_one_equiv]
  flat a i := by rw [Matrix.submatrix_apply, h.flat, Fintype.card_congr e]

noncomputable def Un (n : ℕ) (f : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  (√(n : ℝ))⁻¹ • (FlatM.Pm n f).map (Int.cast : ℤ → ℝ)

noncomputable def Kd : Matrix (Fin 44 × (Fin 16 × Fin 16)) (Fin 44 × (Fin 16 × Fin 16)) ℝ :=
  Un 44 palF ⊗ₖ (Un 16 (syl 4) ⊗ₖ Un 16 (syl 4))

theorem flat_Kd : Flat Kd :=
  flat_kron (flat_Pm chk_pal pm_pal) (flat_kron (flat_Pm chk_syl_4 pm_syl_4) (flat_Pm chk_syl_4 pm_syl_4))

def eH : Fin 11264 ≃ Fin 44 × (Fin 16 × Fin 16) :=
  (finCongr (by norm_num : 11264 = 44 * (16 * 16))).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))

lemma eH_apply (r : Fin 11264) :
    ((eH r).1 : ℕ) = r.val / 256 ∧ ((eH r).2.1 : ℕ) = r.val % 256 / 16 ∧
      ((eH r).2.2 : ℕ) = r.val % 256 % 16 :=
  ⟨rfl, rfl, rfl⟩

theorem Hd_eq : (√(11264 : ℝ))⁻¹ • Hd.map (Int.cast : ℤ → ℝ) = Kd.submatrix eH eH := by
  ext r c
  obtain ⟨r1, r2, r3⟩ := eH_apply r
  obtain ⟨c1, c2, c3⟩ := eH_apply c
  have hr : r.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hc : c.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hs := sgn_split (r.val % 256) (c.val % 256)
  simp only [Kd, Un, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, FlatM.Pm, r1, r2, r3, c1, c2, c3, palF, Hd]
  rw [hs]
  have e : √(11264 : ℝ) = √44 * (√16 * √16) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [e, mul_inv, mul_inv]
  push_cast
  ring

theorem flat_Hd : Flat ((√(11264 : ℝ))⁻¹ • Hd.map (Int.cast : ℤ → ℝ)) := by
  rw [Hd_eq]; exact flat_reindex eH flat_Kd

end Moulin.Proof.Nonce
