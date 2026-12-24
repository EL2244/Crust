import Graupel.Proof.NoiseMoveSbar
import Graupel.Proof.NoiseRingOrbit
import Graupel.Proof.PassesReadTp
import Graupel.Statement.Circuit.Follows
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Passes
open Finset Graupel.Proof.Noise Graupel.Proof.Rows
open Graupel.RingOk (zeta7 zeta11)

theorem dual_one : dual 1 = -385 := by
  have five : ∑ a : Fin 4, (RingSk.zeta5 ^ (5 - 2 ^ a.val % 5) - 1) = -5 := by
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num; linear_combination phi5
  have seven : ∑ b : Fin 6, (RingSk.ofOk zeta7 ^ (7 - 3 ^ b.val % 7) - 1) = -7 := by
    have := up7_prim.geom_sum_eq_zero (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty] at this
    rw [Fin.sum_univ_eq_sum_range (fun b => RingSk.ofOk zeta7 ^ (7 - 3 ^ b % 7) - 1) 6]
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num; linear_combination this
  have eleven : ∑ c : Fin 10, (RingSk.ofOk zeta11 ^ (11 - 2 ^ c.val % 11) - 1) = -11 := by
    have := up11_prim.geom_sum_eq_zero (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty] at this
    rw [Fin.sum_univ_eq_sum_range (fun c => RingSk.ofOk zeta11 ^ (11 - 2 ^ c % 11) - 1) 10]
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num; linear_combination this
  have rows : ∑ t : Fin 60, (RingSk.ofOk zeta7 ^ (7 - 3 ^ (t.val / 10) % 7) - 1) * (RingSk.ofOk zeta11 ^ (11 - 2 ^ (t.val % 10) % 11) - 1) = 77 := by
    rw [show (77 : RingSk) = -7 * -11 by norm_num, ← seven, ← eleven, sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finProdFinEquiv (m := 6) (n := 10)).symm _ _ fun _ => rfl
  simp only [dual, Pi.one_apply, one_smul, mul_assoc, ← mul_sum, rows]
  rw [← sum_mul, five]; norm_num
theorem lam_size (W : Weights) (σ : Emb) : ‖lam W σ‖ * ‖σ Rows.tp‖ ^ 4 = ‖σ (dual W)‖ / 385 := by
  have := le_tp σ
  rw [lam, norm_div, norm_pow, div_mul_cancel₀ _ (by positivity), norm_div, Complex.norm_ofNat]
theorem lam_one (σ : Emb) : ‖lam 1 σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ 1 := by
  rw [lam_size, dual_one, map_neg, norm_neg, map_ofNat, Complex.norm_ofNat]; norm_num

theorem across_eq (p q : ℤ) (x : Zeta5) : acrossMul ![p, q, p, q] x = ![-p * x 0 + (q - p) * x 2 + (q - p) * x 3,
    (p - q) * x 0 - q * x 1 + (p - q) * x 3, (q - p) * x 0 + (q - p) * x 1 - p * x 2,
    (p - q) * x 1 + (p - q) * x 2 - q * x 3] := by
  funext a; fin_cases a <;> simp [acrossMul, times5_eq, Fin.sum_univ_four] <;> ring
theorem across_le (y : Zeta5) (a : Fin 4) :
    |(y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)) a| ≤ 681118 := by
  have key (m : Zeta5) (n : ∀ b, -349707832321 ≤ 2 * (acrossMul (fourthPower tpBar) y b - 349707832321 * m b) ∧
      2 * (acrossMul (fourthPower tpBar) y b - 349707832321 * m b) ≤ 349707832321) : |y a - acrossMul (fourthPower tp) m a| ≤ 681118 := by
    rw [show fourthPower tpBar = ![-806786, -529061, -806786, -529061] by decide +kernel] at n
    rw [show fourthPower tp = ![-529061, -806786, -529061, -806786] by decide +kernel, abs_le]
    obtain ⟨⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩, l3, u3⟩ := (⟨n 0, n 1, n 2, n 3⟩ : _ ∧ _ ∧ _ ∧ _)
    simp only [across_eq, Matrix.cons_val] at l0 u0 l1 u1 l2 u2 l3 u3
    revert a
    simp only [Fin.forall_fin_succ, across_eq, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, IsEmpty.forall_iff, and_true]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  exact key _ fun b => Moves.nearest_near _
theorem lam_le {W : Weights} (h : ∀ t a, |W t a| ≤ 681118) (σ : Emb) : ‖lam W σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ 240 * 681118 * 8 / 385 := by
  have two {y : RingSk} {n : ℕ} (hn : n ≠ 0) (h : IsPrimitiveRoot y n) (k : ℕ) : ‖σ (y ^ k - 1)‖ ≤ 2 := by
    rw [map_sub, map_pow, map_one]
    exact (norm_sub_le ..).trans (by rw [norm_pow, norm_root σ hn h]; norm_num)
  rw [lam_size]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simp only [dual, map_sum, map_zsmul, map_mul]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ (60 * (681118 * 8)) fun a _ => (norm_sum_le ..).trans
    ((sum_le_card_nsmul _ _ (681118 * 8) fun t _ => ?_).trans (by simp))).trans (by simp; norm_num))
  have w : ‖W t a‖ ≤ 681118 := by rw [Int.norm_eq_abs]; exact_mod_cast h t a
  rw [norm_smul, norm_mul, norm_mul, show (8 : ℝ) = 2 * 2 * 2 by norm_num]
  gcongr
  exacts [two (by norm_num) zeta5_prim _, two (by norm_num) up7_prim _, two (by norm_num) up11_prim _]
theorem lam_head (k : Fin 7) (σ : Emb) : ‖lam (headWeights k) σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ 240 * 681118 * 8 / 385 :=
  lam_le (fun _ _ => across_le ..) σ
theorem lam_hot (k : Fin 7) (σ : Emb) : ‖lam (hotWeights k) σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ 240 * 681118 * 8 / 385 :=
  lam_le (fun _ _ => across_le ..) σ
theorem lam_x (k : Fin 7) (j : Fin 11) (σ : Emb) : ‖lam (xWeights k j) σ‖ * ‖σ Rows.tp‖ ^ 4 ≤ 240 * 681118 * 8 / 385 :=
  lam_le (fun _ _ => across_le ..) σ
end Graupel.Proof.Passes
