import Graupel.Proof.Delivery.HintShortPair
import Graupel.Proof.Delivery.NarrowNoise
open Common Graupel.Luck.ZTail
/-! # Graupel: linear forms of the second part of the nonce and of the signers' noise

The rows of the mixer are orthogonal, so a linear form of the nonce is a sum of independent wire values whose squared
coefficients add up to 20,480 times the squared length of the form. The noise is independent across coordinates. -/
noncomputable section
namespace Graupel.Luck.Hint.Short
open Classical Finset Function Real Graupel.Proof.Games Graupel.Proof.Plan Graupel.Luck.ZTail
open Graupel.Proof.Games.Stream.Row (mean_unif_restrict)
open scoped ENNReal
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem wires_form (a : Fin 4 × Spot → ℝ) : mean (unif (Wires → ZP)) (fun f => .ofReal (exp (∑ x, a x * wireOf f x))) ≤
    .ofReal (exp (8147.62 * ∑ x, a x ^ 2)) := by
  have e (f : Wires → ZP) : ∑ x, a x * wireOf f x = ∑ d : Wires, a d.1 * (cond d.2.2 step1 step0 (f d) : ℤ) := by
    symm
    rw [Fintype.sum_prod_type]
    simp only [wireOf]
    push_cast
    simp only [mul_sum]
  simp only [e, ofReal_exp_sum]
  rw [mean_unif_pi fun (d : Wires) y => ENNReal.ofReal (exp (a d.1 * (cond d.2.2 step1 step0 y : ℤ))), Fintype.prod_prod_type,
    mul_sum, ofReal_exp_sum]
  refine prod_le_prod' fun x _ => ?_
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, cond_true, cond_false]
  have one := (mul_comm _ _).trans_le (pair_mgf (a x))
  refine (mul_le_mul' one one).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; ring
theorem rows_apart (y y' : Fin 4 × Spot) :
    ∑ x, (mix (point x) y.1 y.2 : ℝ) * mix (point x) y'.1 y'.2 = if y = y' then 20480 else 0 := by
  have root : √20480 * √20480 = (20480 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have entry (i j : Co) : mixer i j = (mix (point (co j)) (co i).1 (co i).2 : ℝ) / √20480 := rfl
  have rows : mixer * mixer.transpose = 1 := mul_eq_one_comm.1 mixes.orth
  have h := congrFun (congrFun rows (co.symm y)) (co.symm y')
  simp only [Matrix.mul_apply, Matrix.transpose_apply, entry, div_mul_div_comm, root, ← sum_div, Matrix.one_apply,
    co.apply_symm_apply, co.symm.apply_eq_iff_eq] at h
  rw [div_eq_iff (by norm_num), ite_mul, one_mul, zero_mul] at h
  exact (co.sum_comp fun x => (mix (point x) y.1 y.2 : ℝ) * mix (point x) y'.1 y'.2).symm.trans h
/-- The wire and the spot of coefficient i of the second part. -/
def spotOf (k : Fin 7) (i : Fin (6 * 256)) : Fin 4 × Spot :=
  ((noncePlace k (i.divNat.natAdd 5)).1, (noncePlace k (i.divNat.natAdd 5)).2, i.modNat)
theorem spotOf_inj (k : Fin 7) : Injective (spotOf k) := fun i j h =>
  Sum.inr_injective (slots.1 k (a₁ := .inr i) (a₂ := .inr j) (congrArg co.symm h))
theorem form_square (k : Fin 7) (h : Fin (6 * 256) → ℝ) :
    ∑ x, (∑ i, h i * mix (point x) (spotOf k i).1 (spotOf k i).2) ^ 2 = 20480 * ∑ i, h i ^ 2 := by
  simp only [sq, sum_mul_sum, mul_mul_mul_comm _ (Int.cast _)]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, rows_apart, (spotOf_inj k).eq_iff, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring
theorem nonce_form (k : Fin 7) (g : Fin (6 * 256) → ℝ) :
    mean (unif Residues) (fun φ => .ofReal (exp (∑ i, g i * (nonce (blockOf φ) k).2 i))) ≤
      .ofReal (exp (8147.62 * 20480 * ∑ i, g i ^ 2)) := by
  let a (o : Others → ZP) (x : Fin 4 × Spot) : ℝ :=
    ∑ i, g i * signFrom o (spotOf k i).1 (spotOf k i).2 * mix (point x) (spotOf k i).1 (spotOf k i).2
  let G (f : (Wires → ZP) × (Others → ZP)) : ℝ≥0∞ := .ofReal (exp (∑ x, a f.2 x * wireOf f.1 x))
  have e (φ : Residues) : ∑ i, g i * (nonce (blockOf φ) k).2 i =
      ∑ x, a (fun y => ZTail.read φ (.inr y)) x * wireOf (fun y => ZTail.read φ (.inl y)) x := by
    have one (i : Fin (6 * 256)) : (nonce (blockOf φ) k).2 i = _ := mixed_read φ (spotOf k i).1 (spotOf k i).2
    simp only [one, a, sum_mul]
    rw [sum_comm]
    push_cast
    simp only [mul_sum, mul_assoc]
  calc _ = mean (unif Residues) fun φ => G (Equiv.sumArrowEquivProdArrow _ _ _ fun x => flatten φ (position (layoutOf x))) := by
        simp only [e]; rfl
    _ = mean (unif ((Wires → ZP) × (Others → ZP))) G :=
        (mean_unif_congr flatten fun v => G (Equiv.sumArrowEquivProdArrow _ _ _ fun x => v (position (layoutOf x)))).trans
          ((mean_unif_restrict ZP _ (position_inj.comp layoutOf_inj) fun v => G (Equiv.sumArrowEquivProdArrow _ _ _ v)).trans
            (mean_unif_congr _ G))
    _ ≤ _ := by
        rw [mean_unif_prod, mean_comm]
        refine mean_le _ fun o _ => (wires_form (a o)).trans (le_of_eq ?_)
        rw [form_square k fun i => g i * signFrom o (spotOf k i).1 (spotOf k i).2, mul_assoc]
        refine congrArg (fun r => ENNReal.ofReal (exp (8147.62 * (20480 * r)))) (sum_congr rfl fun i _ => ?_)
        rcases prod_sign fun z => signOf_val _ (o (.inr ((⟨(spotOf k i).1 / 2, by omega⟩, (spotOf k i).2), z))) with h | h <;>
          rw [signFrom, h] <;> simp

open Graupel.Luck.Tail in
theorem noise_form (d : Noise) (S : Finset Party) (g : Fin (6 * 256) → ℝ) :
    mean (unif (Party → Fin (6 * 256) → NoiseBytes))
      (fun u => .ofReal (exp (∑ i, g i * ∑ j ∈ S, (d.value (u j i) : ℝ) / 2 ^ d.bits))) ≤
    .ofReal (1.008 * exp (#S * variance d * (∑ i, g i ^ 2) / 2)) := by
  simp only [mul_sum]
  simp only [sum_comm (s := univ) (t := S), ZTail.ofReal_exp_sum]
  rw [Tail.mean_unif_prod S fun _ (v : Fin (6 * 256) → NoiseBytes) =>
    ∏ i, .ofReal (exp (g i * (d.value (v i) / 2 ^ d.bits))),
    mean_unif_pi fun i (u : NoiseBytes) => ENNReal.ofReal (exp (g i * (d.value u / 2 ^ d.bits)))]
  have pos : 1 ≤ drawFactor := by norm_num [drawFactor]
  refine (prod_le_prod' fun j _ => prod_le_prod' fun i _ => value_mgf d (g i)).trans ?_
  rw [prod_const, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_pow (by positivity),
    prod_mul_distrib, prod_const, ← exp_sum, mul_pow, ← exp_nat_mul, ← pow_mul, ← pow_mul, card_univ, Fintype.card_fin]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (le_of_eq (congrArg exp ?_)) (exp_pos _).le (by norm_num))
  · have few : 20 * (6 * 256 * #S) ≤ 3932160 := by have := card_le_univ S; rw [Fintype.card_fin] at this; omega
    refine (pow_le_pow_right₀ pos few).trans ?_
    calc drawFactor ^ 3932160 ≤ exp (2 / 10 ^ 9) ^ 3932160 :=
          pow_le_pow_left₀ (by positivity) (by rw [drawFactor, add_comm]; exact add_one_le_exp _) _
      _ = exp (7864320 / 10 ^ 9) := by rw [← exp_nat_mul]; norm_num
      _ ≤ 1 / (1 - 7864320 / 10 ^ 9) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  · rw [mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by ring
end Graupel.Luck.Hint.Short
