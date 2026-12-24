import Graupel.Proof.GMixProb
import Graupel.Proof.GMixSlots
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

theorem sum_first : ∑ x, signOf false x = 1 := by decide +kernel
theorem sum_second : ∑ x, signOf true x = 1 := by decide +kernel
theorem sum_both : ∑ x, signOf false x * signOf true x = 1 := by decide +kernel
theorem sum_three {f : ZP → ℤ} (h : ∑ x, f x = 1) : ∑ c : Fin 3 → ZP, ((∏ z, f (c z) : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_sum, ← Fintype.sum_pow, h]; simp
def plusOf (second : Bool) (c : Fin 3 → ZP) : Bool := decide (∏ z, signOf second (c z) = 1)
theorem pair_law (s t : Bool) :
    prob (fun c => plusOf false c = s ∧ plusOf true c = t) = Mask.φ2 (1 / 769 ^ 3) s t / 4 := by
  have e (c : Fin 3 → ZP) : (if plusOf false c = s ∧ plusOf true c = t then (1 : ℝ) else 0) =
      (1 + (if s then 1 else -1) * ((∏ z, signOf false (c z) : ℤ) : ℝ) +
        (if t then 1 else -1) * ((∏ z, signOf true (c z) : ℤ) : ℝ) +
        (if s then 1 else -1) * (if t then 1 else -1) * ((∏ z, signOf false (c z) * signOf true (c z) : ℤ) : ℝ)) / 4 := by
    rw [prod_mul_distrib, plusOf, plusOf]
    rcases prod_sign fun z => signOf_val false (c z) with a | a <;>
      rcases prod_sign fun z => signOf_val true (c z) with b | b <;> rw [a, b] <;> cases s <;> cases t <;> norm_num
  have n : (Fintype.card (Fin 3 → ZP) : ℝ) = 769 ^ 3 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  rw [prob_eq, sum_congr rfl fun c _ => e c, ← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, sum_three sum_first, sum_three sum_second, sum_three sum_both, sum_const, card_univ,
    nsmul_eq_mul, n]
  cases s <;> cases t <;> norm_num [Mask.φ2]
end Graupel.Proof.Plan
