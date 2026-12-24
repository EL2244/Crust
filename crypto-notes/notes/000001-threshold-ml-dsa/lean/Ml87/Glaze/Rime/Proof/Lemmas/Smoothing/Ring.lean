import Ml87.Glaze.Common.Smoothing.Proof.Slots
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Defs
-- A copy of `Rime.Proof.Lemmas.Smoothing.Ring`, cut to what is used here, with no constant changed.
open Common Common.Smoothing

namespace Rime.Lemmas.Smoothing
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul toPoly)
open Common.Smoothing (theta eps)

theorem zeta_pow_256 : (1753 : Fq) ^ 256 = -1 := by decide +kernel

theorem root_pow (j : Fin 256) : root j ^ 256 = -1 := by
  unfold root
  rw [← pow_mul, mul_comm, pow_mul, zeta_pow_256]
  exact Odd.neg_one_pow ⟨j, rfl⟩

theorem orderOf_zeta : orderOf (1753 : Fq) = 512 := by
  have h : orderOf (1753 : Fq) = 2 ^ (8 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [show (2 : ℕ) ^ 8 = 256 by norm_num, zeta_pow_256]
      decide +kernel
    · rw [show (2 : ℕ) ^ (8 + 1) = 256 * 2 by norm_num, pow_mul, zeta_pow_256]
      norm_num
  simpa using h

theorem slots_add (a b : Rq) : slots (a + b) = slots a + slots b := by
  funext j; simp [slots, add_mul, Finset.sum_add_distrib]

theorem slots_zero : slots 0 = 0 := by funext j; simp [slots]

theorem slots_sum {α : Type*} (s : Finset α) (g : α → Rq) :
    slots (∑ k ∈ s, g k) = ∑ k ∈ s, slots (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slots_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, slots_add, ih]

theorem slots_rmul (a b : Rq) : slots (rmul a b) = slots a * slots b := by
  funext j
  exact rmul_eval (root j) (root_pow j) a b

theorem mem_IJ {J : Finset (Fin 256)} {x : Rq} : x ∈ IJ J ↔ ∀ j ∈ J, slots x j = 0 := Iff.rfl

open Classical in
theorem card_IJ (J : Finset (Fin 256)) :
    #(univ.filter (fun x : Rq => x ∈ IJ J)) = q ^ (256 - #J) := by
  have h1 := card_filter_of_bij slots slots_bijective (fun x : Rq => x ∈ IJ J)
    (fun y : Fin 256 → Fq => ∀ j ∈ J, y j = 0) (fun x => mem_IJ)
  have h2 := card_vanish (ι := Fin 256) (F := Fq) J
  rw [card_Fq, Fintype.card_fin] at h2
  rw [h1, ← h2]
  congr

end Rime.Lemmas.Smoothing
