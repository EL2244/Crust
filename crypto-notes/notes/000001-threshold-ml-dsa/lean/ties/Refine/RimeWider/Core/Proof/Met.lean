import Refine.RimeWider.Core.Statement
import CorrelatedParts.Proof.Tests
import RoomLocal.Witness.Signer
/-! # The premises are met -/
noncomputable section
namespace Refine.RampCore.Proof
open Common Real
open Finset hiding image
open Refine.RimeWider (Row nine KeyCheck)
open scoped ENNReal
open AllLive (V₀)
open RoomLocal.Witness (flat gram_flat answer answer_eq signs_pass)

theorem check_flat {ρ : Row} {b d m : ℕ} {tab : List ℕ} (e : ρ.test = .matched b d m tab) {κ : ℕ} (h : κ ≤ 2 ^ 30)
    (k : (49 * d ^ 2 * (197 * κ ^ 2) : ℤ) ≤ 32 * b ^ 2 * (ρ.V - V₀) * ρ.D ^ 2) : KeyCheck ρ (flat κ) := by
  have z : ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127,
      (∑ _l : Fin 5, (if d = 0 then (κ : ℤ) ^ 2 else 0) + 32 * ∑ _l : Fin 6, if d = 0 then (κ : ℤ) ^ 2 else 0) ^ 2 = 0 :=
    sum_eq_zero fun d hd => by
      have : d ≠ 0 := fun e => by simp [e] at hd
      simp [this]
  simp only [KeyCheck, e, flat, gram_flat]
  refine ⟨Finset.sup_le fun _ _ => ?_, Finset.sup_le fun _ _ => ?_, ?_, by rw [z, mul_zero]; exact sq_nonneg _⟩
  · beta_reduce; split_ifs; exacts [h, Nat.zero_le _]
  · beta_reduce; split_ifs; exacts [h, Nat.zero_le _]
  · refine sub_nonneg.2 (le_of_eq_of_le ?_ k)
    simp only [if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
theorem met : Met := by
  refine ⟨⟨le_sqrt_of_sq_le (by norm_num), le_sqrt_of_sq_le (by norm_num), ?_, ?_⟩, ?_, ⟨answer, answer_eq ▸ signs_pass.1⟩, flat 10, fun h => ?_, fun ρ hρ => ?_⟩
  · rw [sq_sqrt (by norm_num)]; norm_num
  · rw [sq_sqrt (by norm_num)]; norm_num
  · by_contra h
    have e : {A : Mat | ¬ CorrelatedParts.Good A} = Set.univ := Set.eq_univ_of_forall fun A g => h ⟨A, g⟩
    have := CorrelatedParts.Proof.tests.1
    rw [e, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at this
    have b : (1 / 2 ^ 219 : ℝ≥0∞) < 1 := by
      rw [one_div, ENNReal.inv_lt_one]; exact one_lt_pow₀ (by norm_num) (by norm_num)
    exact absurd this b.not_ge
  · have := congrFun (congrArg Prod.fst h) ⟨0, by norm_num⟩
    simp [flat, Fin.modNat] at this
  · have e : ρ.D • flat 10 = flat (10 * ρ.D : ℕ) := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp only [flat, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;>
        split_ifs <;> simp [mul_comm]
    rw [e]
    simp only [nine, List.take, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl <;> exact check_flat rfl (by decide +kernel) (by decide +kernel)
end Refine.RampCore.Proof
