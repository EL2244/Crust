import Common.Tools.Challenge
import Rime.Witness.OpenForm.Step
open Common
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Rime.Open
open Rime.Live (fine)
open Common (size_le_iff)
theorem mod_pair {n : ℕ} (a : Fin n) (b : Fin 256) : (finProdFinEquiv (a, b)).modNat = b :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
theorem sum_nil : sumTest P0 [] = true := by simp [sumTest]
def long : Vec 5 ℤ := fun i => if i.modNat = 0 then 472000 else 0
def along : Vec 5 ℤ := fun i => 471000 * sampleInBall fine i.modNat
theorem short_long : ¬ short P0 long Live.low = true := by
  simp only [short, Bool.and_eq_true, decide_eq_true_eq, size_le_iff, not_and]
  intro h
  have := (Nat.le_sqrt.1 (h 0))
  exact absurd this (by decide +kernel)
theorem conj_sq (k : Fin 256) : conj (sampleInBall fine) k ^ 2 ≤ 1 := by
  unfold conj; split
  · rcases sampleInBall_trit fine 0 with h | h | h <;> rw [h] <;> decide
  · rcases sampleInBall_trit fine (-k) with h | h | h <;> rw [h] <;> decide
theorem sum_long : sumTest P0 [(sampleInBall fine, long, Live.low)] = true := by
  have h := Live.sum_one P0 P0_mem
  simp only [sumTest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨(sum_le_card_nsmul _ _ (472000 ^ 2) fun i _ => ?_).trans (by decide +kernel), h.2⟩
  have : scale (conj (sampleInBall fine)) long i = conj (sampleInBall fine) i.modNat * 472000 := by
    simp only [scale, ringMul, long, mod_pair, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, Fin.zero_le, sub_zero, Int.cast_id]
  rw [this, mul_pow]; nlinarith [conj_sq i.modNat]
theorem short_along : short P0 along Live.low = true := by
  have h := Live.short_zero P0
  simp only [short, Bool.and_eq_true, decide_eq_true_eq, size_le_iff] at h ⊢
  refine ⟨fun i => le_trans ?_ (Nat.le_sqrt.2 (by decide +kernel : 471000 * 471000 ≤ 1058 * P0.V)), h.2⟩
  unfold along; rcases sampleInBall_trit fine i.modNat with e | e | e <;> rw [e] <;> decide
theorem weight_fine : ∑ e, sampleInBall fine e ^ 2 = 49 := by
  have w : #{k | sampleInBall fine k ≠ 0} = 49 := by
    have h := Live.fine_admissible
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  rw [card_filter] at w
  have : ∑ e, sampleInBall fine e ^ 2 = ((∑ e, if sampleInBall fine e ≠ 0 then 1 else 0 : ℕ) : ℤ) := by
    push_cast
    exact sum_congr rfl fun e _ => by rcases sampleInBall_trit fine e with h | h | h <;> simp [h]
  rw [this, w]; rfl
theorem sum_along : ¬ sumTest P0 [(sampleInBall fine, along, Live.low)] = true := by
  simp only [sumTest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Bool.and_eq_true, decide_eq_true_eq,
    not_and]
  intro h
  have e : scale (conj (sampleInBall fine)) along 0 = 471000 * 49 := by
    rw [← weight_fine, mul_sum, scale, ringMul]
    refine sum_congr rfl fun e _ => ?_
    have z : (0 : Fin (5 * 256)).modNat = 0 := rfl
    simp only [along, mod_pair, z, Int.cast_id, zero_sub, conj]
    by_cases h : e = 0
    · subst h; simp; ring
    · have : ¬ e ≤ 0 := fun x => h (Fin.le_zero_iff.1 x)
      simp [this, h]; ring
  have := (single_le_sum (f := fun i => scale (conj (sampleInBall fine)) along i ^ 2) (fun i _ => sq_nonneg _) (mem_univ 0)).trans h
  rw [e] at this
  exact absurd this (by decide +kernel)
theorem phi_le : P0.Phi ≤ le (ones : B 8) := by rw [le_ones]; decide +kernel
theorem phi_pos : ¬ P0.Phi ≤ le (0 : B 8) := by rw [le_zero']; decide +kernel
end Rime.Witness.OpenForm
