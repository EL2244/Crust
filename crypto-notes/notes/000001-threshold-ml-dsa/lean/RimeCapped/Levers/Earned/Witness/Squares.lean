import RimeCapped.Levers.Witness.Admit
/-! # The squares of the autocorrelation of flat sum to 230 -/
noncomputable section
namespace RimeCapped.Levers.Earned.Wit
open Classical Finset Function Common
open Levers.Wit (flat bit flat_bit)

def tm (i j : ℕ) : ℤ := (if j + i < 256 then 1 else -1) * bit j * bit ((j + i) % 256)
def tms (i : ℕ) : ℕ → ℤ | 0 => 0 | e + 1 => tms i e + tm i e
def sqs : ℕ → ℤ | 0 => 0 | e + 1 => sqs e + tms (e + 1) 256 ^ 2
theorem sqs_eq : sqs 127 = 230 := by decide +kernel
theorem auto_eq (i : Fin 256) : auto flat i = tms i 256 := by
  have t (e) : tms i e = ∑ j ∈ range e, tm i j := by induction e <;> simp [tms, sum_range_succ, *]
  rw [t, auto, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [tm, flat_bit, Fin.val_add]
theorem flat_sq : ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, auto flat i ^ 2 ≤ 1152 := by
  have t (e) : sqs e = ∑ j ∈ range e, tms (j + 1) 256 ^ 2 := by induction e <;> simp [sqs, sum_range_succ, *]
  have : ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, auto flat i ^ 2 = sqs 127 := by
    simp only [auto_eq]
    rw [t, sum_filter, Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i ∧ i ≤ 127 then tms i 256 ^ 2 else 0) 256, ← sum_filter]
    symm
    refine sum_bij (fun j _ => j + 1) (fun j h => by simp at h ⊢; omega) (fun _ _ _ _ h => by omega) (fun k h => ⟨k - 1, by simp at h ⊢; omega, by simp at h; omega⟩) fun _ _ => rfl
  rw [this, sqs_eq]; norm_num
end RimeCapped.Levers.Earned.Wit
