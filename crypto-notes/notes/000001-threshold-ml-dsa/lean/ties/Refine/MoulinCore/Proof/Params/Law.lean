import Refine.MoulinCore.Proof.Params.Base
open Moulin.Proof.Nonce
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core

def atN {α : Type} {n : Usize} (x : Array α n) (i : Fin n.val) : α := x.val.get ⟨i.val, by simp [x.property]⟩

/-- The constants of the nonce's and the coin's distributions are the game's. -/
theorem law_M (i : Fin 14) : (atN dist.M i).val = M i := by
  unfold dist.M; fin_cases i <;> rfl
theorem law_V (i : Fin 14) : (atN dist.V i).val = V i := by
  unfold dist.V; fin_cases i <;> rfl
theorem law_thresholds (k : Fin 13) : (atN dist.THRESHOLDS k).1.val = min k.val 11 ∧
    (atN dist.THRESHOLDS k).2.1.val = Moulin.Proof.th k ∧ (atN dist.THRESHOLDS k).2.2.val = 31 + min k.val 11 := by
  unfold dist.THRESHOLDS; fin_cases k <;> decide
theorem law_counts : dist.SIGNS.val = 14 ∧ dist.BITS.val = 7 ∧ dist.COORDINATES.val = 2816 ∧ dist.MOST_ATTEMPTS.val = 32 ∧
    dist.NUMBERS.val = 12 ∧ dist.NUMBER_BITS.val = 46 ∧ dist.NOISE_BITS.val = 124 ∧ dist.NOISE_PERIOD.val = 31 ∧
    dist.CANDIDATES.val = 2 ∧ dist.CANDIDATE_BITS.val = 44 ∧ dist.CELL_LOG.val = 37 ∧ dist.CELLS.val = 120 := by
  unfold dist.SIGNS dist.BITS dist.COORDINATES dist.MOST_ATTEMPTS dist.NUMBERS dist.NUMBER_BITS dist.NOISE_BITS dist.NOISE_PERIOD
    dist.CANDIDATES dist.CANDIDATE_BITS dist.CELL_LOG dist.CELLS
  simp
@[step] theorem law_block_spec : dist.BLOCK ⦃ r => r.val = 11264 ⦄ := by
  unfold dist.BLOCK hadamard.ORDER
  step*
  · unfold hadamard.PALEY hadamard.SYLVESTER; scalar_tac
  · rw [r_post]; unfold hadamard.PALEY hadamard.SYLVESTER; simp
@[step] theorem law_attempts_spec : dist.ATTEMPTS ⦃ r => r.val = 4 ⦄ := by
  unfold dist.ATTEMPTS
  step*
  · unfold dist.COORDINATES; simp
  · rw [r_post, i_post]; unfold dist.COORDINATES; simp
@[step] theorem law_top_bits_spec : dist.TOP_BITS ⦃ r => r.val = 7 ⦄ := by
  unfold dist.TOP_BITS
  step*
  all_goals have hi := usize_of_u32 i_post
  · rw [hi]; unfold dist.CELL_LOG dist.CANDIDATE_BITS; simp
  · rw [r_post, hi]; unfold dist.CELL_LOG dist.CANDIDATE_BITS; simp
end Refine.Moulin
