import Common.Tools.Challenge
import Refine.MoulinCore.Proof.Pick.Auto
open Common Common.Negacyclic
/-! # Coefficients of a sampled challenge -/
namespace Refine.Moulin.Steer
open Rust
open Finset Shared.Games Function

theorem count_eq (c : ℕ → ℤ) : #{i ∈ range 256 | c i ≠ 0} = #{k : Fin 256 | c k ≠ 0} := by
  rw [card_filter, card_filter, ← Fin.sum_univ_eq_sum_range fun i => if c i ≠ 0 then 1 else 0]
theorem ball_of {c : ℕ → ℤ} {o : Out} (h : (fun i : Fin 256 => c i) = sampleInBall o) : Ball c := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases sampleInBall_trit o ⟨i, hi⟩ with e | e | e <;> rw [← h] at e <;> simp only at e <;> rw [e] <;> decide
  · rw [count_eq]; have := sampleInBall_count o; rw [← h] at this; convert this

def turns (l : List (Fin 256)) (i : ℕ) : ℕ := l.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) i
theorem fold_turns (o : Out) : ∀ (l : List (Fin 256)) (s : (ℕ → ℤ) × ℕ), (l.foldl (ballStep o) s).2 = turns l s.2
  | [], _ => rfl
  | j :: l, (c, i) => by
    rw [List.foldl_cons, fold_turns o l, turns, turns, List.foldl_cons]
    congr 1; simp only [ballStep]; split <;> rfl
theorem ball_sum (o : Out) : ∑ k ∈ range 256, |(ball o).1 k| = ((ball o).2 : ℤ) - 207 := by
  unfold ball
  generalize (List.ofFn o).drop 8 = l
  refine (foldl_inv (fun s => BallInv s ∧ ∑ k ∈ range 256, |s.1 k| = (s.2 : ℤ) - 207) (ballStep o) ?_ l
    (fun _ => 0, 207) ⟨⟨le_rfl, by simp, fun _ _ => rfl, fun _ => by simp, by simp⟩, by simp⟩).2
  rintro ⟨c, i⟩ j ⟨inv, e⟩
  refine ⟨ballStep_inv o _ j inv, ?_⟩
  simp only [ballStep] at e ⊢
  split
  · rename_i h
    have hc : update c i (c j) j = c j := by
      by_cases hji : j.val = i
      · subst hji; exact update_self ..
      · exact update_of_ne hji ..
    have z : c i = 0 := inv.2.2.1 i le_rfl
    rw [sum_abs_update _ j.isLt, sum_abs_update _ h.1, hc, z, e]
    split <;> simp <;> ring
  · exact e
theorem weight_of {o : Out} (h : turns ((List.ofFn o).drop 8) 207 = 256) : #{k | sampleInBall o k ≠ 0} = 49 := by
  have s := ball_sum o
  rw [show (ball o).2 = 256 from (fold_turns o _ _).trans h, sum_range] at s
  have e : (#{k | sampleInBall o k ≠ 0} : ℤ) = ∑ k : Fin 256, |(ball o).1 k| := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [← sampleInBall_eq]
    rcases sampleInBall_trit o k with e | e | e <;> simp [e]
  omega
end Refine.Moulin.Steer
