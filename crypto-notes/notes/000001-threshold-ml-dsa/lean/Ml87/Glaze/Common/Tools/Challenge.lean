import Ml87.Glaze.Common.Tools.Norm
-- A copy of `Common.Tools.Challenge` at the constants of ML-DSA-87.
/-! # SampleInBall gives a short vector of trits -/
noncomputable section
namespace Common
open Classical Finset Function
variable {n : ℕ}
namespace Negacyclic
/-- What the loop of SampleInBall keeps. -/
def BallInv (s : (ℕ → ℤ) × ℕ) : Prop :=
  196 ≤ s.2 ∧ s.2 ≤ 256 ∧ (∀ k, s.2 ≤ k → s.1 k = 0) ∧ (∀ k, s.1 k = -1 ∨ s.1 k = 0 ∨ s.1 k = 1) ∧
    ∑ k ∈ range 256, |s.1 k| ≤ (s.2 : ℤ) - 196

theorem sum_abs_update (c : ℕ → ℤ) {i : ℕ} (hi : i < 256) (x : ℤ) :
    ∑ k ∈ range 256, |update c i x k| = ∑ k ∈ range 256, |c k| - |c i| + |x| := by
  have hm : i ∈ range 256 := mem_range.2 hi
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun k => |c k|) hm, update_self,
    sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]]
  ring

theorem BallInv.step {c : ℕ → ℤ} {i j : ℕ} {x : ℤ} (h : BallInv (c, i)) (hi : i < 256) (hj : j ≤ i)
    (hx : x = -1 ∨ x = 1) : BallInv (update (update c i (c j)) j x, i + 1) := by
  obtain ⟨h1, -, h3, h5, h4⟩ := h
  simp only at h1 h3 h4 h5
  have hx' : |x| = 1 := by rcases hx with rfl | rfl <;> simp
  refine ⟨by simp only; omega, by simp only; omega, fun k hk => ?_, fun k => ?_, ?_⟩
  · simp only at hk ⊢
    rw [update_of_ne (by omega), update_of_ne (by omega)]
    exact h3 k (by omega)
  · simp only
    by_cases hk : k = j
    · subst hk; rw [update_self]; rcases hx with rfl | rfl <;> simp
    · rw [update_of_ne hk]
      by_cases hk' : k = i
      · subst hk'; rw [update_self]; exact h5 j
      · rw [update_of_ne hk']; exact h5 k
  · have hc : update c i (c j) j = c j := by
      by_cases hji : j = i
      · subst hji; exact update_self ..
      · exact update_of_ne hji ..
    simp only
    rw [sum_abs_update _ (by omega), sum_abs_update _ hi, hc, h3 i le_rfl, hx']
    push_cast
    simp only [abs_zero]
    omega

theorem foldl_inv {σ β : Type} (I : σ → Prop) (f : σ → β → σ) (hf : ∀ s b, I s → I (f s b)) (l : List β) (s : σ)
    (hs : I s) : I (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons b l ih => exact ih _ (hf s b hs)

/-- One step of the loop of SampleInBall. -/
def ballStep (o : Out) : (ℕ → ℤ) × ℕ → Fin 256 → (ℕ → ℤ) × ℕ := fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j
    (if (o (.ofNat _ ((i - 196) / 8))).val.testBit ((i - 196) % 8) then -1 else 1), i + 1) else (c, i)
/-- The state in which the loop of SampleInBall ends. -/
def ball (o : Out) : (ℕ → ℤ) × ℕ := ((List.ofFn o).drop 8).foldl (ballStep o) (fun _ => 0, 196)

theorem sampleInBall_eq (o : Out) (k : Fin 256) : sampleInBall o k = (ball o).1 k := by
  unfold sampleInBall ball
  generalize (List.ofFn o).drop 8 = l
  rfl

theorem ballStep_inv (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) (hs : BallInv s) : BallInv (ballStep o s j) := by
  obtain ⟨c, i⟩ := s
  simp only [ballStep]
  split_ifs with h1 h2
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs.step h1.1 h1.2 (by simp)
  · exact hs

theorem ball_inv (o : Out) : BallInv (ball o) :=
  foldl_inv BallInv (ballStep o) (ballStep_inv o) _ _ ⟨le_rfl, by simp, fun _ _ => rfl, fun _ => by simp, by simp⟩

end Negacyclic
open Negacyclic

theorem sampleInBall_trit (o : Out) (k : Fin 256) : sampleInBall o k = -1 ∨ sampleInBall o k = 0 ∨ sampleInBall o k = 1 := by
  rw [sampleInBall_eq]; exact (ball_inv o).2.2.2.1 k

theorem sampleInBall_sum (o : Out) : ∑ k : Fin 256, |sampleInBall o k| ≤ 60 := by
  obtain ⟨-, h2, -, -, h4⟩ := ball_inv o
  rw [sum_range] at h4
  simp only [sampleInBall_eq]
  exact h4.trans (by omega)

theorem sampleInBall_abs (o : Out) (k : Fin 256) : |sampleInBall o k| ≤ 1 := by
  rcases sampleInBall_trit o k with h | h | h <;> simp [h]
theorem sampleInBall_square (o : Out) : square (sampleInBall o) ≤ 60 := by
  have : (square (sampleInBall o) : ℤ) ≤ 60 := by
    rw [square_int]
    refine le_trans (sum_le_sum fun k _ => ?_) (sampleInBall_sum o)
    rcases sampleInBall_trit o k with h | h | h <;> simp [h]
  exact_mod_cast this
/-- `‖c s‖ ≤ 60 ‖s‖` in the infinity norm, modulo `q`. -/
theorem size_scale_challenge (o : Out) {s : Vec n Fq} {η : ℕ} (hs : size (centred s) ≤ η) :
    size (centred (scale (sampleInBall o) s)) ≤ 60 * η :=
  (size_centred_scale (w := 60) (sampleInBall_sum o) s).trans (Nat.mul_le_mul_left _ hs)
end Common
