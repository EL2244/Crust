import Refine.LargeEngine.Proof.OnRings.Words
/-! # Values at the places first + step i -/
noncomputable section
namespace Refine.LargeEngine.Proof.Fields
open Aeneas Aeneas.Std Rust Finset Refine.SeedEngine
open large_engine.base (Ring)

/-- Value i at place first + step i, for i under k. -/
def placed (v : ℕ → ℤ) (first step k t : ℕ) : ℤ :=
  if first ≤ t ∧ step ∣ t - first ∧ (t - first) / step < k then v ((t - first) / step) else 0
variable {v : ℕ → ℤ} {first step k t : ℕ}
theorem spaced_val (g : Grid) (a count first step width c : ℕ) :
    (spaced g a count first step width).val c = placed (fun i => g.val c (a + i)) first step count := rfl
theorem placed_zero : placed v first step 0 t = 0 := if_neg (by simp)
theorem placed_at (hs : 1 ≤ step) (i : ℕ) : placed v first step k (first + step * i) = if i < k then v i else 0 := by
  simp [placed, Nat.mul_div_cancel_left _ hs]
theorem placed_off (h : ∀ i < k, t ≠ first + step * i) : placed v first step k t = 0 :=
  if_neg fun ⟨a, b, c⟩ => h _ c (by rw [Nat.mul_div_cancel' b]; omega)
theorem placed_succ (hs : 1 ≤ step) : placed v first step (k + 1) t = placed v first step k t + if t = first + step * k then v k else 0 := by
  by_cases c : ∃ i, t = first + step * i
  · obtain ⟨i, rfl⟩ := c
    simp only [placed_at hs, Nat.add_left_cancel_iff, Nat.mul_right_inj (show step ≠ 0 by omega)]
    rcases lt_trichotomy i k with c | rfl | c
    · simp [c, c.ne, Nat.lt_succ_of_lt c]
    · simp
    · simp [c.ne', c.not_gt, show ¬ i < k + 1 by omega]
  · rw [placed_off fun i _ e => c ⟨i, e⟩, placed_off fun i _ e => c ⟨i, e⟩, if_neg fun e => c ⟨k, e⟩, add_zero]
theorem place_lt {width i : ℕ} (hf : first + step * k < width + step) (hi : i < k) : first + step * i < width := by
  have := Nat.mul_le_mul_left step (show i + 1 ≤ k from hi)
  rw [Nat.mul_succ] at this
  omega
theorem placed_one : placed v first 1 k t = if first ≤ t ∧ t < first + k then v (t - first) else 0 := by
  simp only [placed, one_dvd, Nat.div_one, true_and]
  exact if_congr (by omega) rfl rfl
theorem shows_placed {ρ : Ring} {ty : UScalarTy} {l : List (UScalar ty)} {width : ℕ} (hf : first + step * k < width + step) (r : Reduced ρ l)
    (e : ∀ t < per ρ * l.length, see ρ l t = placed v first step k t) : Shows ρ width l (placed v first step k) :=
  ⟨r, fun t ht => by
    rw [e t ht]
    split
    · rfl
    · rw [placed_off fun i hi c => by have := place_lt hf hi; omega, Int.cast_zero]⟩

end Refine.LargeEngine.Proof.Fields
