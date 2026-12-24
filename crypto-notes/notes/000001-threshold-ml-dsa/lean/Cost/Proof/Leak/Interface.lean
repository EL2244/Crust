import Cost.Proof.Leak.Top
/-! # What the simulator of Flurry takes from here -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)

/-- Gaussian pairs of widths `64/5 √m₁` and `64/5 √m₂`. -/
def GaussNear : Prop := ∀ m₁ m₂ : ℕ, 10 ≤ m₁ → m₁ ≤ 2 ^ 30 → 10 ≤ m₂ → m₂ ≤ 2 ^ 30 →
  statDist (gauss₂ (64 / 5 * √m₁) (64 / 5 * √m₂)) (gaussPair m₁ m₂) ≤ 1 / 2 ^ 512
theorem gaussNear (ln : LadderNear) : GaussNear := fun m₁ m₂ a b c d => by
  have one {m : ℕ} (l : 10 ≤ m) (u : m ≤ 2 ^ 30) : statDist (gauss (64 / 5 * √m)) (gaussBy m) ≤ 1 / 2 ^ 545 := by
    have s : m.size ≤ 31 := Nat.size_le.2 (by omega)
    have lo : 16 ^ ((m.size - 1) / 4) ≤ m := by
      rw [show 16 = 2 ^ 4 by rfl, ← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans (Nat.lt_size.1 (by
        have := Nat.size_pos.2 (show 0 < m by omega); omega))
    have hi : m < 16 * 16 ^ ((m.size - 1) / 4) := by
      rw [← pow_succ', show 16 = 2 ^ 4 by rfl, ← pow_mul]; exact (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have := ln (4096 * m) 25 ((m.size - 1) / 4) (by decide) (by omega) (by simp only [foot]; omega) (by simp only [foot]; omega)
    rwa [sqrt_of (y := 64 / 5 * √m) (by positivity) (by rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring)] at this
  exact (dist_pair (fun _ => one a b) fun _ => one c d).trans (by norm_num)
/-- The solver on whole numbers around Flurry's simulator, against the named solver for a key. -/
def KeyNear : Prop := ∀ large N T U (C : Finset (Fin N)), #C < T → T ≤ N → N < q → ∀ (E : Event (Rows.setting large N T U C)) 𝒜 τ v, v ≤ 2 ^ 64 →
  Capped (toLeak E 𝒜 τ) v → |World.rom.mlwe65 (toKey 25 (if large then 6 else 7.5) E 𝒜 τ) - World.rom.mlwe65 (solver large (toLeak E 𝒜 τ))| ≤ inexact v
theorem keyNear (law : ∀ large {D : Hinted Prop} {v : ℕ}, Capped D v → v ≤ 2 ^ 64 →
      (∀ A t, Keeps (machine large) (1 / 2 ^ 26) (D A t) (fun _ => none) (machine large).first) →
      |World.rom.mlwe65 ((machine large).onGrid (grid large) D) - World.rom.mlwe65 (solver large D)| ≤ (v + 1) / 2 ^ 490) : KeyNear :=
  fun large N T U C a b c E 𝒜 τ v hv hD => have k := kept_claim large N T U C a b c E 𝒜 τ
    (abs_sub_le _ _ _).trans (add_le_add (grid_near' large (fun A t => (hD A t).1) k) (law large hD hv k))
end Cost.Leak
