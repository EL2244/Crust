import Pingo.Robust.Proof.Design.Ends
import Pingo.Robust.Proof.Design.Sound
import Pingo.Squares.Main

/-! # The searches for squares end on all new values -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open Scores

theorem product_le {a x b w : ℤ} (h1 : a ≤ x) (h2 : x ≤ b) (h : b - a ≤ w) : 0 ≤ (x - a) * (b - x) ∧ 4 * ((x - a) * (b - x)) ≤ w ^ 2 :=
  ⟨mul_nonneg (by omega) (by omega), by nlinarith [sq_nonneg (x - a - (b - x))]⟩

theorem served : Served := by
  refine ⟨fun x h0 h1 => ?_, fun l hl => ⟨fun ϱ hϱ x hx => ?_, fun x h1 h2 => ?_⟩⟩
  · obtain ⟨l16, -, a, b⟩ := Scores.Proof.shellLargest x h0 h1
    obtain ⟨s1, -, s2⟩ := starts ⟨_, l16⟩
    have b' : x ≤ start (shell x) - 1 := by omega
    obtain ⟨p0, p1⟩ := product_le (w := 2 ^ 30) a b' (by simp only [] at s1 s2; omega)
    exact ⟨a, b', (Squares.fourSquares _ (by omega) (by omega) (by omega)).1⟩
  · obtain ⟨a, b⟩ := endsHold l hl
    have a' := Int.floor_le (2 ^ 12 * edge l); have b' := Int.le_ceil (2 ^ 12 * edge (l + 1))
    rw [a] at a'; rw [b] at b'
    rw [abs_lt] at hx
    have c : ((lows l : ℤ) : ℝ) < (x + 1 : ℤ) := by push_cast at a' ⊢; linarith [hϱ.1]
    have d : ((x - 1 : ℤ) : ℝ) < (ends l : ℤ) := by push_cast at b' ⊢; linarith [hϱ.2]
    have := Int.cast_lt.1 c; have := Int.cast_lt.1 d
    omega
  · obtain ⟨s1, -, s2⟩ := lows_mem ⟨l, hl⟩
    obtain ⟨p0, p1⟩ := product_le (w := 2 ^ 16) h1 h2 (by simp only [] at s1 s2; omega)
    exact Squares.long _ (by omega) (by omega) (by omega)

end Pingo.Robust.Proof.Design
