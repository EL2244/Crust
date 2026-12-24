import Refine.RimeEarned.Proof.Math.Rows
/-! # Moves and ranks of the pick -/
noncomputable section
namespace Refine.RimeEarned.Picks
open Classical Finset
/-- The move of place p in the candidate with the bits n, where N lists the places that may move. -/
def move (x : ℕ → ℤ) (N : List ℕ) (n p : ℕ) : ℤ := if ∃ i < 16, n.testBit i ∧ N[i]! = p then (if 0 < x p then 1 else -1) else 0
/-- The same for the candidate with the ranks s. -/
def listed (x : ℕ → ℤ) (N s : List ℕ) (p : ℕ) : ℤ := if ∃ i ∈ s, N[i]! = p then (if 0 < x p then 1 else -1) else 0
theorem move_listed (x : ℕ → ℤ) (N : List ℕ) {n : ℕ} {s : List ℕ} (hn : n < 2 ^ 16) (h : ∀ i, n.testBit i ↔ i ∈ s) :
    move x N n = listed x N s := by
  funext p
  have e : (∃ i < 16, n.testBit i ∧ N[i]! = p) ↔ ∃ i ∈ s, N[i]! = p := by
    refine ⟨fun ⟨i, _, h1, h2⟩ => ⟨i, (h i).1 h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, ?_, (h i).2 h1, h2⟩⟩
    by_contra c
    have := (h i).2 h1
    rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
    cases this
  unfold move listed
  by_cases c : ∃ i ∈ s, N[i]! = p
  · rw [if_pos c, if_pos (e.2 c)]
  · rw [if_neg c, if_neg (mt e.1 c)]
end Refine.RimeEarned.Picks
