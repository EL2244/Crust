import Refine.Ogive.Statement.Agrees.Blocks
/-! # The cross terms of Part cancel -/
noncomputable section
namespace Refine.Ogive.Joined
open Classical Common
set_option maxRecDepth 100000

theorem br (ρ) (h : ρ ∈ rows) (x) : ρ.bracket x < ρ.m ∧ 0 < ρ.m := by
  have m : 0 < ρ.m := by revert ρ; decide
  refine ⟨?_, m⟩
  unfold Row.bracket
  split
  · rename_i z
    have : x % q < 8380417 := Nat.mod_lt _ (by decide)
    rw [Row.m, if_pos z]; omega
  · exact Nat.mod_lt _ m
theorem cancel {m a b c : ℕ} (hb : b < m) : ((a + m - b) % m + (c + b) % m) % m = (a + c) % m := by
  rw [← Nat.add_mod, show a + m - b + (c + b) = a + c + m by omega, Nat.add_mod_right]
theorem plus_upTo (m n) (f g : ℕ → ℕ) : plus m (upTo n f) (upTo n g) = upTo n fun i => (f i + g i) % m := by
  simp only [plus, upTo, List.zipWith_map, List.zipWith_self]
theorem p0 (ρ : Row) (l h) : ρ.partAt .three 0 l h = upTo 768 fun i => subMod (ρ.bracket (l i + h i)) (ρ.bracket (h (i + 768))) ρ.m := by
  unfold Row.partAt; congr 1
theorem p1 (ρ : Row) (l h) : ρ.partAt .three 1 l h = upTo 768 fun i => subMod (ρ.bracket (h (i + 768) + l (i + 768))) (ρ.bracket (l i)) ρ.m := by
  unfold Row.partAt; congr 1
theorem p2 (ρ : Row) (l h) : ρ.partAt .three 2 l h = upTo 768 fun i => (ρ.bracket (h i) + ρ.bracket (l (i + 768))) % ρ.m := by
  unfold Row.partAt; congr 1
theorem joins : Joins := by
  intro ρ h a
  have e (f g : ℕ → ℕ) (k : ∀ i, f i = g i) : upTo 768 f = upTo 768 g := by rw [funext k]
  show (plus ρ.m (ρ.partAt .three 0 (a 0) (a 2)) (ρ.partAt .three 2 (a 2) (a 1)),
    plus ρ.m (ρ.partAt .three 1 (a 1) (a 0)) (ρ.partAt .three 2 (a 2) (a 1))) = _
  rw [p0, p1, p2, plus_upTo, plus_upTo]
  congr 1
  · exact e _ _ fun i => cancel (br ρ h _).1
  · refine e _ _ fun i => ?_
    rw [Nat.add_comm (ρ.bracket (a 1 i)) _]
    exact cancel (br ρ h _).1
end Refine.Ogive.Joined
