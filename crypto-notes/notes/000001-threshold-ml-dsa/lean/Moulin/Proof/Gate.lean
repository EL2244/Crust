import Moulin.Statement.Gate
/-! # The gate: proofs -/
namespace Moulin.Gate

theorem dist_lt {N p q : ℕ} (_hp : p < N) (hq : q < N) (h : p < q) :
    (q + N - p) % N = q - p ∧ (p + N - q) % N = N - (q - p) := by
  constructor
  · rw [show q + N - p = (q - p) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem oneGuard : OneGuard := fun N p q hp hq hpq => by
  unfold Guards
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · obtain ⟨h1, h2⟩ := dist_lt hp hq h
    rw [h1, h2]; omega
  · obtain ⟨h1, h2⟩ := dist_lt hq hp h
    rw [h1, h2]; omega

theorem pinned : Pinned := fun N H D d sent once shows i hi j hj => by
  by_cases e : i = j
  · rw [e]
  have ne : (j : ℕ) ≠ i := fun h => e (Fin.ext h.symm)
  by_cases g : Guards N j i
  · exact once j hj (d i) ((shows i hi).2 j hj g)
  · have g' : Guards N i j := (oneGuard N i j i.2 j.2 (Ne.symm ne)).2 g
    exact (once i hi (d j) ((shows j hj).2 i hi g')).symm
end Moulin.Gate
