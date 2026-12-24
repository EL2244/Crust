import Ml87.Glaze.Centred.Game.Proof.Engine.Place
-- A copy of `Glaze.Centred.Game.Proof.Engine.Room` at the constants of ML-DSA-87.
/-! # The pool on the engine: the sizes of pools on each row -/
namespace Glaze.Game.OnEngine

theorem Request.accepted {r : Request} (hA : 0 < r.A) (hA' : r.A ≤ 32768) (hn : 3 ≤ r.n) (hn' : r.n ≤ 22) : r.Accepted := by
  have : (r.n - 1) * r.A ≤ 22 * 32768 := Nat.mul_le_mul (by omega) hA'
  have : r.groups .row ≤ 4 ∧ r.groups .one ≤ 44 ∧ r.groups .pair ≤ 2 ∧ r.groups .base ≤ 2 ∧ r.groups .five ≤ 6 := by
    simp only [groups, Kind.units]; omega
  rw [Accepted, span_all, length_pairs]
  omega
theorem Request.Accepted.lt {r : Request} (h : r.Accepted) (hn : 9 ≤ r.n) : r.A < 2 ^ 16 := by
  have : 8 * r.A ≤ (r.n - 1) * r.A := Nat.mul_le_mul_right _ (by omega)
  have := h.2.2.2.1
  simp only [span_all, groups, Kind.units] at this
  omega

/-- **Room.** -/
theorem room : Room := fun ρ hρ A => by
  have : 9 ≤ ρ.chain ∧ ρ.chain ≤ 22 := by revert ρ; decide +kernel
  exact ⟨fun h h' => Request.accepted h h' (le_trans (by decide) this.1) this.2, fun h => h.lt this.1⟩

end Glaze.Game.OnEngine
