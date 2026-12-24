import Ml87.Glaze.Groups.Proof.Engine.Place
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Room` for keys on small groups.
/-! # The pool in a session of the engine: the sizes of pools on each line -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine


theorem Request.accepted {r : Request} (hG : 0 < r.G) (hA : 4 * r.G ≤ 49152) (hn : 3 ≤ r.n) (h : if r.w then r.n ≤ 15 else r.n ≤ 22) : r.Accepted := by
  have hA' : r.A ≤ 49152 := hA
  have : (r.n - 1) * r.A ≤ (r.n - 1) * 49152 := Nat.mul_le_mul_left _ hA'
  have g : r.groups .plain ≤ 3 ∧ r.groups .one ≤ 3 * (r.n - 1) ∧ r.groups .pair ≤ 3 ∧ r.groups .base ≤ 3 ∧ r.groups .upper ≤ 6 ∧ r.groups .four ≤ 3 * r.w.toNat := by
    simp only [groups, Kind.units]
    cases r.w <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  rw [Accepted, span_all, length_pairs]
  cases hw : r.w <;> simp only [hw, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at g h ⊢ <;> omega
theorem Request.Accepted.lt {r : Request} (h : r.Accepted) (hn : if r.w then 8 ≤ r.n else 16 ≤ r.n) : 4 * r.G < 2 ^ 17 := by
  have := h.2.2.2.1
  show r.A < _
  simp only [span_all, groups, Kind.units] at this
  cases hw : r.w <;> simp only [hw, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at this hn
  · have : 15 * r.A ≤ (r.n - 1) * r.A := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : 7 * r.A ≤ (r.n - 1) * r.A := Nat.mul_le_mul_right _ (by omega)
    omega
theorem Request.full {r : Request} (h : r.G = 4096) (hn : 3 ≤ r.n) :
    (r.span Kind.all, r.pairs.length) = if r.w then (2 * r.n + 22, 2 * r.n + 25) else (2 * r.n + 13, 2 * r.n + 16) := by
  have hA : r.A = 16384 := by rw [A, h]
  rw [span_all, length_pairs]
  simp only [groups, Kind.units, hA]
  cases r.w <;> simp only [Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq] <;> omega
theorem lines_chain : ∀ L ∈ lines, if decide (L.comb ≠ 64) then 8 ≤ L.chain ∧ L.chain ≤ 15 else 16 ≤ L.chain ∧ L.chain ≤ 22 := by decide +kernel

/-- **Room.** -/
theorem room : Room := fun L hL G => by
  have := lines_chain L hL
  refine ⟨fun h h' => Request.accepted h h' ?_ ?_, fun h => h.lt ?_, fun h => Request.full h ?_⟩ <;> dsimp only <;> split_ifs at this ⊢ <;> omega

end Glaze.Game.Joined.OnEngine
