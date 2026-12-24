import Digest.Proof.Plant
import Digest.Proof.Round

/-!
# Witnesses and controls for planting and rounding
-/

namespace Digest.Witness

/-- A stream whose first n draws are kept and whose other draws are dropped. -/
def keeps (n : ℕ) : Stream := fun i => if i.val < n then 0 else .ofNat _ P

theorem length_kept_keeps (n : ℕ) (hn : n ≤ 9656) : (kept (keeps n)).length = n := by
  have general : ∀ m, n ≤ m → ∀ x : Fin m → ℕ, (∀ i, x i < P ↔ i.val < n) →
      ((List.ofFn x).filter (· < P)).length = n := fun m hm x hx => by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.countP_eq_length_filter,
      List.countP_congr (q := fun i => decide (i.val < n)) (fun i _ => by simp [hx]),
      List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    simp [Fin.card_filter_val_lt, hm]
  refine general 9656 hn _ fun i => ?_
  unfold keeps
  split_ifs with h <;> simp only [h, iff_true, iff_false] <;> decide

/-- A stream with 9,216 kept draws gives a matrix, and one with 9,215 gives none. -/
theorem just_enough : (matrixOf (keeps 9216)).isSome ∧ matrixOf (keeps 9215) = none := by
  constructor
  · rw [matrixOf, length_kept_keeps _ (by decide), if_neg (by decide)]; rfl
  · rw [matrixOf, length_kept_keeps _ (by decide), if_pos (by decide)]

/-- Planting reaches every matrix, so it is no constant map. -/
theorem plant_reaches (G : KeyMatrix) : matrixOf (plant (keeps 9216) G) = some G := by
  obtain ⟨G₀, h⟩ := Option.isSome_iff_exists.1 just_enough.1
  rw [planting.1, h]; rfl

/-- A known answer: the residue P - 1 keeps the 24 bits 0xfbf1bd and drops 4,164,288. -/
theorem round_top : roundDown (P - 1) = 0xfbf1bd ∧ roundUp 0xfbf1bd + 4164288 = P - 1 := by decide

/-- Control: honest rounding can drop 4,194,303, so the claim fails for a bound on remainders that
is lower by more than 1,591. -/
theorem round_drops : roundUp (roundDown 4194303) = 0 ∧ ρ = 4194303 + 1591 := by decide

/-- The same residue as coefficient 77 of the last entry shows in nibble 13 of six words. -/
theorem words_top : ∀ b < 6,
    (toWords (.of fun t g => .of fun u => if t = .inr 1 ∧ g = 4 ∧ u = 77 then -1 else 0)
      (.ofNat _ (10180 + 16 * b))).toNat / 16 ^ 13 % 16 = [0xd, 0xb, 0x1, 0xf, 0xb, 0xf].getD b 0 := by
  intro b hb
  have hp : place 106 = (.inr 1, 4) := by decide
  have hv : (-1 : ZMod P).val = P - 1 := by
    rw [ZMod.neg_val, if_neg (by decide), ZMod.val_one'' (by decide)]
  rw [show 10180 + 16 * b = 96 * 106 + 16 * b + 4 by omega,
    nibble_toWords _ 106 b 4 13 (by decide) hb (by decide) (by decide), hp]
  simp only [Matrix.of_apply, Poly.of_apply]
  rw [if_pos (by decide), hv, round_top.1]
  interval_cases b <;> decide

end Digest.Witness
