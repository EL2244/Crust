import SelfTarget.Numbers
import SelfTarget.RankDef
import SelfTarget.CrowdA
import SelfTarget.Seek
/-! No challenge has more keys than slots, but for a small chance. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (unifT)
open MM (univ card)
open Skel.Dist
attribute [local irreducible] MM.card unifT MM.cnt MM.FinT.elems Dist.map Dist.E Dist.Pr replant

theorem room_le (a : Nat) {b : Nat} (hb : 0 < b) : a ≤ b * room a b ∧ b * room a b ≤ a + a / 2 ^ 121 + b := by
  have h := Nat.lt_mul_div_succ a hb
  have h' := Nat.mul_div_le a b
  have h2 : b * (a / b / 2 ^ 121) ≤ a / 2 ^ 121 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm b (2 ^ 121), ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _
  unfold room
  rw [Nat.mul_succ] at h
  rw [Nat.mul_succ, Nat.mul_add]
  omega
theorem reps_room : reps = room (card Key) (card Ball) := by delta reps; with_reducible rfl
attribute [local irreducible] reps
theorem card_slot : card (Slot (Fin reps)) = card Ball * room (card Key) (card Ball) :=
  (MM.card_prod ..).trans (congrArg _ ((MM.card_fin _).trans reps_room))
theorem key_le_slot : card Key ≤ card (Slot (Fin reps)) := card_slot ▸ (room_le _ ball_pos).1
theorem slot_le : (card (Slot (Fin reps)) : Rat) ≤ factor * card Key := by
  have a : card (Slot (Fin reps)) ≤ card Key + card Key / 2 ^ 121 + 2 ^ 258 :=
    card_slot ▸ Nat.le_trans (room_le _ ball_pos).2 (Nat.add_le_add_left card_ball _)
  refine Rat.le_trans (Rat.natCast_le_natCast.2 a) ?_
  rw [card_key']
  decide +kernel
end Threshold.Target
