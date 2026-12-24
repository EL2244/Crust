-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.SizeCheck`.
import MoulinMajority.Adaptive.Static.Proof.Check.Sized
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (le_per_mul)

theorem Plan.k_le (P : Plan) (h0 : 0 < P.products) (h : P.products ≤ 3751936) :
    P.k1 + P.k2 ≤ 3880 ∧ P.k1 ≤ 2048 ∧ 1 ≤ P.k2 ∧ P.k2 ≤ 3200 := by
  obtain ⟨j, hj, e, hl⟩ := P.k1_least
  have k2e : P.k2 = ceilDiv P.products (2 ^ j) := by rw [Plan.k2, e]
  have h11 := hl 11 (by norm_num)
  have hp : ceilDiv P.products (2 ^ 11) ≤ 1832 := by
    show (P.products + 2 ^ 11 - 1) / 2 ^ 11 ≤ 1832; norm_num; omega
  have hsum : P.k1 + P.k2 ≤ 3880 := by rw [k2e, e]; omega
  have hj11 : j ≤ 11 := by
    by_contra c
    have : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e] at hsum; norm_num at this; omega
  have k2p : 1 ≤ P.k2 := P.k2_pos h0
  refine ⟨hsum, ?_, k2p, ?_⟩
  · rw [e]; calc 2 ^ j ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hj11
      _ = 2048 := by norm_num
  rw [k2e]
  rw [k2e] at k2p
  unfold ceilDiv at hp k2p ⊢
  interval_cases j
  all_goals (have h' := hl 11 (by norm_num); unfold ceilDiv at h'; norm_num at h' hp k2p ⊢; omega)
theorem Plan.fourth_injOn' (P : Plan) (h : P.k2 ≤ 3200) : Set.InjOn P.fourth.at (range (2 * P.fourth.len - 1) : Set ℕ) := by
  intro a ha b hb hab
  have ha : a < 2 * (P.k2 + 1) - 1 := mem_range.1 (mem_coe.1 ha)
  have hb : b < 2 * (P.k2 + 1) - 1 := mem_range.1 (mem_coe.1 hb)
  have hP : Moulin.P = 16476570255361 := rfl
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b Moulin.P).1 hab) (by omega) (by omega)
theorem Plan.rounds_ok (P : Plan) (h0 : 0 < P.products) (h : P.products ≤ 3751936) :
    P.products ≤ P.k1 * P.k2 ∧ P.second.Ok ∧ P.fourth.Ok ∧ P.k1 + P.k2 ≤ 3880 := by
  obtain ⟨hs, h1, h2, h3⟩ := P.k_le h0 h
  refine ⟨P.cover, ⟨P.k1_pos, P.second_injOn, ?_⟩, ⟨?_, P.fourth_injOn' h3, ?_⟩, hs⟩
  · show 2 * P.k1 - 2 ≤ 6400; omega
  · show 1 < P.k2 + 1; omega
  · show 2 * (P.k2 + 1) - 2 ≤ 6400; omega
end MoulinMajority.Adaptive
