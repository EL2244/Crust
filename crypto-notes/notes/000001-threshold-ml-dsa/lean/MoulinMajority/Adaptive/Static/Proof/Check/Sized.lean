-- Counterpart under static corruption: `MoulinMajority.Proof.Check.Sized`.
import Moulin.Proof.Majority.Alg.Sizes
import MoulinMajority.Adaptive.Static.Model.CheckTerms
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
open MoulinMajority.Check (le_per_mul orderOf_second)
variable {G : Setup} (P : Plan)

theorem Plan.k1_least : ∃ j ≤ 16, P.k1 = 2 ^ j ∧ ∀ i ≤ 16, 2 ^ j + ceilDiv P.products (2 ^ j) ≤ 2 ^ i + ceilDiv P.products (2 ^ i) := by
  unfold Plan.k1
  cases e : (List.range 17).argmin fun j => 2 ^ j + ceilDiv P.products (2 ^ j) with
  | none => exact absurd (List.argmin_eq_none.1 e) (by decide)
  | some j =>
    refine ⟨j, Nat.le_of_lt_succ (List.mem_range.1 (List.argmin_mem e)), rfl, fun i hi => ?_⟩
    exact List.le_of_mem_argmin (f := fun j => 2 ^ j + ceilDiv P.products (2 ^ j)) (List.mem_range.2 (Nat.lt_succ_of_le hi)) e
theorem Plan.k1_pow : ∃ j ≤ 16, P.k1 = 2 ^ j := let ⟨j, hj, e, _⟩ := P.k1_least; ⟨j, hj, e⟩
theorem Plan.k1_pos : 0 < P.k1 := by
  obtain ⟨j, -, e⟩ := P.k1_pow
  rw [e]; exact Nat.two_pow_pos j
theorem Plan.cover : P.products ≤ P.k1 * P.k2 := le_per_mul _ _ P.k1_pos
theorem Plan.k2_pos (h : 0 < P.products) : 0 < P.k2 := by
  refine Nat.pos_of_ne_zero fun e => ?_
  have := P.cover
  rw [e, Nat.mul_zero] at this
  omega
theorem Plan.sum_le (h : P.products ≤ 2323366) : P.k1 + P.k2 ≤ 3183 := by
  obtain ⟨j, -, e, hl⟩ := P.k1_least
  have h11 : 2 ^ j + ceilDiv P.products (2 ^ j) ≤ 2048 + (P.products + 2048 - 1) / 2048 := hl 11 (by omega)
  rw [Plan.k2, e]
  omega
theorem Plan.second_injOn : Set.InjOn P.second.at (range (2 * P.second.len - 1) : Set ℕ) := by
  obtain ⟨j, hj, e⟩ := P.k1_pow
  have ho := orderOf_second hj
  rw [← e] at ho
  have hi := pow_injOn_Iio_orderOf (x := (7 : Fp) ^ ((Moulin.P - 1) / (2 * P.k1)))
  rw [ho] at hi
  intro a ha b hb hab
  have ha : a < 2 * P.k1 - 1 := mem_range.1 (mem_coe.1 ha)
  have hb : b < 2 * P.k1 - 1 := mem_range.1 (mem_coe.1 hb)
  let x (n : ℕ) : ℕ := if n < P.k1 then 2 * n else 2 * (n - P.k1) + 1
  have hx (n : ℕ) : P.second.at n = ((7 : Fp) ^ ((Moulin.P - 1) / (2 * P.k1))) ^ x n := (apply_ite _ _ _ _).symm
  have lt (n : ℕ) (hn : n < 2 * P.k1 - 1) : x n < 2 * P.k1 := by
    simp only [x]; split_ifs <;> omega
  rw [hx, hx] at hab
  have := hi (lt a ha) (lt b hb) hab
  simp only [x] at this
  split_ifs at this <;> omega
theorem Plan.fourth_injOn (h : P.k1 + P.k2 ≤ 3183) : Set.InjOn P.fourth.at (range (2 * P.fourth.len - 1) : Set ℕ) := by
  intro a ha b hb hab
  have ha : a < 2 * (P.k2 + 1) - 1 := mem_range.1 (mem_coe.1 ha)
  have hb : b < 2 * (P.k2 + 1) - 1 := mem_range.1 (mem_coe.1 hb)
  have hP : Moulin.P = 16476570255361 := rfl
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b Moulin.P).1 hab) (by omega) (by omega)
theorem Plan.sized_of (h0 : 0 < P.products) (h : P.products ≤ 2323366) : P.Sized := by
  have hs := P.sum_le h
  have h1 := P.k1_pos
  have h2 := P.k2_pos h0
  refine ⟨P.cover, ⟨h1, P.second_injOn, ?_⟩, ⟨?_, P.fourth_injOn hs, ?_⟩, hs⟩
  · show 2 * P.k1 - 2 ≤ 6400; omega
  · show 1 < P.k2 + 1; omega
  · show 2 * (P.k2 + 1) - 2 ≤ 6400; omega
theorem Task.sized (t : Task G) (h : t.Ok) : t.plan.Sized := by
  cases t with
  | keygen ρ => exact Plan.sized_of _ (show 0 < 44305 by norm_num) (show 44305 ≤ 2323366 by norm_num)
  | reshare S k ρ => exact Plan.sized_of _ (show 0 < 44305 by norm_num) (show 44305 ≤ 2323366 by norm_num)
  | batch S k K =>
    obtain ⟨K, k', w⟩ := K
    obtain ⟨-, -, -, h4, h32, -⟩ := h
    exact Plan.sized_of _ (show 0 < 72329 * K by omega) (show 72329 * K ≤ 2323366 by omega)
end MoulinMajority.Adaptive
