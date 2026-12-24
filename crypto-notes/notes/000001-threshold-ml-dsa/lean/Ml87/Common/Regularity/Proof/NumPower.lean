import Ml87.Common.Regularity.Proof.NumSpan
-- A copy of `Common.Regularity.Proof.NumPower` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A sum over the field by the sizes of its elements -/

noncomputable section
namespace Common.Regularity.Num
open Classical Finset Real

theorem sum_size_le (N : ℕ) [NeZero N] (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ x : ZMod N, f x.valMinAbs.natAbs ≤ f 0 + 2 * ∑ n ∈ Ioc 0 (N / 2), f n := by
  have maps : ∀ x ∈ (univ : Finset (ZMod N)), x.valMinAbs.natAbs ∈ Icc 0 (N / 2) := fun x _ =>
    mem_Icc.2 ⟨Nat.zero_le _, ZMod.natAbs_valMinAbs_le x⟩
  have inner : ∀ j, ∑ x ∈ (univ : Finset (ZMod N)) with x.valMinAbs.natAbs = j, f x.valMinAbs.natAbs =
      #{x : ZMod N | x.valMinAbs.natAbs = j} * f j := fun j => by
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  have pair : ∀ j : ℕ, ({x : ZMod N | x.valMinAbs.natAbs = j} : Finset (ZMod N)) ⊆ {(j : ZMod N), -(j : ZMod N)} := by
    intro j x hx
    obtain rfl := (mem_filter.1 hx).2
    rw [mem_insert, mem_singleton]
    have e := ZMod.coe_valMinAbs x
    rcases Int.natAbs_eq x.valMinAbs with h | h <;> rw [h] at e
    · exact .inl (e.symm.trans (Int.cast_natCast _))
    · exact .inr (e.symm.trans (by rw [Int.cast_neg, Int.cast_natCast]))
  rw [← sum_fiberwise_of_maps_to maps, sum_congr rfl fun j _ => inner j, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    mul_sum]
  refine add_le_add (mul_le_of_le_one_left (hf 0) ?_) (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hf j))
  · have := card_le_card (pair 0)
    rw [Nat.cast_zero, neg_zero, insert_eq_of_mem (mem_singleton_self _), card_singleton] at this
    exact_mod_cast this
  · exact_mod_cast (card_le_card (pair j)).trans (card_le_two)

end Common.Regularity.Num

namespace Common.Regularity
open Finset _root_.Common.Regularity.Num

end Common.Regularity
