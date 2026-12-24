import MoulinHelped.Model.CheckTerms
import MoulinHelped.Model.PackedDeal
/-! # The first fold has the best width

The width of the check's first fold is chosen among the powers of 2 up to 2^16. For plans with at most 2^32 products no larger power
makes the two folds shorter. Each task that passes its tests, plain or packed, and each plan with the sizes that the check asks for, has fewer. -/
open MoulinMajority
namespace MoulinHelped
open MoulinMajority.Check
/-- No power of 2 makes the two folds shorter than k1 does. -/
theorem Plan.k1_best (P : Plan) (h : P.products ≤ 2 ^ 32) (j : ℕ) : P.k1 + P.k2 ≤ 2 ^ j + ceilDiv P.products (2 ^ j) := by
  unfold Plan.k2 Plan.k1
  set f : ℕ → ℕ := fun j => 2 ^ j + ceilDiv P.products (2 ^ j) with hf
  obtain ⟨m, hm⟩ : ∃ m, (List.range 17).argmin f = some m :=
    Option.ne_none_iff_exists'.1 fun e => by simpa using List.argmin_eq_none.1 e
  have low : ∀ i < 17, f m ≤ f i := fun i hi => List.le_of_mem_argmin (List.mem_range.2 hi) hm
  rw [hm, Option.getD_some]
  show f m ≤ f j
  by_cases hj : j < 17
  · exact low j hj
  · have a : f 16 ≤ 2 ^ 17 := by simp only [hf, ceilDiv]; omega
    have b : 2 ^ 17 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (low 16 (by norm_num)).trans (a.trans (b.trans (Nat.le_add_right _ _)))

theorem ceilDiv_le_self (n c : ℕ) : ceilDiv n c ≤ n := by
  unfold ceilDiv
  rcases c with _ | c
  · simp
  · rcases n with _ | n
    · simp
    · exact Nat.div_le_of_le_mul (by rw [show n + 1 + (c + 1) - 1 = n + 1 + c by omega]; nlinarith)
/-- The plans of a task that passes its tests meet the premise. -/
theorem Task.products_le {G : Setup} (t : Task G) (h : t.Ok) : t.plan.products ≤ 2 ^ 32 ∧ (Packed.plan t).products ≤ 2 ^ 32 := by
  have hK : t.attempts ≤ 32 := by
    rcases t with _ | ⟨S, key, K, k, w, T⟩ | _
    · exact Nat.zero_le _
    · exact h.2.2.2.2.1
    · exact Nat.zero_le _
  constructor
  · rcases t with _ | ⟨S, key, K, k, w, T⟩ | _
    · show 44305 ≤ _; norm_num
    · show 72329 * K ≤ _; have : K ≤ 32 := hK; omega
    · show 44305 ≤ _; norm_num
  · have a : Packed.polysPerUnit t ≤ 256 := ceilDiv_le_self _ _
    have b : Packed.attemptGroups t ≤ t.attempts := ceilDiv_le_self _ _
    have c : Packed.polysPerVector t ≤ 11 * 256 * 32 := Nat.mul_le_mul (by omega) hK
    exact max_le (by omega) (by omega)
/-- So does each plan with the sizes that the check asks for. -/
theorem Plan.Sized.products_le {P : Plan} (h : P.Sized) : P.products ≤ 2 ^ 32 :=
  h.1.trans ((Nat.mul_le_mul (show P.k1 ≤ 3183 by have := h.2.2.2; omega) (show P.k2 ≤ 3183 by have := h.2.2.2; omega)).trans (by norm_num))
end MoulinHelped
