import NistP.Models.Vartime.TwoLadder
/-! # The coefficients of the ladder are near the numbers divided by a power of 32 -/
namespace NistP.Models.Vartime

variable {d e : ℕ → ℤ} {k top : ℕ} {c c' : ℤ}

theorem twoRels_fst (h : ∀ i, |d i| < 32) (hc : |c| < 32) : ∀ r ∈ twoRels d e k top c c', |r.1| < 32 ^ (top + 2) := by
  have one : (32 : ℤ) ^ 1 ≤ 32 ^ (top + 2) := pow_le_pow_right₀ (by decide) (by omega)
  simp only [twoRels, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_range,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun i _ => ?_, fun m hm => ?_⟩
  · have := h i; omega
  · have p : (32 : ℤ) ^ (m + 1 + 1) ≤ 32 ^ (top + 2) := pow_le_pow_right₀ (by decide) (by omega)
    have u := abs_lt.1 (up_lt (top := top) h hc m)
    have w := abs_lt.1 (h (top - m))
    rw [pow_succ] at p
    simp only [up, abs_lt]
    omega

theorem up_near (h : ∀ i, |d i| < 32) (m : ℕ) : ∀ j, |up d top c (m + j) - 32 ^ j * up d top c m| < 32 ^ j
  | 0 => by simp
  | j + 1 => by
    have := abs_lt.1 (up_near h m j)
    have := abs_lt.1 (h (top - (m + j)))
    rw [← Nat.add_assoc, up, pow_succ, mul_right_comm, abs_lt]; omega

theorem twoRels_near (hd : ∀ i, |d i| < 32) (he : ∀ i, |e i| < 32) : ∀ r ∈ twoRels d e k top c c', |r.1| < 32 ∨
    ∃ j, |up d top c (top + 1) - 32 ^ j * r.1| ≤ 63 * 32 ^ j ∧ |up e top c' (top + 1) - 32 ^ j * r.2| ≤ 63 * 32 ^ j := by
  simp only [twoRels, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_range,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun i _ => ⟨.inl (hd i), .inl (hd i)⟩, fun m hm => ?_⟩
  have key : ∀ {d : ℕ → ℤ} {c}, (∀ i, |d i| < 32) → |up d top c (top + 1) - 32 ^ (top - m) * up d top c (m + 1)| ≤ 63 * 32 ^ (top - m) ∧
      |up d top c (top + 1) - 32 ^ (top - m) * (32 * up d top c m - d (top - m))| ≤ 63 * 32 ^ (top - m) := fun {d c} h => by
    have a := abs_lt.1 (up_near (top := top) (c := c) h (m + 1) (top - m))
    have b := abs_lt.1 (h (top - m))
    have p : (0 : ℤ) < 32 ^ (top - m) := pow_pos (by decide) _
    have q := And.intro (mul_le_mul_of_nonneg_left (show -31 ≤ d (top - m) by omega) p.le)
      (mul_le_mul_of_nonneg_left (show d (top - m) ≤ 31 by omega) p.le)
    rw [show m + 1 + (top - m) = top + 1 by omega] at a
    generalize up d top c (top + 1) = K at a ⊢
    rw [up, mul_add] at a
    rw [up, mul_add, mul_sub, abs_le, abs_le]
    omega
  exact ⟨.inr ⟨_, (key hd).1, (key he).1⟩, .inr ⟨_, (key hd).2, (key he).2⟩⟩

end NistP.Models.Vartime
