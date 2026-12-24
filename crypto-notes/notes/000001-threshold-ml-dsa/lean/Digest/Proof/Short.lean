import Digest.Statement

/-!
# Short streams are rare

A dropped draw weighs 17 and a kept one 6. A short stream drops at least 441 of its 9,656 draws, so the product
of its weights is large, and Markov's inequality on this product bounds the count of short streams.
-/

namespace Digest

open Finset

/-- The weight of a draw, read modulo 2^46. -/
def weigh (v : ℕ) : ℕ := if v < P then 6 else 17

theorem prod_weigh (l : List ℕ) :
    (l.map weigh).prod = 6 ^ (l.filter (· < P)).length * 17 ^ (l.length - (l.filter (· < P)).length) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have := List.length_filter_le (· < P) l
    by_cases h : v < P
    · simp only [List.map_cons, List.prod_cons, weigh, h, ih, if_true, List.filter_cons_of_pos, decide_true,
        List.length_cons, Nat.add_sub_add_right, pow_succ]
      ring
    · simp [weigh, h, ih, Nat.succ_sub this, pow_succ, mul_comm, mul_left_comm]

theorem weight_of_short {k a b : ℕ} (h : k ≤ a) : 6 ^ a * 17 ^ b ≤ 6 ^ k * 17 ^ (a + b - k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show k + j + b - k = j + b by omega, pow_add, pow_add, mul_assoc]
  gcongr
  norm_num

/-- The weights of all draws add to at most 371/60 a draw. -/
theorem sum_weigh {N : ℕ} (hN : N = 2 ^ 48) : 60 * ∑ d : Fin N, weigh (d.val % 2 ^ 46) ≤ 371 * N := by
  have hP : P = 69201603452929 := by norm_num [P]
  have dropped : #{d : Fin N | ¬ d.val % 2 ^ 46 < P} ≤ #(range 4 ×ˢ Ico P (2 ^ 46)) := by
    refine card_le_card_of_injOn (fun d => (d.val / 2 ^ 46, d.val % 2 ^ 46)) (fun d hd => ?_) fun d _ e _ h => ?_
    · have := d.isLt
      have hd' := (mem_filter.1 hd).2
      exact mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_Ico.2 (by dsimp only; omega)⟩
    · simp only [Prod.mk.injEq] at h
      exact Fin.ext (by omega)
  rw [card_product, card_range, Nat.card_Ico] at dropped
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun d => d.val % 2 ^ 46 < P
  rw [card_univ, Fintype.card_fin] at split
  simp only [weigh, sum_ite, sum_const, smul_eq_mul]
  omega

theorem numbers : 371 ^ 9656 * 2 ^ 240 ≤ 60 ^ 9656 * (6 ^ 9215 * 17 ^ 441) := by decide +kernel

theorem join_bounds {A B W Z T U c : ℕ} (pos : 0 < A * W) (h1 : c * W ≤ U) (h2 : A * U ≤ B * T)
    (h3 : B * Z ≤ A * W) : c * Z ≤ T := by
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc A * W * (c * Z) = A * (c * W) * Z := by ring
    _ ≤ A * U * Z := by gcongr
    _ ≤ B * T * Z := by gcongr
    _ = B * Z * T := by ring
    _ ≤ A * W * T := by gcongr

theorem count_short {N n a b c z : ℕ} (hN : N = 2 ^ 48) (hn : n = a + b) (hc : c = a + 1)
    (h : 371 ^ n * z ≤ 60 ^ n * (6 ^ a * 17 ^ b)) :
    ∃ s : Finset (Fin n → Fin N), #s * z ≤ Fintype.card (Fin n → Fin N) ∧
      ∀ x, ((List.ofFn fun i => (x i).val % 2 ^ 46).filter (· < P)).length < c ↔ x ∈ s := by
  subst hn hc
  refine ⟨univ.filter fun x : Fin (a + b) → Fin N =>
    ((List.ofFn fun i => (x i).val % 2 ^ 46).filter (· < P)).length < a + 1, ?_, fun x => by
      rw [mem_filter, and_iff_right (mem_univ x)]⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine join_bounds (U := (∑ d : Fin N, weigh (d.val % 2 ^ 46)) ^ (a + b)) (by positivity) ?_ ?_ h
  · rw [Fintype.sum_pow, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    have h := prod_weigh (List.ofFn fun i => (x i).val % 2 ^ 46)
    rw [List.map_ofFn, List.prod_ofFn, List.length_ofFn] at h
    exact (weight_of_short (Nat.le_of_lt_succ (mem_filter.1 hx).2)).trans h.ge
  · rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (sum_weigh hN) _

theorem chance_map {α : Type} [Fintype α] [Nonempty α] (s : Finset α) (f : α → Bool)
    (hf : ∀ x, f x = true ↔ x ∈ s) {z : ℕ} (h : #s * 2 ^ z ≤ Fintype.card α) :
    chance ((PMF.uniformOfFintype α).map f) ≤ 2⁻¹ ^ z := by
  classical
  have e : (PMF.uniformOfFintype α).map f true = (#s : ENNReal) / Fintype.card α := by
    rw [PMF.map_apply, tsum_fintype, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, ← Finset.sum_ite_mem_eq s]
    refine sum_congr rfl fun x _ => ?_
    rw [PMF.uniformOfFintype_apply]
    by_cases c : x ∈ s
    · rw [if_pos ((hf x).2 c).symm, if_pos c]
    · rw [if_neg fun e => c ((hf x).1 e.symm), if_neg c]
  have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [chance, e, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_le_iff₀ pos, inv_pow,
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem isNone_matrixOf (x : Stream) : (matrixOf x).isNone = true ↔ (kept x).length < 9216 := by
  unfold matrixOf
  by_cases c : (kept x).length < 9216
  · rw [if_pos c]; exact iff_of_true rfl c
  · rw [if_neg c]; exact iff_of_false Bool.false_ne_true c

theorem rarelyShort : RarelyShort := by
  obtain ⟨s, h, hs⟩ := count_short (N := 2 ^ 48) (n := 9656) (c := 9216) rfl (by norm_num) (by norm_num) numbers
  refine chance_map (z := 240) s _ (fun x => ?_) h
  rw [isNone_matrixOf, ← hs, kept]

end Digest
