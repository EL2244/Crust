import LowerBounds.Epochs.Profiles.Proof.Attained
import LowerBounds.Epochs.Proof.Tables
/-! # The figures for profiles at 17 of 25 -/
namespace LowerBounds.Epochs.Profiles
open Finset LowerBounds.Looks
open scoped BigOperators

theorem o_sq (A : Table) {x y : ℚ} (ok : A.Ok x y) (hz : ∀ k ∈ Icc 1 (A.N / 2), 0 ≤ A.square k ∧ (min A.r (A.N - A.r) < k → A.square k = 0)) :
    ∀ k ∈ Icc 1 (A.N / 2), o A.N A.T A.r k ^ 2 = A.square k := fun k hk => by
  by_cases c : k ≤ min A.r (A.N - A.r)
  · rw [A.o_eq ok k (mem_Icc.2 ⟨(mem_Icc.1 hk).1, c⟩), Real.sq_sqrt (by exact_mod_cast (hz k hk).1)]
  · simp [o_past ok.1 ok.2.1 (not_le.1 c) (mem_Icc.1 hk).2, (hz k hk).2 (not_le.1 c)]

theorem sq16 : ∀ k ∈ Icc 1 12, o 25 17 16 k ^ 2 = t17_16.square k := o_sq t17_16 ok17_16 (by decide +kernel)
theorem sq12 : ∀ k ∈ Icc 1 12, o 25 17 12 k ^ 2 = t17_12.square k := o_sq t17_12 ok17_12 (by decide +kernel)
theorem sq8 : ∀ k ∈ Icc 1 12, o 25 17 8 k ^ 2 = t17_8.square k := o_sq t17_8 ok17_8 (by decide +kernel)

theorem total_beside (n r k : ℕ) : total 25 17 (beside n r) k = o 25 17 16 k ^ 2 + n * o 25 17 r k ^ 2 := by
  simp [total, beside, Fin.sum_univ_succ]

/-- The list holds the roots of `q` in units of `10⁻⁷`, and the value lies between `lo` and `hi`. -/
def Roots (q : ℕ → ℚ) (L : List ℕ) (lo hi : ℚ) : Prop :=
  (∀ k ∈ Icc 1 12, ((L.getD k 0 : ℕ) / 10 ^ 7 : ℚ) ^ 2 ≤ q k ∧ q k ≤ (((L.getD k 0 : ℕ) + 1) / 10 ^ 7) ^ 2) ∧
    lo < (1 / 17 + ∑ k ∈ Icc 1 12, ((L.getD k 0 : ℕ) / 10 ^ 7 : ℚ)) ^ 2 ∧
    (1 / 17 + ∑ k ∈ Icc 1 12, (((L.getD k 0 : ℕ) + 1) / 10 ^ 7 : ℚ)) ^ 2 < hi

instance (q : ℕ → ℚ) (L : List ℕ) (lo hi : ℚ) : Decidable (Roots q L lo hi) := by unfold Roots; infer_instance

theorem Roots.value {q : ℕ → ℚ} {L : List ℕ} {lo hi : ℚ} (h : Roots q L lo hi) {m : ℕ → ℝ} (hm : ∀ k ∈ Icc 1 12, m k = q k) :
    lo < value 25 17 m ∧ value 25 17 m < hi := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2 := (Rat.cast_lt (K := ℝ)).2 h2
  have h3 := (Rat.cast_lt (K := ℝ)).2 h3
  push_cast at h2 h3
  refine ⟨h2.trans_le ?_, lt_of_le_of_lt ?_ h3⟩ <;>
    refine pow_le_pow_left₀ (by positivity) (add_le_add (by norm_num) (sum_le_sum fun k hk => ?_)) 2 <;> rw [hm k hk]
  · exact Real.le_sqrt_of_sq_le (by simpa using (Rat.cast_le (K := ℝ)).2 (h1 k hk).1)
  · exact Real.sqrt_le_iff.2 ⟨by positivity, by simpa using (Rat.cast_le (K := ℝ)).2 (h1 k hk).2⟩

theorem at8 (n : ℕ) : ∀ k ∈ Icc 1 12, total 25 17 (beside n 8) k = (t17_16.square k + n * t17_8.square k : ℚ) := fun k hk => by
  rw [total_beside, sq16 k hk, sq8 k hk]; push_cast; rfl

theorem at0 (n : ℕ) : ∀ k ∈ Icc 1 12, total 25 17 (beside n 0) k = t17_16.square k := fun k hk => by
  rw [total_beside, sq16 k hk, o_past (by decide) (by decide) (mem_Icc.1 hk).1 (mem_Icc.1 hk).2]; simp

theorem table_holds : ClaimTable := by
  have alone : Roots t17_16.square [0, 3880570, 2567180, 1946523, 1551263, 1262349, 1033217, 841220, 673710, 522875] 2.21 2.211 := by
    decide +kernel
  refine ⟨fun n r f h => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rw [abs_lt]
    rcases h with h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · have := Roots.value (L := [0, 5197816, 2794920, 1982263, 1555993, 1262843, 1033254, 841221, 673710, 522875]) (lo := 2.706)
        (hi := 2.708) (by decide +kernel) (at8 3)
      norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    · have := Roots.value (L := [0, 6554535, 3072425, 2028937, 1562279, 1263502, 1033303, 841224, 673710, 522875]) (lo := 3.29)
        (hi := 3.292) (by decide +kernel) (at8 7)
      norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    · have := Roots.value (q := fun k => t17_16.square k + 7 * t17_12.square k)
        (L := [0, 8354151, 4277975, 2617110, 1792701, 1338483, 1053444, 845485, 674343, 522925]) (lo := 4.868) (hi := 4.869)
        (by decide +kernel) (m := total 25 17 (beside 7 12)) fun k hk => by rw [total_beside, sq16 k hk, sq12 k hk]; push_cast; rfl
      norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    · have := alone.value (at0 15)
      norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    · have := alone.value (at0 7)
      norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
  · obtain ⟨n, X, h0, h1, h2, h3⟩ := exists_best (N := 25) (T := 17) (beside 7 0) (by decide) (by decide) (by decide)
    refine ⟨n, X, h0, h3 _ (fun e => ⟨e, le_rfl⟩) (sum_le_sum fun k _ => Real.div_sqrt.le), h3 _ (fun _ => ⟨0, by decide⟩) ?_, h1,
      fun e => (expect_congr rfl (h2 e)).trans (expect_const (pairs_nonempty (r := 0) (by norm_num) (by norm_num)) _)⟩
    have c : (∀ k ∈ Icc 1 12, 0 ≤ t17_8.square k ∧ t17_16.low k ^ 2 ≤ t17_16.square k ∧ (0 < t17_16.low k ∨ t17_8.square k = 0)) ∧
        ∑ k ∈ Icc 1 12, 8 * t17_8.square k / t17_16.low k ≤ ∑ k ∈ Icc 1 12, t17_16.low k := by decide +kernel
    have low : ∀ k ∈ Icc 1 12, (t17_16.low k : ℝ) ≤ √(total 25 17 (beside 7 0) k) := fun k hk =>
      Real.le_sqrt_of_sq_le (by rw [at0 7 k hk]; exact_mod_cast (c.1 k hk).2.1)
    have c2 := (Rat.cast_le (K := ℝ)).2 c.2
    push_cast at c2
    refine le_trans (sum_le_sum fun k hk => ?_) (c2.trans (sum_le_sum low))
    rw [show total 25 17 (fun _ : Fin 8 => 8) k = 8 * t17_8.square k by simp [total, sq8 k hk]]
    rcases (c.1 k hk).2.2 with p | z
    · exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (by exact_mod_cast (c.1 k hk).1)) (by exact_mod_cast p) (low k hk)
    · simp [z]
  · have := Roots.value (L := [0, 10522672, 4044716, 2216363, 1588715, 1266297, 1033511, 841233, 673710, 522875]) (lo := 5.4)
      (hi := 5.43) (by decide +kernel) (at8 24)
    norm_num at this ⊢; linarith [this.2]
  · have := Roots.value (L := [0, 10710406, 4094726, 2226897, 1590256, 1266462, 1033523, 841233, 673710, 522875]) (lo := 5.54)
      (hi := 5.55) (by decide +kernel) (at8 25)
    norm_num at this ⊢; linarith [this.1]

end LowerBounds.Epochs.Profiles
