import Ml87.Glaze.Moulin.Proof.Engine.FactsEmbRoots
import Ml87.Glaze.Moulin.Proof.Engine.FactsStrand
-- A copy of `Moulin.Proof.Engine.FactsEmb`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {j k : ℕ} {x y u : O}

theorem exists_embedHom (k : ℕ) : ∃ f : O →+* ℂ, f Z = rootC 16384 k ∧ ∀ x, f x = embed x k :=
  ⟨Facts.evalAt _ (Facts.rootC_pow_n (NeZero.ne 16384) k), Facts.evalAt_rt _, fun x => Facts.evalAt_apply _ x⟩
theorem embed_mul (x y : O) (k : ℕ) : embed (x * y) k = embed x k * embed y k := by
  obtain ⟨f, -, h⟩ := exists_embedHom k
  rw [← h, ← h, ← h, map_mul]
theorem rootC_pow_four (k : ℕ) : rootC 16384 k ^ 1 = rootC 16384 k := pow_one _
theorem embed_strand4 (x : O) (j k : ℕ) : embed (strand 1 j x) k = embed4 x j k := by
  obtain ⟨f, hZ, h⟩ := exists_embedHom k
  rw [← h, strand, poly, map_sum, embed4, show 16384 / 1 = 16384 from rfl]
  exact sum_congr rfl fun e _ => by rw [map_zsmul, map_pow, hZ, pow_mul, rootC_pow_four, zsmul_eq_mul]
theorem embed4_dot (x y : O) (hj : j < 1) (k : ℕ) : embed4 (dot x y) j k = embed4 x j k * embed4 y j k := by
  rw [← embed_strand4, strand_dot hj, embed_mul, embed_strand4, embed_strand4]
theorem norm_embed_le (x : O) (k : ℕ) : ‖embed x k‖ ≤ len1 x := by
  rw [embed, len1, Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => le_of_eq ?_)
  rw [norm_mul, norm_pow, Facts.norm_rootC (NeZero.ne 16384), one_pow, mul_one, Complex.norm_intCast, Nat.cast_natAbs,
    Int.cast_abs]

theorem embed_eq (x : O) (k : ℕ) : embed x k = Facts.valC 16384 (fun i => (co x i : ℝ)) k :=
  sum_congr rfl fun i _ => by rw [Complex.ofReal_intCast]
theorem embed4_eq (x : O) (j k : ℕ) : embed4 x j k = Facts.valC 16384 (fun e => (co x (1 * e + j) : ℝ)) k :=
  sum_congr rfl fun i _ => by rw [Complex.ofReal_intCast]
theorem cast_lenSq (x : O) : (lenSq x : ℝ) = ∑ i ∈ range 16384, (co x i : ℝ) ^ 2 := by
  rw [lenSq, Int.cast_sum]
  exact sum_congr rfl fun i _ => Int.cast_pow _ _
theorem cast_lenSq_strand4 (x : O) (j : ℕ) :
    (lenSq (strand 1 j x) : ℝ) = ∑ e ∈ range 16384, (co x (1 * e + j) : ℝ) ^ 2 := by
  rw [cast_lenSq, ← Facts.sum_dvd_range (d := 1) (by norm_num) 16384 fun i => (co x (i + j) : ℝ) ^ 2]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 16384 := mem_range.1 hi
  rw [co_strand (by norm_num)]
  by_cases h : 1 ∣ i
  · rw [if_pos ⟨h, hi'⟩, if_pos h]
  · rw [if_neg fun h' => h h'.1, if_neg h, Int.cast_zero, zero_pow two_ne_zero]

theorem parseval (x : O) : ∑ k ∈ range 16384, ‖embed x k‖ ^ 2 = 16384 * (lenSq x : ℝ) := by
  rw [cast_lenSq, sum_congr rfl fun k _ => by rw [embed_eq], Facts.parseval_gen (NeZero.ne 16384), Nat.cast_ofNat]
theorem parseval_part (x : O) (j : ℕ) :
    ∑ k ∈ range 16384, ‖embed4 x j k‖ ^ 2 = 16384 * (lenSq (strand 1 j x) : ℝ) := by
  rw [cast_lenSq_strand4, sum_congr rfl fun k _ => by rw [embed4_eq], Facts.parseval_gen (NeZero.ne 16384),
    Nat.cast_ofNat]
theorem parseval4_sum (x : O) : ∑ j ∈ range 1, ∑ k ∈ range 16384, ‖embed4 x j k‖ ^ 2 = 16384 * (lenSq x : ℝ) := by
  rw [sum_congr rfl fun j _ => parseval_part x j, ← mul_sum, ← lenSq_strand4 x, Int.cast_sum]
theorem embed_sq_le (x : O) (k : ℕ) : ‖embed x k‖ ^ 2 ≤ 8192 * (lenSq x : ℝ) := by
  have h := Facts.sq_le_half (n := 16384) (by norm_num) (fun i => (co x i : ℝ)) k
  rw [← embed_eq, ← cast_lenSq, Nat.cast_ofNat] at h
  linarith
theorem embed4_sq_le (x : O) (j k : ℕ) : ‖embed4 x j k‖ ^ 2 ≤ 8192 * (lenSq (strand 1 j x) : ℝ) := by
  have h := Facts.sq_le_half (n := 16384) (by norm_num) (fun e => (co x (1 * e + j) : ℝ)) k
  rw [← embed4_eq, ← cast_lenSq_strand4, Nat.cast_ofNat] at h
  linarith
theorem embed4_sq_le_size (x : O) (j k : ℕ) : ‖embed4 x j k‖ ^ 2 ≤ 2 ^ 27 * (size x : ℝ) ^ 2 := by
  have h := (In_strand (d := 1) (by norm_num) j x).lenSq_le (by norm_num)
  have hs : (size (strand 1 j x) : ℝ) ≤ size x := Nat.cast_le.2 (size_strand_le (by norm_num) j x)
  have h' : (lenSq (strand 1 j x) : ℝ) ≤ 16384 * (size (strand 1 j x) : ℝ) ^ 2 := by exact_mod_cast h
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have h3 := embed4_sq_le x j k
  linarith
theorem lenSq_mul_le_of {b : ℝ} (hb : ∀ k < 16384, ‖embed x k‖ ^ 2 ≤ b) (y : O) :
    (lenSq (x * y) : ℝ) ≤ b * lenSq y := by
  have h : ∑ k ∈ range 16384, ‖embed (x * y) k‖ ^ 2 ≤ ∑ k ∈ range 16384, b * ‖embed y k‖ ^ 2 :=
    sum_le_sum fun k hk => by
      rw [embed_mul, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hb k (mem_range.1 hk)) (sq_nonneg _)
  rw [← mul_sum, parseval, parseval] at h
  linarith
theorem lenSq_dot_le_of {b : ℝ} (hb : ∀ j < 1, ∀ k < 16384, ‖embed4 x j k‖ ^ 2 ≤ b) (y : O) :
    (lenSq (dot x y) : ℝ) ≤ b * lenSq y := by
  have h : ∑ j ∈ range 1, ∑ k ∈ range 16384, ‖embed4 (dot x y) j k‖ ^ 2 ≤
      ∑ j ∈ range 1, b * ∑ k ∈ range 16384, ‖embed4 y j k‖ ^ 2 :=
    sum_le_sum fun j hj => by
      rw [mul_sum]
      exact sum_le_sum fun k hk => by
        rw [embed4_dot x y (mem_range.1 hj), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (hb j (mem_range.1 hj) k (mem_range.1 hk)) (sq_nonneg _)
  rw [← mul_sum, parseval4_sum, parseval4_sum] at h
  linarith
theorem lenSq_mul_le (x y : O) : lenSq (x * y) ≤ 8192 * lenSq x * lenSq y := by
  exact_mod_cast lenSq_mul_le_of (fun k _ => embed_sq_le x k) y
theorem lenSq_dot_le (x y : O) : lenSq (dot x y) ≤ 8192 * lenSq x * lenSq y := by
  have h (j k : ℕ) : ‖embed4 x j k‖ ^ 2 ≤ 8192 * (lenSq x : ℝ) := by
    have h1 : (lenSq (strand 1 j x) : ℝ) ≤ lenSq x := Int.cast_le.2 (lenSq_strand_le (by norm_num) j x)
    have h2 := embed4_sq_le x j k
    linarith
  exact_mod_cast lenSq_dot_le_of (fun j _ k _ => h j k) y
theorem const_dot_sq_le {b : ℝ} (hb : ∀ j < 1, ∀ k < 16384, ‖embed4 x j k‖ ^ 2 ≤ b) (w y : O) :
    (co (fold (dot w (dot x y))) 0 : ℝ) ^ 2 ≤ b * lenSq w * lenSq y := by
  have h1 : (co (fold (dot w (dot x y))) 0 : ℝ) ^ 2 ≤ lenSq w * lenSq (dot x y) := by
    exact_mod_cast const_dot_sq_le_lenSq w (dot x y)
  have h2 := mul_le_mul_of_nonneg_left (lenSq_dot_le_of hb y) (Int.cast_nonneg (R := ℝ) (lenSq_nonneg w))
  linarith
end Moulin.Engine
