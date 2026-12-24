import Graupel.Keygen.Whole.Witness.BitsNorm
/-! # Inner products of products of basis elements, and their sums -/
noncomputable section
namespace Graupel.Keygen.Whole.BitRate.Inner
open Finset Function
open Graupel.Keygen.Whole.BasisProduct (root)

section
variable {A B : Type} [Fintype A] [Fintype B] (M : A → A → A → ℤ) (N : B → B → B → ℤ)
/-- The inner product of u a u b with u c u e, and six sums of such products. -/
def inner (a b c e : A) : ℤ := ∑ k, M a k b * M c k e
def row (b c : A) : ℤ := ∑ a, inner M a b a c
def full : ℤ := ∑ a, ∑ b, ∑ c, ∑ e, inner M a b c e ^ 2
def cross : ℤ := ∑ a, ∑ b, ∑ c, ∑ e, inner M a b c e * inner M a c b e
def rows : ℤ := ∑ b, ∑ c, row M b c ^ 2
def shared : ℤ := ∑ b, ∑ c, ∑ a, inner M a b a c ^ 2
def squared : ℤ := ∑ b, ∑ c, ∑ a, inner M a a b c ^ 2
def norms : ℤ := ∑ a, ∑ b, inner M a b a b ^ 2
theorem inner_mix (a b c e : A × B) : inner (mix M N) a b c e = inner M a.1 b.1 c.1 e.1 * inner N a.2 b.2 c.2 e.2 := by
  simp only [inner, mix, ← sum_mix, mul_mul_mul_comm (M _ _ _) (N _ _ _)]
theorem row_mix (b c : A × B) : row (mix M N) b c = row M b.1 c.1 * row N b.2 c.2 := by simp only [row, inner_mix, ← sum_mix]
theorem full_mix : full (mix M N) = full M * full N := by simp only [full, inner_mix, mul_pow, ← sum_mix]
theorem cross_mix : cross (mix M N) = cross M * cross N := by
  simp only [cross, inner_mix, ← sum_mix, mul_mul_mul_comm (inner M _ _ _ _) (inner N _ _ _ _)]
theorem rows_mix : rows (mix M N) = rows M * rows N := by simp only [rows, row_mix, mul_pow, ← sum_mix]
theorem shared_mix : shared (mix M N) = shared M * shared N := by simp only [shared, inner_mix, mul_pow, ← sum_mix]
theorem squared_mix : squared (mix M N) = squared M * squared N := by simp only [squared, inner_mix, mul_pow, ← sum_mix]
theorem norms_mix : norms (mix M N) = norms M * norms N := by simp only [norms, inner_mix, mul_pow, ← sum_mix]
theorem inner_le (a b c e : A) : inner M a b c e ^ 2 ≤ inner M a b a b * inner M c e c e := by
  simpa only [inner, ← sq] using sum_mul_sq_le_sq_mul_sq univ (fun k => M a k b) fun k => M c k e
end

/-! ## The powers of X -/
theorem inner_shift (a b c e : Fin 256) : inner shift a b c e = shift a (b + a) b * shift c (b + a) e :=
  sum_eq_single _ (fun k _ h => by rw [shift, if_neg (Ne.symm h), zero_mul]) (by simp)
theorem shift_inner_sq (a b c e : Fin 256) : inner shift a b c e ^ 2 = if e = b + a - c then 1 else 0 := by
  rw [inner_shift, mul_pow, shift_sq, shift_sq, if_pos rfl, one_mul]
  exact if_congr eq_sub_iff_add_eq.symm rfl rfl
theorem shift_pair (a b c : Fin 256) : inner shift a b a c = if c = b then 1 else 0 := by
  split_ifs with h
  · rw [h, inner_shift, ← sq, shift_sq, if_pos rfl]
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [shift_inner_sq, add_sub_cancel_right, if_neg h])
theorem row_shift (b c : Fin 256) : row shift b c = if c = b then 256 else 0 := by
  simp only [row, shift_pair]; split_ifs <;> simp
theorem full_shift : full shift = 256 ^ 3 := by simp [full, shift_inner_sq]
theorem rows_shift : rows shift = 256 ^ 3 := by simp [rows, row_shift]
theorem shared_shift : shared shift = 256 ^ 2 := by simp [shared, shift_pair, sum_ite_irrel]
theorem norms_shift : norms shift = 256 ^ 2 := by simp [norms, shift_pair]
theorem squared_shift : squared shift = 256 ^ 2 := by
  rw [squared, sum_congr rfl fun _ _ => sum_comm]; simp [shift_inner_sq]
theorem doubles : ∀ b : Fin 256, ∑ c : Fin 256, (if b + b = c + c then 1 else 0 : ℤ) = 2 := by decide +kernel
theorem cross_shift : cross shift ≤ 2 * 256 ^ 2 := by
  have one (a b c e : Fin 256) : inner shift a b c e * inner shift a c b e ≤
      (if b + b = c + c then 1 else 0) * if e = b + a - c then 1 else 0 := by
    have p := shift_inner_sq a b c e; have q := shift_inner_sq a c b e
    by_cases h : e = b + a - c
    · by_cases h' : e = c + a - b
      · rw [if_pos h] at p; rw [if_pos h'] at q
        have : b + b = c + c := by
          have u := eq_sub_iff_add_eq.1 h; have v := eq_sub_iff_add_eq.1 h'
          refine add_right_cancel (b := e + a) ?_
          calc b + b + (e + a) = (e + b) + (b + a) := by abel
            _ = (c + a) + (e + c) := by rw [v, u]
            _ = c + c + (e + a) := by abel
        rw [if_pos this, if_pos h]; nlinarith [sq_nonneg (inner shift a b c e - inner shift a c b e)]
      · rw [if_neg h', pow_eq_zero_iff two_ne_zero] at q; rw [q, mul_zero]; positivity
    · rw [if_neg h, pow_eq_zero_iff two_ne_zero] at p; rw [p, zero_mul]; positivity
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => sum_le_sum fun e _ => one a b c e).trans (le_of_eq ?_)
  simp only [← mul_sum, sum_ite_eq', mem_univ, if_true, mul_one, doubles]; simp

/-! ## The three odd roots -/
theorem five : full (root 4 2 5) = 388 ∧ cross (root 4 2 5) = 92 ∧ rows (root 4 2 5) = 244 ∧ shared (root 4 2 5) = 100 ∧
    squared (root 4 2 5) = 28 ∧ norms (root 4 2 5) = 76 ∧ ∀ a, row (root 4 2 5) a a = 7 ∧ inner (root 4 2 5) a a a a = 1 := by decide +kernel
theorem seven : full (root 6 3 7) = 1806 ∧ cross (root 6 3 7) = 270 ∧ rows (root 6 3 7) = 846 ∧ shared (root 6 3 7) = 306 ∧
    squared (root 6 3 7) = 66 ∧ norms (root 6 3 7) = 246 ∧ ∀ a, row (root 6 3 7) a a = 11 ∧ inner (root 6 3 7) a a a a = 1 := by decide +kernel
theorem eleven : full (root 10 2 11) = 12610 ∧ cross (root 10 2 11) = 1130 ∧ rows (root 10 2 11) = 3970 ∧ shared (root 10 2 11) = 1270 ∧
    squared (root 10 2 11) = 190 ∧ norms (root 10 2 11) = 1090 ∧ ∀ a, row (root 10 2 11) a a = 19 ∧ inner (root 10 2 11) a a a a = 1 := by
  decide +kernel

/-! ## The whole basis -/
theorem full_table : full table = 388 * (1806 * 12610 * 256 ^ 3) := by
  rw [table, full_mix, full_mix, full_mix, five.1, seven.1, eleven.1, full_shift]
theorem cross_table : cross table ≤ 92 * (270 * 1130 * (2 * 256 ^ 2)) := by
  rw [table, cross_mix, cross_mix, cross_mix, five.2.1, seven.2.1, eleven.2.1]; linarith [cross_shift]
theorem rows_table : rows table = 244 * (846 * 3970 * 256 ^ 3) := by
  rw [table, rows_mix, rows_mix, rows_mix, five.2.2.1, seven.2.2.1, eleven.2.2.1, rows_shift]
theorem shared_table : shared table = 100 * (306 * 1270 * 256 ^ 2) := by
  rw [table, shared_mix, shared_mix, shared_mix, five.2.2.2.1, seven.2.2.2.1, eleven.2.2.2.1, shared_shift]
theorem squared_table : squared table = 28 * (66 * 190 * 256 ^ 2) := by
  rw [table, squared_mix, squared_mix, squared_mix, five.2.2.2.2.1, seven.2.2.2.2.1, eleven.2.2.2.2.1, squared_shift]
theorem norms_table : norms table = 76 * (246 * 1090 * 256 ^ 2) := by
  rw [table, norms_mix, norms_mix, norms_mix, five.2.2.2.2.2.1, seven.2.2.2.2.2.1, eleven.2.2.2.2.2.1, norms_shift]
theorem row_table (a : Index) : row table a a = 374528 := by
  rw [table, row_mix, row_mix, row_mix, (five.2.2.2.2.2.2 _).1, (seven.2.2.2.2.2.2 _).1, (eleven.2.2.2.2.2.2 _).1, row_shift, if_pos rfl]; rfl
theorem unit_table (a : Index) : inner table a a a a = 1 := by
  rw [table, inner_mix, inner_mix, inner_mix, (five.2.2.2.2.2.2 _).2, (seven.2.2.2.2.2.2 _).2, (eleven.2.2.2.2.2.2 _).2, shift_pair,
    if_pos rfl]; rfl
theorem trace_inner (b c : Index) : ∑ a, inner table a a b c = 0 := by
  simp only [inner]
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [← sum_mul, show ∑ a, table a k a = 0 from trace_table k, zero_mul]
theorem inner_left (a b c e : Index) : inner table a b c e = inner table b a c e := sum_congr rfl fun k _ => by rw [table_symm a k b]
theorem inner_right (a b c e : Index) : inner table a b c e = inner table a b e c := sum_congr rfl fun k _ => by rw [table_symm c k e]
theorem inner_comm (a b c e : Index) : inner table a b c e = inner table c e a b := sum_congr rfl fun _ _ => mul_comm ..
theorem card_index : Fintype.card Index = 61440 := by simp [Index]
/-- The three pairings of four indices. -/
theorem pairings : ∑ a, ∑ b, ∑ c, ∑ e, (inner table a b c e + inner table a c b e + inner table a e b c) ^ 2 =
    3 * full table + 6 * cross table := by
  have s2 (F : Index → Index → Index → Index → ℤ) : ∑ a, ∑ b, ∑ c, ∑ e, F a c b e = ∑ a, ∑ b, ∑ c, ∑ e, F a b c e :=
    sum_congr rfl fun _ _ => sum_comm
  have s3 (F : Index → Index → Index → Index → ℤ) : ∑ a, ∑ b, ∑ c, ∑ e, F a b e c = ∑ a, ∑ b, ∑ c, ∑ e, F a b c e :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  have f2 : ∑ a, ∑ b, ∑ c, ∑ e, inner table a c b e ^ 2 = full table := s2 fun a b c e => inner table a b c e ^ 2
  have f3 : ∑ a, ∑ b, ∑ c, ∑ e, inner table a e b c ^ 2 = full table := (s3 fun a b c e => inner table a c b e ^ 2).trans f2
  have c3 : ∑ a, ∑ b, ∑ c, ∑ e, inner table a b c e * inner table a e b c = cross table := by
    rw [cross, ← s3 fun a b c e => inner table a b c e * inner table a c b e]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ => by rw [inner_right a b c e]
  have c4 : ∑ a, ∑ b, ∑ c, ∑ e, inner table a c b e * inner table a e b c = cross table := by
    rw [← c3, ← s2 fun a b c e => inner table a b c e * inner table a e b c]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ => by rw [inner_right a e c b]
  have e (x y z : ℤ) : (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y) + 2 * (x * z) + 2 * (y * z) := by ring
  simp only [e, sum_add_distrib, ← mul_sum, f2, f3, c3, c4]
  rw [← full, ← cross]; ring
end Graupel.Keygen.Whole.BitRate.Inner
