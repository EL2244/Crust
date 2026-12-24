import Graupel.Keygen.Whole.Proof.Laws.Spread
import Graupel.Keygen.Whole.Witness.BitsMoment
/-! # Key generation: the mean squared norm of the square of sk

The products of two basis elements are read from one table for each of the four roots. The squared norm of the square of sk
is a sum of squares of quadratic forms, whose traces vanish since X^256 = -1. -/
noncomputable section
namespace Graupel.Keygen.Whole.BitRate
open Classical Finset Function Common
open BasisProduct (root root_mul X_mul)
open Graupel.Proof.Rows (elt_bijective zeta5_prim)
open RingOk (X zeta7 zeta11)
open scoped ENNReal

/-! ## Tables of products -/
section
variable {R A B : Type} [CommRing R] [Fintype A] [Fintype B]
/-- M s c a is the coefficient of u c in the product of u s and u a. -/
def Table (u : A → R) (M : A → A → A → ℤ) : Prop := ∀ s a, u s * u a = ∑ c, M s c a • u c
def mix (M : A → A → A → ℤ) (N : B → B → B → ℤ) (s c a : A × B) : ℤ := M s.1 c.1 a.1 * N s.2 c.2 a.2
theorem Table.mix {u : A → R} {w : B → R} {M N} (h : Table u M) (h' : Table w N) :
    Table (fun x : A × B => u x.1 * w x.2) (mix M N) := fun s a => by
  show u s.1 * w s.2 * (u a.1 * w a.2) = _
  rw [mul_mul_mul_comm, h, h', sum_mul_sum, Fintype.sum_prod_type]
  simp only [smul_mul_smul_comm, BitRate.mix]
theorem Table.map {R' : Type} [CommRing R'] (φ : R →+* R') {u : A → R} {M} (h : Table u M) : Table (fun a => φ (u a)) M :=
  fun s a => by simp only [← map_mul, h s a, map_sum, map_zsmul]
theorem Table.square {u : A → R} {M} (h : Table u M) (v : A → ℤ) :
    (∑ a, v a • u a) ^ 2 = ∑ c, (∑ s, ∑ a, M s c a * (v s * v a)) • u c := by
  simp only [sq, sum_mul_sum, smul_mul_smul_comm, h _ _, smul_sum, sum_smul, smul_smul, mul_comm (M _ _ _)]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
theorem sum_mix (f : A → ℤ) (g : B → ℤ) : ∑ x : A × B, f x.1 * g x.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, sum_mul_sum]
/-- The sum of the squared norms of all products, that of all squares, and a coefficient of the sum of all squares. -/
def whole (M : A → A → A → ℤ) : ℤ := ∑ c, ∑ s, ∑ a, M s c a ^ 2
def diagonal (M : A → A → A → ℤ) : ℤ := ∑ c, ∑ s, M s c s ^ 2
def trace (M : A → A → A → ℤ) (c : A) : ℤ := ∑ s, M s c s
variable (M : A → A → A → ℤ) (N : B → B → B → ℤ)
theorem whole_mix : whole (mix M N) = whole M * whole N := by
  simp only [whole, mix, mul_pow, ← sum_mix]
theorem diagonal_mix : diagonal (mix M N) = diagonal M * diagonal N := by
  simp only [diagonal, mix, mul_pow, ← sum_mix]
theorem trace_mix (c : A × B) : trace (mix M N) c = trace M c.1 * trace N c.2 := by
  simp only [trace, mix, ← sum_mix]
end

/-! ## The table of the basis -/
/-- The coefficient of X^c in X^i X^a. -/
def shift (i c a : Fin 256) : ℤ := if a + i = c then (-1) ^ ((a.val + i.val) / 256) else 0
theorem shift_sq (i c a : Fin 256) : shift i c a ^ 2 = if a + i = c then 1 else 0 := by
  unfold shift
  split_ifs
  · rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rfl
theorem whole_shift : whole shift = 256 ^ 2 := by
  rw [whole, sum_comm, sum_congr rfl fun _ _ => sum_comm]
  simp [shift_sq]
theorem diagonal_shift : diagonal shift = 256 := by
  rw [diagonal, sum_comm]
  simp [shift_sq]
theorem trace_shift : ∀ c, trace shift c = 0 := by decide +kernel
theorem whole_roots : whole (root 4 2 5) = 28 ∧ whole (root 6 3 7) = 66 ∧ whole (root 10 2 11) = 190 := by decide +kernel
theorem diagonal_roots : diagonal (root 4 2 5) = 4 ∧ diagonal (root 6 3 7) = 6 ∧ diagonal (root 10 2 11) = 10 := by decide +kernel
abbrev Index := Fin 4 × (Fin 6 × Fin 10) × Fin 256
def table : Index → Index → Index → ℤ := mix (root 4 2 5) (mix (mix (root 6 3 7) (root 10 2 11)) shift)
def basis (x : Index) : RingSk :=
  RingSk.zeta5 ^ 2 ^ x.1.val * RingSk.ofOk (zeta7 ^ 3 ^ x.2.1.1.val * zeta11 ^ 2 ^ x.2.1.2.val * X ^ x.2.2.val)
theorem table_basis : Table basis table :=
  Table.mix (u := fun a : Fin 4 => RingSk.zeta5 ^ 2 ^ a.val) (root_mul zeta5_prim (by norm_num) (by decide) (by decide))
    (Table.map RingSk.ofOk (Table.mix (w := fun i : Fin 256 => X ^ i.val) (Table.mix (u := fun a : Fin 6 => zeta7 ^ 3 ^ a.val)
      (w := fun b : Fin 10 => zeta11 ^ 2 ^ b.val) (root_mul RingOk.zeta7_prim (by norm_num) (by decide) (by decide))
      (root_mul RingOk.zeta11_prim (by norm_num) (by decide) (by decide))) X_mul))
theorem table_symm (s c a : Index) : table s c a = table a c s := by
  simp only [table, mix, root, shift, add_comm]
theorem trace_table (c : Index) : trace table c = 0 := by
  rw [table, trace_mix, trace_mix, trace_shift, mul_zero, mul_zero]
theorem whole_table : whole table = 28 * (66 * 190 * 256 ^ 2) := by
  rw [table, whole_mix, whole_mix, whole_mix, whole_shift, whole_roots.1, whole_roots.2.1, whole_roots.2.2]
theorem diagonal_table : diagonal table = 4 * (6 * 10 * 256) := by
  rw [table, diagonal_mix, diagonal_mix, diagonal_mix, diagonal_shift, diagonal_roots.1, diagonal_roots.2.1, diagonal_roots.2.2]
attribute [local irreducible] table basis RingSk.element RingOk.place

/-! ## The square -/
/-- The parts, read on the four indices. -/
def entries (v : Parts) (x : Index) : ℤ := v x.1 (RingOk.place x.2)
theorem sum_entries {M : Type} [AddCommMonoid M] (f : Fin 4 → Fin 15360 → M) :
    ∑ a, ∑ k, f a k = ∑ x : Index, f x.1 (RingOk.place x.2) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (RingOk.place.sum_comp _).symm
theorem element_eq (v : Parts) : RingSk.element v = ∑ x, entries v x • basis x := by
  simp only [Proof.Rows.elt_parts, RingOk.element, map_sum, map_zsmul, mul_sum, mul_smul_comm]
  rw [sum_entries]
  refine sum_congr rfl fun x _ => ?_
  rw [RingOk.basis_place x.2.1.1 x.2.1.2 x.2.2, basis, mul_rotate (X ^ _), entries]
theorem entries_square (v : Parts) (c : Index) : entries (invFun RingSk.element (RingSk.element v ^ 2)) c =
    ∑ s, ∑ a, table s c a * (entries v s * entries v a) := by
  have : RingSk.element v ^ 2 =
      RingSk.element fun b k => ∑ s, ∑ a, table s (b, RingOk.place.symm k) a * (entries v s * entries v a) := by
    rw [element_eq v, table_basis.square, element_eq]
    simp only [entries, Equiv.symm_apply_apply]
  rw [this, leftInverse_invFun elt_bijective.1]
  simp only [entries, Equiv.symm_apply_apply]
/-- The squared norm of the square. -/
def normValue (v : Parts) : ℤ := ∑ a, ∑ k, invFun RingSk.element (RingSk.element v ^ 2) a k ^ 2
def put (x : Index) (z : ℤ) (v : Parts) : Parts := update v x.1 (update (v x.1) (RingOk.place x.2) z)
theorem entries_put (x : Index) (z : ℤ) (v : Parts) : entries (put x z v) = update (entries v) x z := by
  funext y
  by_cases one : y.1 = x.1
  · by_cases two : y.2 = x.2
    · rw [Prod.ext one two, update_self, entries, put, update_self, update_self]
    · rw [update_of_ne fun e => two (congrArg _ e), entries, entries, put, one, update_self,
        update_of_ne (RingOk.place.injective.ne two)]
  · rw [update_of_ne fun e => one (congrArg _ e), entries, entries, put, update_of_ne one]
theorem redraw (p : PMF ℤ) (x : Index) (g : Parts → ℝ≥0∞) :
    mean (partsOf p) g = mean p fun z => mean (partsOf p) fun v => g (put x z v) := by
  have inner (h : Coefficients → ℝ≥0∞) : mean (coefficientsOf p) h =
      mean p fun z => mean (coefficientsOf p) fun w => h (update w (RingOk.place x.2) z) := mean_each_update ..
  have outer (h : Parts → ℝ≥0∞) : mean (partsOf p) h =
      mean (coefficientsOf p) fun w => mean (partsOf p) fun v => h (update v x.1 w) := mean_each_update ..
  rw [outer, inner]
  refine congrArg _ (funext fun z => ?_)
  rw [outer fun v => g (put x z v)]
  simp only [put, update_self, update_idem]
theorem mean_norm : mean (partsOf sparseTernary) (fun v => .ofReal (normValue v)) = .ofReal 179776560 := by
  have one (c : Index) := mean_quadratic entries_put (redraw sparseTernary) (T := fun s a => table s c a)
    (fun s a => by rw [table_symm]) univ 0 0
  have e (v : Parts) : ENNReal.ofReal (normValue v) =
      ∑ c : Index, .ofReal ((∑ s, ∑ a, (table s c a : ℝ) * (entries v s * entries v a)) ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, normValue, sum_entries]
    simp only [← Int.cast_mul, ← Int.cast_sum, ← Int.cast_pow, ← entries_square]
    rfl
  have zero (c : Index) : ∑ s, (table s c s : ℝ) = 0 := by exact_mod_cast trace_table c
  have all : ∑ c, ∑ s, ∑ a, (table s c a : ℝ) ^ 2 = 28 * (66 * 190 * 256 ^ 2) := by exact_mod_cast whole_table
  have same : ∑ c, ∑ s, (table s c s : ℝ) ^ 2 = 4 * (6 * 10 * 256) := by exact_mod_cast diagonal_table
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, zero, zero_div, zero_pow two_ne_zero] at one
  simp only [e, mean_sum, one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => add_nonneg (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by norm_num)) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)), sum_add_distrib, ← sum_div, ← mul_sum, all, same]
  norm_num
/-- Markov's inequality. -/
theorem norm_fails : mean (partsOf sparseTernary) (fun v => ind (15000 ^ 2 < normValue v)) ≤ 4 / 5 := by
  have m := markov (partsOf sparseTernary) (fun v => .ofReal (normValue v)) (.ofReal (15000 ^ 2))
  rw [mean_norm] at m
  have cast {x : ℤ} (h : 15000 ^ 2 < x) : (15000 : ℝ) ^ 2 ≤ x := by exact_mod_cast h.le
  refine (mean_ind_mono _ fun v _ h => ENNReal.ofReal_le_ofReal (cast h)).trans ?_
  refine (ENNReal.mul_le_mul_iff_right (a := .ofReal (15000 ^ 2)) (by positivity) ENNReal.ofReal_ne_top).1 (m.trans ?_)
  rw [show (4 / 5 : ℝ≥0∞) = .ofReal (4 / 5) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Graupel.Keygen.Whole.BitRate
