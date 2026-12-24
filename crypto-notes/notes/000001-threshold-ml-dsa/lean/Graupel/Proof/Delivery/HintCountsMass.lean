import Graupel.Proof.Delivery.HintCountsPack
import Graupel.Proof.Delivery.HintPlan
/-! # The law of a sum of independent values, from below and with a bound on the error

The chances that n independent values add up to 0, 1, ..., L - 1 are held as digits of 129 bits, in units of 2 ^ -64. Each
digit lies below its chance, and the gaps add up to a known error at most. -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Polynomial
open scoped BigOperators
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℕ) {L m n N N' ε ε' x y : ℕ}

/-- The chance that n independent values of f add up to j. -/
def mass (n j : ℕ) : ℝ := 𝔼 d : Fin n → Ω, ind (∑ i, f (d i) = j)
theorem ind_mem (p : Prop) : 0 ≤ ind p ∧ ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
omit [Nonempty Ω] in
theorem mass_nonneg (n j : ℕ) : 0 ≤ mass f n j := expect_nonneg fun _ _ => (ind_mem _).1
omit [Nonempty Ω] in
theorem mass_eq (n j : ℕ) : mass f n j = ((∑ ω, (X : ℝ[X]) ^ f ω) ^ n).coeff j / Fintype.card Ω ^ n := by
  rw [mass, Fintype.expect_eq_sum_div_card, Fintype.sum_pow, finset_sum_coeff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 1
  exact sum_congr (by convert rfl) fun d _ => by rw [prod_pow_eq_pow_sum, coeff_X_pow, ind]; simp only [eq_comm]
omit [Nonempty Ω] in
theorem mass_add (m n j : ℕ) : mass f (m + n) j = conv (mass f m) (mass f n) j := by
  simp only [mass_eq, conv, pow_add, coeff_mul, div_mul_div_comm, ← sum_div]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k => ((∑ ω, (X : ℝ[X]) ^ f ω) ^ m).coeff i *
    ((∑ ω, (X : ℝ[X]) ^ f ω) ^ n).coeff k]
omit [Nonempty Ω] in
theorem expect_le_mul (n x : ℕ) (g : ℕ → ℝ) : 𝔼 d : Fin n → Ω, ind (∑ i, f (d i) ≤ x) * g (∑ i, f (d i)) =
    ∑ j ∈ range (x + 1), mass f n j * g j := by
  simp only [mass, expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun d _ => ?_
  generalize ∑ i, f (d i) = s
  simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_iff]
omit [Nonempty Ω] in
theorem cdf_eq (n x : ℕ) : cdf f n x = ∑ j ∈ range (x + 1), mass f n j := by
  simpa only [mul_one, cdf] using expect_le_mul f n x fun _ => 1
theorem sum_mass_le (n L : ℕ) : ∑ j ∈ range L, mass f n j ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ L)) fun j _ _ => mass_nonneg f n j).trans ?_
  rw [← cdf_eq]
  exact expect_le univ_nonempty fun _ _ => (ind_mem _).2
theorem mass_le (n j : ℕ) : mass f n j ≤ 1 :=
  (single_le_sum (fun i _ => mass_nonneg f n i) (self_mem_range_succ j)).trans (sum_mass_le f n _)
omit [Nonempty Ω] in
theorem cdf_mono (n : ℕ) (h : y ≤ x) : cdf f n y ≤ cdf f n x := by
  rw [cdf_eq, cdf_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => mass_nonneg f n j

/-- The digits of N lie below the chances for n values, and the gaps add up to at most ε. -/
def Holds (L n N ε : ℕ) : Prop := ∃ d : ℕ → ℕ, N = pack (2 ^ 129) L d ∧ (∀ j < L, (d j : ℝ) ≤ 2 ^ 64 * mass f n j) ∧
  ∑ j ∈ range L, (2 ^ 64 * mass f n j - d j) ≤ (ε : ℝ)
def full (L : ℕ) : ℕ := (2 ^ 129) ^ L - 1
def mask (L : ℕ) : ℕ := (2 ^ 65 - 1) * (full L / (2 ^ 129 - 1))
/-- The product, cut to L digits, with each digit divided by 2 ^ 64. -/
def times (L N N' : ℕ) : ℕ := (((N * N') &&& full L) >>> 64) &&& mask L
variable {f}
/-- The product of two numbers holds the law of a sum of two independent parts. -/
theorem Holds.mixed {Ω' Ω'' : Type} [Fintype Ω'] [Nonempty Ω'] [Fintype Ω''] [Nonempty Ω''] {f' : Ω' → ℕ} {g : Ω'' → ℕ} {r : ℕ}
    (h : Holds f L m N ε) (h' : Holds f' L n N' ε') (law : ∀ j, mass g r j = conv (mass f m) (mass f' n) j) :
    Holds g L r (Hint.times L N N') (ε + ε' + L) := by
  obtain ⟨d, rfl, lo, gap⟩ := h
  obtain ⟨e, rfl, lo', gap'⟩ := h'
  have cast (j : ℕ) : ((conv d e j : ℕ) : ℝ) = ∑ i ∈ range (j + 1), (d i : ℝ) * e (j - i) := by simp [conv]
  have scaled (j : ℕ) : 2 ^ 128 * mass g r j =
      ∑ i ∈ range (j + 1), (2 ^ 64 * mass f m i) * (2 ^ 64 * mass f' n (j - i)) := by
    rw [law, conv, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have below (j : ℕ) (hj : j < L) : ((conv d e j : ℕ) : ℝ) ≤ 2 ^ 128 * mass g r j := by
    rw [cast, scaled]
    refine sum_le_sum fun i hi => mul_le_mul (lo i ?_) (lo' _ (by omega)) (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (mass_nonneg f m i))
    have := mem_range.1 hi
    omega
  have small (j : ℕ) (hj : j < L) : conv d e j < 2 ^ 129 := by
    have := (below j hj).trans (mul_le_mul_of_nonneg_left (mass_le g _ j) (by norm_num))
    exact_mod_cast this.trans_lt (by norm_num : (2 : ℝ) ^ 128 * 1 < 2 ^ 129)
  refine ⟨fun j => conv d e j / 2 ^ 64, ?_, fun j hj => ?_, ?_⟩
  · rw [Hint.times, mask, full, land_pow, pack_mul small, pack_const (by norm_num)]
    exact pack_shift (B := 129) (s := 64) (by norm_num) small
  · refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [below j hj]
  · have floor (j : ℕ) : 2 ^ 64 * mass g r j - ((conv d e j / 2 ^ 64 : ℕ) : ℝ) ≤
        (2 ^ 128 * mass g r j - (conv d e j : ℕ)) / 2 ^ 64 + 1 := by
      have : ((conv d e j : ℕ) : ℝ) < ((conv d e j / 2 ^ 64 : ℕ) + 1) * 2 ^ 64 := by
        exact_mod_cast (by omega : conv d e j < (conv d e j / 2 ^ 64 + 1) * 2 ^ 64)
      linarith
    refine (sum_le_sum fun j _ => floor j).trans ?_
    rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_add]
    refine add_le_add ?_ le_rfl
    rw [div_le_iff₀ (by positivity)]
    simp only [scaled, cast, ← sum_sub_distrib]
    rw [sum_conv fun i k => 2 ^ 64 * mass f m i * (2 ^ 64 * mass f' n k) - (d i : ℝ) * e k]
    have A (i : ℕ) : 0 ≤ 2 ^ 64 * mass f m i := mul_nonneg (by norm_num) (mass_nonneg f m i)
    have A' (i : ℕ) : 0 ≤ 2 ^ 64 * mass f' n i := mul_nonneg (by norm_num) (mass_nonneg f' n i)
    calc _ ≤ ∑ i ∈ range L, ∑ k ∈ range L, ((2 ^ 64 * mass f m i - d i) * (2 ^ 64 * mass f' n k) +
            2 ^ 64 * mass f m i * (2 ^ 64 * mass f' n k - e k)) := by
          refine sum_le_sum fun i hi => ?_
          have a := lo i (mem_range.1 hi)
          refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le L i))
            fun k hk _ => add_nonneg (mul_nonneg (by linarith) (A' k)) (mul_nonneg (A i) (by linarith [lo' k (mem_range.1 hk)])))
          have b := lo' k (by have := mem_range.1 hk; omega)
          nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
      _ = (∑ i ∈ range L, (2 ^ 64 * mass f m i - d i)) * (2 ^ 64 * ∑ k ∈ range L, mass f' n k) +
            (2 ^ 64 * ∑ i ∈ range L, mass f m i) * ∑ k ∈ range L, (2 ^ 64 * mass f' n k - e k) := by
          rw [mul_sum (range L) (mass f' n), mul_sum (range L) (mass f m), sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => sum_add_distrib
      _ ≤ ε * (2 ^ 64 * 1) + 2 ^ 64 * 1 * ε' := by
          have s := sum_mass_le f m L
          have s' := sum_mass_le f' n L
          have p : 0 ≤ ∑ k ∈ range L, mass f' n k := sum_nonneg fun k _ => mass_nonneg f' n k
          have p' : 0 ≤ ∑ k ∈ range L, (2 ^ 64 * mass f' n k - e k) := sum_nonneg fun k hk => sub_nonneg.2 (lo' k (mem_range.1 hk))
          gcongr
      _ = _ := by ring
theorem Holds.times (h : Holds f L m N ε) (h' : Holds f L n N' ε') : Holds f L (m + n) (Hint.times L N N') (ε + ε' + L) :=
  h.mixed h' (mass_add f m n)

theorem holds_one {c : ℕ} (h : ∀ ω, f ω < L) (hc : c * Fintype.card Ω = 2 ^ 64) :
    Holds f L 1 (∑ ω, c * (2 ^ 129) ^ f ω) 0 := by
  have card : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have exact (j : ℕ) : ((c * #{ω | f ω = j} : ℕ) : ℝ) = 2 ^ 64 * mass f 1 j := by
    have : (2 : ℝ) ^ 64 = c * Fintype.card Ω := by exact_mod_cast hc.symm
    rw [mass_eq, pow_one, pow_one, finset_sum_coeff, this]
    simp only [coeff_X_pow, eq_comm (a := j), sum_boole]
    push_cast
    field_simp
  refine ⟨fun j => c * #{ω | f ω = j}, ?_, fun j _ => (exact j).le, by simp only [exact, sub_self, sum_const_zero]; simp⟩
  rw [pack, ← sum_fiberwise_of_maps_to (t := range L) (g := f) fun ω _ => mem_range.2 (h ω)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2], sum_const, smul_eq_mul]
  ring

/-- Squares the number for each bit, and multiplies by the first number N₀ where the bit is set. -/
def run (L N₀ : ℕ) : List Bool → ℕ → ℕ
  | [], N => N
  | b :: l, N => run L N₀ l (if b then times L (times L N N) N₀ else times L N N)
def count : List Bool → ℕ → ℕ
  | [], n => n
  | b :: l, n => count l (if b then n + n + 1 else n + n)
def slack (L : ℕ) : List Bool → ℕ → ℕ
  | [], ε => ε
  | b :: l, ε => slack L l (if b then ε + ε + L + 0 + L else ε + ε + L)
theorem Holds.run {N₀ : ℕ} (h₀ : Holds f L 1 N₀ 0) (l : List Bool) (h : Holds f L n N ε) :
    Holds f L (count l n) (Hint.run L N₀ l N) (slack L l ε) := by
  induction l generalizing n N ε with
  | nil => exact h
  | cons b l ih => cases b; exacts [ih (h.times h), ih ((h.times h).times h₀)]

/-- The sum of the first x digits. -/
def total (N x : ℕ) : ℕ := (N &&& full x) % (2 ^ 129 - 1)
theorem Holds.total (h : Holds f L n N ε) (hx : x ≤ L) (hy : y ≤ x) :
    (Hint.total N x : ℝ) ≤ 2 ^ 64 * ∑ j ∈ range x, mass f n j ∧ Hint.total N y ≤ Hint.total N x ∧
      2 ^ 64 * ∑ j ∈ Ico y x, mass f n j ≤ (Hint.total N x - Hint.total N y : ℕ) + ε := by
  obtain ⟨d, rfl, lo, gap⟩ := h
  have below (x : ℕ) (hx : x ≤ L) : ((∑ j ∈ range x, d j : ℕ) : ℝ) ≤ 2 ^ 64 * ∑ j ∈ range x, mass f n j := by
    rw [mul_sum, Nat.cast_sum]
    exact sum_le_sum fun j hj => lo j (by have := mem_range.1 hj; omega)
  have value (x : ℕ) (hx : x ≤ L) : Hint.total (pack (2 ^ 129) L d) x = ∑ j ∈ range x, d j := by
    have small (j : ℕ) (hj : j < L) : d j < 2 ^ 129 := by
      have := (lo j hj).trans (mul_le_mul_of_nonneg_left (mass_le f _ j) (by norm_num))
      exact_mod_cast this.trans_lt (by norm_num : (2 : ℝ) ^ 64 * 1 < 2 ^ 129)
    rw [Hint.total, full, land_pow, pack_cut hx small, pack_sum (by norm_num)]
    have := (below x hx).trans (mul_le_mul_of_nonneg_left (sum_mass_le f n x) (by norm_num))
    have : ∑ j ∈ range x, d j ≤ 2 ^ 64 * 1 := by exact_mod_cast this
    exact this.trans_lt (by norm_num)
  rw [value x hx, value y (hy.trans hx), ← sum_range_add_sum_Ico d hy, Nat.add_sub_cancel_left]
  refine ⟨by rw [sum_range_add_sum_Ico d hy]; exact below x hx, Nat.le_add_right _ _, ?_⟩
  have : ∑ j ∈ Ico y x, (2 ^ 64 * mass f n j - d j) ≤ (ε : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (by have := mem_Ico.1 hj; omega))
      fun j hj _ => sub_nonneg.2 (lo j (mem_range.1 hj))).trans gap
  rw [sum_sub_distrib, ← mul_sum] at this
  push_cast
  linarith
theorem Holds.cdf_le (h : Holds f L n N ε) (hx : x < L) : 2 ^ 64 * cdf f n x ≤ (Hint.total N (x + 1) + ε : ℕ) := by
  have := (h.total (y := 0) hx (Nat.zero_le _)).2.2
  rw [cdf_eq, range_eq_Ico]
  exact this.trans (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le _ _) _)
theorem Holds.le_cdf (h : Holds f L n N ε) (hx : x < L) : (Hint.total N (x + 1) : ℝ) ≤ 2 ^ 64 * cdf f n x := by
  rw [cdf_eq]; exact (h.total hx le_rfl).1
end Graupel.Luck.Hint
