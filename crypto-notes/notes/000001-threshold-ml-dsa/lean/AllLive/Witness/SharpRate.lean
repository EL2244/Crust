import AllLive.Witness.SharpCells
import AllLive.Witness.SharpData
/-! # The pass rate of the stock row for 3 of 5, to many places -/
namespace AllLive.Witness
open Finset MomentMatching
set_option exponentiation.threshold 500

/-- The unit of the fixed-point numbers. -/
def unit : ℕ := 2 ^ 400
def masses : List ℕ := massTab unit (1 / 800) 60 200
def dot : List ℕ → List ℕ → ℕ
  | a :: l, b :: l' => force (dot l l') fun s => a * b + s
  | _, _ => 0
theorem dot_eq (l l' : List ℕ) (n : ℕ) (h : l'.length ≤ n) : dot l l' = ∑ i ∈ range n, l.getD i 0 * l'.getD i 0 := by
  induction l' generalizing l n with
  | nil => cases l <;> simp [dot]
  | cons b l' ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    cases l with
    | nil => simp [dot]
    | cons a l => rw [dot, force_eq, ih l n (by simpa using h), sum_range_succ']; simp [add_comm]
/-- The entries against the masses of the cells, and the sum of the masses. -/
def rateA : ℕ := dot (stock3of5Table.drop 201) masses + dot (stock3of5Table.take 201).reverse masses
def rateZ : ℕ := dot (List.replicate 200 1) masses
/-- An upper bound on `√(2π) · 20 · unit`. Below, `rateR` is the width of the enclosure of `√(2π) p`, in units of `1 / (20 · 2^63 · unit)`. -/
def rootHi : ℕ := 250662827463100050243 * 20 * unit / 10 ^ 20 + 1
def rateR : ℕ := (rootHi - 2 * rateZ) * 2 ^ 63
def scale0 : ℕ := 20 * 2 ^ 63 * unit
theorem rate_small : 2 * rateZ ≤ rootHi := by decide +kernel
theorem rate_lo : 621112144 * 250662827464 * scale0 ≤ rateA * 10 ^ 20 := by decide +kernel
theorem rate_hi : (rateA + rateR) * 10 ^ 20 ≤ 621112146 * 250662827463 * scale0 := by decide +kernel
theorem root_le (u : ℕ) : √(2 * Real.pi) * (20 * u) ≤ ((250662827463100050243 * 20 * u / 10 ^ 20 + 1 : ℕ) : ℝ) := by
  have := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_div_mul_add (a := 250662827463100050243 * 20 * u) (b := 10 ^ 20) (by positivity))
  have s := mul_le_mul_of_nonneg_right sqrt_two_pi.2 (show (0 : ℝ) ≤ 20 * u by positivity)
  push_cast at this ⊢; linarith
theorem getD_back (l : List ℕ) (h : l.length = 402) {i : ℕ} (hi : i < 200) : (l.take 201).reverse.getD i 0 = l.getD (200 - i) 0 := by
  have n : (l.take 201).length = 201 := by rw [List.length_take, h]; rfl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), n, List.getElem?_take_of_lt (by omega)]
theorem dot_ones (l : List ℕ) (n : ℕ) (h : l.length ≤ n) : dot (List.replicate n 1) l = ∑ i ∈ range n, l.getD i 0 := by
  rw [dot_eq _ _ n h]; exact sum_congr rfl fun i hi => by rw [List.getD_replicate _ (mem_range.1 hi), one_mul]
attribute [local irreducible] unit masses rateA rateZ rateR rootHi scale0 stock3of5Table
theorem entry_eq (n : ℕ) : entry stock3of5 n = (stock3of5Table.getD n 0 : ℕ) / 2 ^ 63 := by
  refine min_eq_right ((div_le_one (by positivity)).2 ?_)
  have h : ∀ x ∈ stock3of5Table, x ≤ 2 ^ 63 := by decide +kernel
  have : stock3of5Table.getD n 0 ≤ 2 ^ 63 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : stock3of5Table[n]? with
    | none => exact Nat.zero_le _
    | some x => exact h x (List.mem_of_getElem? e)
  exact_mod_cast this
theorem unit_pos : 0 < unit := by unfold unit; positivity
theorem sum_Ico_sym (f : ℤ → ℝ) (n : ℕ) : ∑ k ∈ Ico (-(n : ℤ)) n, f k = ∑ i ∈ range n, (f i + f (-i - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, show Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) = insert (n : ℤ) (insert (-(n : ℤ) - 1) (Ico (-(n : ℤ)) n)) by
      ext x; simp only [mem_insert, mem_Ico]; omega, sum_insert (by simp only [mem_insert, mem_Ico]; omega), sum_insert (by simp only [mem_Ico]; omega)]
    ring
noncomputable def massAt (k : ℤ) : ℝ := 1 / 20 / √(2 * Real.pi) * (masses.getD (if 0 ≤ k then k else -k - 1).toNat 0 / unit)
theorem massAt_le (k : ℤ) (hk : k ∈ Ico (-((200 : ℕ) : ℤ)) (200 : ℕ)) : massAt k ≤ cellMass (1 / 20) k := by
  have le (k : ℕ) (hk : k < 200) : 1 / 20 / √(2 * Real.pi) * ((masses.getD k 0 : ℝ) / unit) ≤ cellMass (1 / 20) k := by
    unfold masses; exact massTab_le_cell unit_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  have hk := mem_Ico.1 hk
  unfold massAt; split_ifs with c
  · have := le k.toNat (by omega); rwa [Int.toNat_of_nonneg c] at this
  · have := le (-k - 1).toNat (by omega); rwa [Int.toNat_of_nonneg (by omega), cellMass_neg (by norm_num)] at this
theorem massAt_pos (i : ℕ) : massAt i = 1 / 20 / √(2 * Real.pi) * (masses.getD i 0 / unit) := by simp [massAt]
theorem massAt_neg (i : ℕ) : massAt (-i - 1) = 1 / 20 / √(2 * Real.pi) * (masses.getD i 0 / unit) := by
  unfold massAt; rw [if_neg (by omega), show (-(-(i : ℤ) - 1) - 1).toNat = i by omega]
theorem masses_length : masses.length ≤ 200 := by unfold masses; exact (massTab_length ..).le
theorem table_length : stock3of5Table.length = 402 := by decide +kernel
theorem sumA : ∑ k ∈ Ico (-((200 : ℕ) : ℤ)) (200 : ℕ), ext stock3of5 (200 + k + 1) * massAt k =
    rateA / (√(2 * Real.pi) * (20 * 2 ^ 63 * unit)) := by
  have U : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  rw [sum_Ico_sym, rateA, dot_eq _ _ 200 masses_length, dot_eq _ _ 200 masses_length, ← sum_add_distrib, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have m : stock3of5.m = 20 := rfl
  have a : min (200 + (i : ℤ) + 1).toNat (20 * stock3of5.m + 1) = 201 + i := by omega
  have b : min (200 + (-(i : ℤ) - 1) + 1).toNat (20 * stock3of5.m + 1) = 200 - i := by omega
  have a' : (stock3of5Table.drop 201).getD i 0 = stock3of5Table.getD (201 + i) 0 := by simp [List.getD_eq_getElem?_getD]
  rw [massAt_pos, massAt_neg, ext, ext, a, b, entry_eq, entry_eq, a', getD_back _ table_length hi]; push_cast; field_simp
theorem sumZ : ∑ k ∈ Ico (-((200 : ℕ) : ℤ)) (200 : ℕ), massAt k = 2 * rateZ / (√(2 * Real.pi) * (20 * unit)) := by
  have U : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  rw [sum_Ico_sym, rateZ, dot_ones _ 200 masses_length, Nat.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [massAt_pos, massAt_neg]; field_simp; ring
theorem encl_of_sums {q p A Z H u : ℝ} (q0 : 0 < q) (u0 : 0 < u) (h1 : A / (q * (20 * 2 ^ 63 * u)) ≤ p)
    (h2 : p ≤ A / (q * (20 * 2 ^ 63 * u)) + (1 - 2 * Z / (q * (20 * u)))) (up : q * (20 * u) ≤ H) :
    A ≤ q * p * (20 * 2 ^ 63 * u) ∧ q * p * (20 * 2 ^ 63 * u) ≤ A + (H - 2 * Z) * 2 ^ 63 := by
  rw [div_le_iff₀ (by positivity)] at h1
  refine ⟨by linarith, ?_⟩
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ q * (20 * 2 ^ 63 * u) by positivity)
  rw [add_mul, div_mul_cancel₀ _ (by positivity), sub_mul, show 2 * Z / (q * (20 * u)) * (q * (20 * 2 ^ 63 * u)) = 2 * Z * 2 ^ 63 by
    field_simp] at h3
  nlinarith
theorem cast_width (H Z : ℕ) (h : 2 * Z ≤ H) : (((H - 2 * Z) * 2 ^ 63 : ℕ) : ℝ) = (H - 2 * Z) * 2 ^ 63 := by
  rw [Nat.cast_mul, Nat.cast_sub h]; push_cast; ring
theorem rate_encl : (rateA : ℝ) ≤ √(2 * Real.pi) * stock3of5.p * (20 * 2 ^ 63 * unit) ∧
    √(2 * Real.pi) * stock3of5.p * (20 * 2 ^ 63 * unit) ≤ rateA + rateR := by
  have m : (stock3of5.m : ℝ) = 20 := by norm_num [stock3of5]
  have := smooth_encl (r := stock3of5) (show 0 < 20 by norm_num) one_pos 200 _ massAt fun k hk => by
    rw [m, mul_one]; exact massAt_le k hk
  have e0 : smoothM stock3of5 1 ((200 : ℤ) / (stock3of5.m : ℝ) - 10) = stock3of5.p := by
    simp only [smoothM, m, Row.p, pr]; norm_num
  rw [e0, sumA, sumZ] at this
  have up : √(2 * Real.pi) * (20 * unit) ≤ (rootHi : ℝ) := by unfold rootHi; exact root_le unit
  have e : (rateR : ℝ) = (rootHi - 2 * rateZ) * 2 ^ 63 := by
    unfold rateR; exact cast_width _ _ rate_small
  rw [e]; exact encl_of_sums (by positivity) (by exact_mod_cast unit_pos) this.1 this.2 up
theorem scale0_cast : (scale0 : ℝ) = 20 * 2 ^ 63 * unit := by unfold scale0; push_cast; ring
theorem rateNear : RateNear := by
  have u0 : (0 : ℝ) < scale0 := by rw [scale0_cast]; have : (0 : ℝ) < unit := by exact_mod_cast unit_pos
                                   positivity
  obtain ⟨a, b⟩ := rate_encl; obtain ⟨c, d⟩ := sqrt_two_pi
  rw [← scale0_cast] at a b
  have h1 := (Nat.cast_le (α := ℝ)).2 rate_lo; have h2 := (Nat.cast_le (α := ℝ)).2 rate_hi
  push_cast at h1 h2
  have p : 0 ≤ stock3of5.p * scale0 := mul_nonneg (by linarith [plain0.half]) u0.le
  constructor
  · by_contra n; nlinarith [mul_pos u0 (sub_pos.2 (not_le.1 n))]
  · by_contra n; nlinarith [mul_pos u0 (sub_pos.2 (not_le.1 n))]
end AllLive.Witness
