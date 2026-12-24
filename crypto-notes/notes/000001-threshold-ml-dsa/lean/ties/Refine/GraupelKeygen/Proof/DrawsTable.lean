import Graupel.Proof.Literals.Table
/-! # The table of a row's error

The list holds the 60 entries of the table for the discrete Gaussian of variance 25.92. The proof is that of
Graupel.Literals.Table, with q = exp(-25/1296). -/
namespace Refine.GraupelKeygen.ErrorTable
open Finset Graupel
open Graupel.Literals.Table (unit down up run Below Above unit_pos down_below up_above run_length run_holds gap sum_getD c_step)

def table : List Nat := [
  0x75f84f7e13e28a8466513d7e4328647b, 0x624b0b574f13ab905dac193665c09104, 0x4fb903177a60adb7fb547570e0481375,
  0x3edc1730c797e2073fa544659f05d8b7, 0x302071aa447b17e5e1c09e9a92b00212, 0x23bde8889d341c3613925b59b23a666d,
  0x19b98c33a97b421ce2279a50261f9c1f, 0x11edf6432b9145c44d6975a00b38016b, 0x0c17c50dd5df140cbb362152db78bf8d,
  0x07e355f937377b54e77f4de286b1e46c, 0x04f9355199b9f651fd11cc2197206aaa, 0x03079ac55d96cb7c5305e656b5bd1008,
  0x01c84df7ad0b266070a5281da04124df, 0x01032bf2c737bd0f0a28b0452aa02482, 0x008e11daebcb95b13c1bedf9feb1b015,
  0x004b240d4d10e95fd61e64eb7b904dad, 0x002655f01d544444ef83afa5bcb135be, 0x0012dcadbfa357d7ee8e247fb2431b0a,
  0x0008f2cb2b8923f6e35bea01f4abc969, 0x000417b54e8ab82f0b3928be1b327dc3, 0x0001cddfb9fbf2ebd3c38821caba5f64,
  0x0000c43be47caf0e2bf3adbe2108a1fe, 0x000050574e760e29de935cdb5d51928b, 0x00001fb169fdde88a91507ae63e29cd3,
  0x00000c0b870c5379245b4cfacd9a35c8, 0x00000468ef8ca854539a1da642fbf0a8, 0x0000018e22a695c8bf5156e60ec6890f,
  0x000000873ceb25cd52cd3e9e6bd7b2ad, 0x0000002c3e242a05a62da912c34c2ad1, 0x0000000df0648dde7703da0f841185a2,
  0x000000043aa446701d4c6123a93afa18, 0x000000013c4bece8ea8634fc57400746, 0x0000000058fa3b3bb6bdc1d62ee528a2,
  0x000000001819a8afdd0ac1a38bd067a7, 0x000000000648f023082cd733fa59a555, 0x000000000193f57fbc78f66654175f45,
  0x000000000061a47d452abda3c087d085, 0x000000000016b89bcd841764a81a9fe8, 0x00000000000516f980580999e2fe7552,
  0x00000000000118f915970a2390e4e53a, 0x0000000000003a52d2813d23dc9a29cd, 0x0000000000000ba756671a721f9174b4,
  0x000000000000023dc947dd55f340c36d, 0x000000000000006a3901d3c06baf8b91, 0x0000000000000012ed74c584b93cadcf,
  0x00000000000000033f064c5b6ab303d6, 0x0000000000000000892dc3ae4c4ad817, 0x000000000000000015cb620d5a90448e,
  0x000000000000000003552612dd4e67f9, 0x0000000000000000007d8e390a8ce79b, 0x00000000000000000011c8897b10275b,
  0x000000000000000000026c9235bb900a, 0x00000000000000000000516949db1398, 0x000000000000000000000a4747fb5ea1,
  0x00000000000000000000013fb5636193, 0x000000000000000000000025621d568e, 0x00000000000000000000000434cee6f1,
  0x000000000000000000000000748120c4, 0x0000000000000000000000000c0931c4, 0x0000000000000000000000000119e963]
theorem table_length : table.length = 60 := by decide +kernel
theorem table_falls : ∀ i, i < 60 → table.getD (i + 1) 0 < table.getD i 0 := by decide +kernel
theorem table_lt : ∀ i, i < 60 → table.getD i 0 < 2 ^ 127 := by decide +kernel
theorem getD_past (i : Nat) (h : 60 ≤ i) : table.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [table_length]; exact h)]; rfl

def qlo : ℕ := 0xfb1beaeec4c9d64028317624b5b4c1a41e89541bc8d90fefef7d876eae049dc3
def lows : List ℕ := run down (down qlo qlo) 60 unit qlo
def highs : List ℕ := run up (up (qlo + 1) (qlo + 1)) 60 unit (qlo + 1)
def head : ℚ := ∑ m ∈ range 30, (-25 / 1296) ^ m / m.factorial
def rest : ℚ := (25 / 1296) ^ 30 * (31 / ((30 : ℕ).factorial * 30))
theorem series : (qlo : ℚ) ≤ unit * (head - rest) ∧ unit * (head + rest) ≤ (qlo + 1 : ℕ) := by decide +kernel
theorem q_near : |Real.exp (-25 / 1296) - head| ≤ rest := by
  have h := Real.exp_bound (x := -25 / 1296) (by rw [abs_le]; constructor <;> norm_num) (n := 30) (by norm_num)
  rw [show |(-25 / 1296 : ℝ)| = 25 / 1296 by rw [abs_of_neg] <;> norm_num] at h
  unfold head rest; push_cast at h ⊢; exact h
theorem q_below : Below qlo (Real.exp (-25 / 1296)) := by
  have a : (qlo : ℝ) ≤ unit * (head - rest) := by exact_mod_cast series.1
  exact a.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 q_near).1]) unit_pos.le)
theorem q_above : Above (qlo + 1) (Real.exp (-25 / 1296)) := by
  have a : (unit : ℝ) * (head + rest) ≤ (qlo + 1 : ℕ) := by exact_mod_cast series.2
  exact ⟨(Real.exp_pos _).le, (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 q_near).2]) unit_pos.le).trans a⟩
theorem r_eq (k : ℕ) : gaussWeight (√25.92) k = Real.exp (-25 / 1296) ^ k ^ 2 := by
  rw [gaussWeight, ← Real.exp_nat_mul, Real.sq_sqrt (by norm_num)]; congr 1; push_cast; ring
theorem lows_below (i : ℕ) (hi : i < 60) : Below (lows.getD i 0) (gaussWeight (√25.92) (i + 1)) := by
  have := run_holds down_below (down_below _ _ _ _ q_below q_below) 60 0 unit qlo (by simp [Below])
    (by simpa using q_below) i hi
  rw [r_eq, lows]; simpa only [Nat.zero_add] using this
theorem highs_above (i : ℕ) (hi : i < 60) : Above (highs.getD i 0) (gaussWeight (√25.92) (i + 1)) := by
  have := run_holds up_above (up_above _ _ _ _ q_above q_above) 60 0 unit (qlo + 1) (by simp [Above])
    (by simpa using q_above) i hi
  rw [r_eq, highs]; simpa only [Nat.zero_add] using this

def zlo : ℕ := unit + 2 * lows.sum
def zhi : ℕ := unit + 2 * highs.sum
theorem fits : ∀ i < 60, gap table i * zhi ≤ 2 ^ 128 * lows.getD i 0 ∧ 2 ^ 128 * highs.getD i 0 < (gap table i + 1) * zlo := by
  decide +kernel
theorem Z_eq : unit * gaussMass (√25.92) 60 = unit + 2 * ∑ i ∈ range 60, unit * gaussWeight (√25.92) (i + 1) := by
  rw [gaussMass, ← mul_sum, range_eq_Ico, sum_Ico_add' (gaussWeight (√25.92)) 0 60 1]
  rw [show Ico (0 + 1) (60 + 1) = Icc 1 60 from rfl]; ring
theorem zlo_below : Below zlo (gaussMass (√25.92) 60) := by
  rw [Below, Z_eq, zlo, sum_getD, show lows.length = 60 from run_length ..]
  push_cast; gcongr with i hi; exact lows_below i (mem_range.1 hi)
theorem zhi_above : unit * gaussMass (√25.92) 60 ≤ zhi := by
  rw [Z_eq, zhi, sum_getD, show highs.length = 60 from run_length ..]
  push_cast; gcongr with i hi; exact (highs_above i (mem_range.1 hi)).2
theorem Z_pos : 0 < gaussMass (√25.92) 60 := by
  unfold gaussMass gaussWeight; positivity

theorem m_eq (i : ℕ) (hi : i < 60) : tableCount (√25.92) 60 16 (i + 1) = gap table i := by
  obtain ⟨a, b⟩ := fits i hi
  have a' : (gap table i : ℝ) * zhi ≤ 2 ^ 128 * lows.getD i 0 := by exact_mod_cast a
  have b' : (2 : ℝ) ^ 128 * highs.getD i 0 < (gap table i + 1) * zlo := by exact_mod_cast b
  have l : (lows.getD i 0 : ℝ) ≤ _ := lows_below i hi
  have h := highs_above i hi
  have zl : (zlo : ℝ) ≤ _ := zlo_below
  have zh := zhi_above
  have z := Z_pos
  have u := unit_pos
  have g : (0 : ℝ) ≤ gap table i := Nat.cast_nonneg _
  rw [tableCount, show (256 : ℝ) ^ 16 = 2 ^ 128 by norm_num,
    Nat.floor_eq_iff (div_nonneg (mul_nonneg (by positivity) h.1) z.le), le_div_iff₀ z, div_lt_iff₀ z]
  generalize gaussWeight (√25.92) (i + 1) = r at l h
  generalize gaussMass (√25.92) 60 = Z at zl zh z
  generalize (gap table i : ℝ) = d at a' b' g
  constructor
  · refine le_of_mul_le_mul_left ?_ u
    calc (unit : ℝ) * (d * Z) = d * (unit * Z) := by ring
      _ ≤ d * zhi := by gcongr
      _ ≤ 2 ^ 128 * (unit * r) := a'.trans (by gcongr)
      _ = _ := by ring
  · refine lt_of_mul_lt_mul_left ?_ u.le
    calc (unit : ℝ) * (2 ^ 128 * r) = 2 ^ 128 * (unit * r) := by ring
      _ ≤ 2 ^ 128 * (highs.getD i 0 : ℝ) := by gcongr; exact h.2
      _ < (d + 1) * (unit * Z) := b'.trans_le (by gcongr)
      _ = _ := by ring
theorem c_from : ∀ n i, i + n = 60 → tableEntry (√25.92) 60 16 (i + 1) = table.getD i 0
  | 0, i, h => by rw [getD_past i (by omega), tableEntry, Icc_eq_empty (by omega), sum_empty]
  | n + 1, i, h => by
    have f := table_falls i (by omega)
    rw [c_step _ _ _ _ (by omega), m_eq i (by omega), c_from n (i + 1) (by omega), gap]; omega
/-- The size of a draw is the count of the list's values above u. -/
theorem size_eq (u : ℕ) :
    #{k ∈ Icc 1 60 | u < tableEntry (√25.92) 60 16 k} = #{i ∈ range 60 | u < table.getD i 0} := by
  refine (card_bij (fun i _ => i + 1) ?_ (fun _ _ _ _ e => by omega) ?_).symm
  · intro i hi
    obtain ⟨a, b⟩ := mem_filter.1 hi
    have := mem_range.1 a
    exact mem_filter.2 ⟨mem_Icc.2 (by omega), c_from (60 - i) i (by omega) ▸ b⟩
  · intro k hk
    obtain ⟨a, b⟩ := mem_filter.1 hk
    have := mem_Icc.1 a
    refine ⟨k - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
    rw [← c_from (60 - (k - 1)) (k - 1) (by omega), Nat.sub_add_cancel this.1]; exact b
end Refine.GraupelKeygen.ErrorTable
