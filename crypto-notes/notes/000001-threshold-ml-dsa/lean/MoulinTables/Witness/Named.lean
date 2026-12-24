import MoulinTables.Witness.FalseNumber

/-! # Control: pieces `υ_U` that the adversary names -/
noncomputable section
namespace MoulinTables.Witness
open Common Finset Classical Real
open MoulinCores (Chal)

/-- The face of a kit with 5,200,299 known pieces. The first 1,555,730 are named so that each is rounded up by almost 1, and the others are zero. -/
def namedFace (e : Dial) : Face 5200299 := ⟨fun U => if U.val < 1555730 then (1, -1) else (0, 0), e⟩

theorem sum_first {n k : ℕ} (h : k ≤ n) (a : ℝ) : ∑ U : Fin n, (if U.val < k then a else 0) = k * a := by
  rw [Fin.sum_univ_eq_sum_range (fun U => if U < k then a else 0), ← sum_filter,
    show (range n).filter (· < k) = range k by ext x; simp only [mem_filter, mem_range]; omega, sum_const, card_range, nsmul_eq_mul]
theorem named_error (e : Dial) : (namedFace e).error = 1555730 * (1 - 2 ^ 22 / prime) := by
  have v1 : (1 : Fp).val = 1 := by decide +kernel
  have a : scaled (1, -1) = 1 := by decide +kernel
  have b : scaled (0, 0) = 0 := by decide +kernel
  rw [Face.error, ← Nat.cast_ofNat (n := 1555730), ← sum_first (n := 5200299) (by norm_num)]
  refine sum_congr rfl fun U _ => ?_
  simp only [namedFace]
  split_ifs
  · rw [a, v1]; simp
  · rw [b]; simp
theorem lead_mem : 0.36309 ≤ lead 5200299 ∧ lead 5200299 ≤ 0.3631 := by
  have l := Moment.level_mem .three
  have r : 2280.41 ≤ √(((5200299 : ℕ) : ℝ) + 1) ∧ √(((5200299 : ℕ) : ℝ) + 1) ≤ 2280.42 :=
    ⟨le_sqrt_of_sq_le (by norm_num), sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have a := Int.le_ceil (2 ^ 40 * (Row.three.level / Row.three.circle + 10.9 * √((5200299 : ℕ) + 1) / 2 ^ 22 + 25 * ((5200299 : ℕ) + 2) / prime) : ℝ)
  have b := Int.ceil_lt_add_one (2 ^ 40 * (Row.three.level / Row.three.circle + 10.9 * √((5200299 : ℕ) + 1) / 2 ^ 22 + 25 * ((5200299 : ℕ) + 2) / prime) : ℝ)
  rw [lead]
  generalize ⌈(2 ^ 40 * (Row.three.level / Row.three.circle + 10.9 * √((5200299 : ℕ) + 1) / 2 ^ 22 + 25 * ((5200299 : ℕ) + 2) / prime) : ℝ)⌉ = n at a b ⊢
  generalize √(((5200299 : ℕ) : ℝ) + 1) = x at a b r
  rw [Honest.circle_three] at a b
  norm_num [prime] at a b l ⊢
  constructor <;> linarith [l.1, l.2, r.1, r.2]

/-- **Control.** Let the adversary name the pieces `υ_U` of a kit, among 25 holders with 12 corrupt. One face, fixed before the challenge and the number `D`,
has a known error above the margin. At each true number `D` its verdict passes for sure under each key with a zero shift, and fails with a chance of
`2^-12` or more under each key with a long shift. As in `false_number`, this parts the zero key from keys with long shifts, and not two likely keys. -/
theorem named_pieces (e : Dial) (r : Cover 5200299) {c : Chal} (hc : Fit c) (D : Fp) :
    margin 5200299 / Row.three.circle < |knownError r (namedFace e) c| ∧ ∀ s,
    (shift c s = 0 → passes s r (namedFace e) c D (index 5200299 D) = 1) ∧
    (Long (shift c s) → passes s r (namedFace e) c D (index 5200299 D) ≤ .ofReal (1 - 1 / 2 ^ 12)) := by
  have z : Face.error (⟨0, e⟩ : Face 5200299) = 0 := sum_eq_zero fun U _ => by simp [scaled]
  have split : knownError r (namedFace e) c = knownError r ⟨0, e⟩ c - 1555730 * (1 - 2 ^ 22 / prime) / 2 ^ 22 := by
    rw [← named_error e]; simp only [knownError, z, namedFace]; ring
  have near : |knownError r ⟨0, e⟩ c| ≤ 3e-7 := by
    have a := abs_le.1 (Threshold.abs_dot_le hc (b := 5200300 / 2) (η := fun i => ∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) +
        ((up (r.reply i) : ℝ) - prime * (r.reply i).val / 2 ^ 17)) fun i => by
      have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U (_ : U ∈ univ) => Known.up_error (r.known U i))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact (abs_add_le _ _).trans (by push_cast at this; linarith [Known.up_error (r.reply i)]))
    have b := abs_le.1 (Known.widened_error e)
    simp only [knownError, z]
    generalize (∑ i, c i * (∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) +
      ((up (r.reply i) : ℝ) - prime * (r.reply i).val / 2 ^ 17))) = x at a ⊢
    generalize (widened e : ℝ) - prime * e.val / 2 ^ 22 = y at b ⊢
    rw [show (prime : ℝ) = 506115506930881 by norm_num [prime], abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  obtain ⟨l0, l1⟩ := lead_mem
  have g0 : 128 * ((D.val : ℝ) / prime + lead 5200299) ≤ index 5200299 D := Int.le_ceil _
  have g1 : (index 5200299 D : ℝ) < 128 * ((D.val : ℝ) / prime + lead 5200299) + 1 := Int.ceil_lt_add_one _
  have k : 0.3709149 ≤ 1555730 * (1 - 2 ^ 22 / prime : ℝ) / 2 ^ 22 ∧ 1555730 * (1 - 2 ^ 22 / prime : ℝ) / 2 ^ 22 ≤ 0.370915 := by norm_num [prime]
  have n := abs_le.1 near
  refine ⟨?_, level_left hc (by rw [levelAt, split]; linarith [k.2]) (by rw [levelAt, split]; linarith [k.1])⟩
  have lv : 0 ≤ Row.three.level / Row.three.circle := div_nonneg (by linarith [(Moment.level_mem .three).1]) Known.circle_three.le
  rw [margin, sub_div, mul_div_cancel_left₀ _ Known.circle_three.ne', split]
  exact lt_of_lt_of_le (by linarith [k.1]) (neg_le_abs _)

end MoulinTables.Witness
