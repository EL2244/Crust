import MoulinCores.Proof.Coin.Alias

/-! # The masses of the digits and of the top bit, by rational enclosures of the exponential -/
noncomputable section
namespace MoulinCores.CoinCheck
open Common Finset

/-- Fourteen terms of the series of `exp (-a)`. -/
def taylor (a : ℚ) : ℚ := ∑ m ∈ range 14, (-a) ^ m / (m.factorial : ℚ)
def lo (a : ℚ) : ℚ := (⌊(taylor a - 1 / 2 ^ 110) * 2 ^ 120⌋ : ℚ) / 2 ^ 120
def hi (a : ℚ) : ℚ := (⌈(taylor a + 1 / 2 ^ 110) * 2 ^ 120⌉ : ℚ) / 2 ^ 120

theorem encl {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 40) : (lo a : ℝ) ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ hi a := by
  have h0' : (0 : ℝ) ≤ a := by exact_mod_cast h0
  have h1' : (a : ℝ) ≤ 1 / 40 := by have := (Rat.cast_le (K := ℝ)).2 h1; simpa using this
  have hb := Real.exp_bound (x := -(a : ℝ)) (by rw [abs_neg, abs_of_nonneg h0']; linarith) (n := 14) (by norm_num)
  have hs : |-(a : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) ≤ 1 / 2 ^ 110 := by
    rw [abs_neg, abs_of_nonneg h0']
    calc _ ≤ (1 / 40 : ℝ) ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have ht : ((taylor a : ℚ) : ℝ) = ∑ m ∈ range 14, (-(a : ℝ)) ^ m / m.factorial := by simp [taylor]
  rw [← ht] at hb
  have hb' := abs_le.1 (hb.trans hs)
  constructor
  · have := Int.floor_le ((taylor a - 1 / 2 ^ 110) * 2 ^ 120)
    have h2 : lo a ≤ taylor a - 1 / 2 ^ 110 := by rw [lo, div_le_iff₀ (by positivity)]; exact this
    have h3 := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at h3
    linarith [hb'.1]
  · have := Int.le_ceil ((taylor a + 1 / 2 ^ 110) * 2 ^ 120)
    have h2 : taylor a + 1 / 2 ^ 110 ≤ hi a := by rw [hi, le_div_iff₀ (by positivity)]; exact this
    have h3 := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at h3
    linarith [hb'.2]

/-- The nearest integer, on rationals. -/
def near (x : ℚ) : ℕ := ⌊x + 1 / 2⌋₊
theorem nearest_eq {x : ℝ} {l u : ℚ} (hl : (l : ℝ) ≤ x) (hu : x ≤ u) (h : near l = near u) : nearest x = near l := by
  have c (y : ℚ) : near y = ⌊(y : ℝ) + 1 / 2⌋₊ := by
    rw [near, ← Int.floor_toNat, ← Int.floor_toNat, ← Rat.floor_cast (α := ℝ)]; push_cast; rfl
  refine le_antisymm ?_ ?_
  · rw [h, c]; exact Nat.floor_le_floor (by linarith)
  · rw [c]; exact Nat.floor_le_floor (by linarith)

/-- Bounds on the ideal mass of the value `j` of a digit, from bounds on its ratio. -/
def lower (l h : ℚ) (j : Fin 16) : ℚ := l ^ j.val / ∑ i : Fin 16, h ^ i.val
def upper (l h : ℚ) (j : Fin 16) : ℚ := h ^ j.val / ∑ i : Fin 16, l ^ i.val
/-- The test on one digit, with the relative error `δ`. -/
def DigitOk (l h δ : ℚ) : Prop :=
  0 < l ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ (∀ j, near (2 ^ 51 * lower l h j) = near (2 ^ 51 * upper l h j)) ∧
  ∑ j with j ≠ 0, near (2 ^ 51 * lower l h j) ≤ 2 ^ 51 ∧ ∀ j,
    let m : ℚ := (restAtZero 51 (fun j => near (2 ^ 51 * lower l h j)) j : ℚ) / 2 ^ 51
    (1 - δ) * upper l h j ≤ m ∧ m ≤ (1 + δ) * lower l h j
instance (l h δ : ℚ) : Decidable (DigitOk l h δ) := by unfold DigitOk; infer_instance
/-- The test on the top bit. -/
def TopOk (l h δ : ℚ) : Prop :=
  let m : ℚ := (near (2 ^ 47 * l ^ 16) : ℚ) / 2 ^ 47
  0 < l ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ near (2 ^ 47 * l ^ 16) = near (2 ^ 47 * h ^ 16) ∧ near (2 ^ 47 * l ^ 16) ≤ 2 ^ 47 ∧
  (1 - δ) * h ^ 16 ≤ m ∧ m ≤ (1 + δ) * l ^ 16 ∧ (1 - δ) * (1 - l ^ 16) ≤ 1 - m ∧ 1 - m ≤ (1 + δ) * (1 - h ^ 16)
instance (l h δ : ℚ) : Decidable (TopOk l h δ) := by unfold TopOk; infer_instance

theorem digit {l h δ : ℚ} {ρ : ℝ} (hl : (l : ℝ) ≤ ρ) (hh : ρ ≤ h) (ok : DigitOk l h δ) :
    let w (j : Fin 16) : ℝ := ρ ^ j.val
    let m := restAtZero 51 fun j => nearest (2 ^ 51 * w j / ∑ i, w i)
    ∑ j, m j = 2 ^ 51 ∧ ∀ j, (1 - δ) * (w j / ∑ i, w i) ≤ (m j : ℝ) / 2 ^ 51 ∧ (m j : ℝ) / 2 ^ 51 ≤ (1 + δ) * (w j / ∑ i, w i) := by
  obtain ⟨l0, d0, d1, same, total, rel⟩ := ok
  intro w m
  have l0' : (0 : ℝ) < l := by exact_mod_cast l0
  have d0' : (0 : ℝ) ≤ δ := by exact_mod_cast d0
  have d1' : (δ : ℝ) ≤ 1 := by exact_mod_cast d1
  have r0 : 0 < ρ := l0'.trans_le hl
  have pos (x : ℝ) (hx : 0 < x) : 0 < ∑ i : Fin 16, x ^ i.val := sum_pos (fun _ _ => pow_pos hx _) univ_nonempty
  have low (j) : (lower l h j : ℝ) ≤ w j / ∑ i, w i := by
    simp only [lower, w]; push_cast
    have := pos ρ r0
    gcongr
  have up (j) : w j / ∑ i, w i ≤ (upper l h j : ℝ) := by
    simp only [upper, w]; push_cast
    have := pos l l0'
    have := (l0'.trans_le (hl.trans hh)).le
    gcongr
  have e : (fun j => nearest (2 ^ 51 * w j / ∑ i, w i)) = fun j => near (2 ^ 51 * lower l h j) := funext fun j =>
    nearest_eq (by push_cast; rw [mul_div_assoc]; gcongr; exact low j) (by push_cast; rw [mul_div_assoc]; gcongr; exact up j) (same j)
  simp only [m, e]
  refine ⟨sum_restAtZero 51 _ total, fun j => ?_⟩
  have a := (Rat.cast_le (K := ℝ)).2 (rel j).1
  have b := (Rat.cast_le (K := ℝ)).2 (rel j).2
  push_cast at a b
  exact ⟨(mul_le_mul_of_nonneg_left (up j) (by linarith)).trans a, b.trans (mul_le_mul_of_nonneg_left (low j) (by linarith))⟩

theorem top {l h δ : ℚ} {ρ : ℝ} (hl : (l : ℝ) ≤ ρ) (hh : ρ ≤ h) (ok : TopOk l h δ) :
    let m := restAtZero (n := 1) 47 fun _ => nearest (2 ^ 47 * ρ ^ 16)
    ∑ j, m j = 2 ^ 47 ∧ (1 - δ) * ρ ^ 16 ≤ (m 1 : ℝ) / 2 ^ 47 ∧ (m 1 : ℝ) / 2 ^ 47 ≤ (1 + δ) * ρ ^ 16 ∧
      (1 - δ) * (1 - ρ ^ 16) ≤ (m 0 : ℝ) / 2 ^ 47 ∧ (m 0 : ℝ) / 2 ^ 47 ≤ (1 + δ) * (1 - ρ ^ 16) := by
  obtain ⟨l0, d0, d1, same, total, r1, r2, r3, r4⟩ := ok
  intro m
  have l0' : (0 : ℝ) < l := by exact_mod_cast l0
  have d0' : (0 : ℝ) ≤ δ := by exact_mod_cast d0
  have d1' : (δ : ℝ) ≤ 1 := by exact_mod_cast d1
  have low : (l : ℝ) ^ 16 ≤ ρ ^ 16 := by gcongr
  have up : ρ ^ 16 ≤ (h : ℝ) ^ 16 := by have := (l0'.trans_le hl).le; gcongr
  have e : nearest (2 ^ 47 * ρ ^ 16) = near (2 ^ 47 * l ^ 16) :=
    nearest_eq (by push_cast; gcongr) (by push_cast; gcongr) same
  have s : ∑ j, m j = 2 ^ 47 := sum_restAtZero 47 _ (by rw [e]; simpa [filter_ne', Fin.sum_univ_two] using total)
  have m1 : m 1 = near (2 ^ 47 * l ^ 16) := by simp only [m, e]; rfl
  have m0 : (m 0 : ℝ) / 2 ^ 47 = 1 - (m 1 : ℝ) / 2 ^ 47 := by
    rw [Fin.sum_univ_two] at s
    have : (m 0 : ℝ) + m 1 = 2 ^ 47 := by exact_mod_cast s
    field_simp; linarith
  have a := (Rat.cast_le (K := ℝ)).2 r1
  have b := (Rat.cast_le (K := ℝ)).2 r2
  have c := (Rat.cast_le (K := ℝ)).2 r3
  have d := (Rat.cast_le (K := ℝ)).2 r4
  push_cast at a b c d
  rw [m0, m1]
  refine ⟨s, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `16^i L/2^41`. -/
def rate (k i : ℕ) : ℚ := 16 ^ i * 2 ^ 34 / (9 * k * 8380417 * 2 ^ 41)
/-- The relative errors of the ten digits and of the top bit, in units of `2^-60`. -/
def errors (k : ℕ) : Fin 11 → ℕ :=
  if k = 320 then ![3643, 3645, 4035, 3569, 11940, 10795, 24978, 11585, 4544, 10508, 2005]
  else if k = 384 then ![2275, 3935, 3467, 4031, 15516, 3907, 3946, 11017, 7492, 4271, 11867]
  else ![3642, 3924, 3957, 3653, 11404, 4154, 4091, 7969, 11263, 4555, 9157]
def err (k : ℕ) (i : Fin 11) : ℚ := (errors k i : ℚ) / 2 ^ 60
/-- All tests at one scale. -/
def ScaleOk (k : ℕ) : Prop :=
  (∀ i : Fin 10, 0 ≤ rate k i ∧ rate k i ≤ 1 / 40 ∧ DigitOk (lo (rate k i)) (hi (rate k i)) (err k i.castSucc)) ∧
  TopOk (lo (rate k 9)) (hi (rate k 9)) (err k 10) ∧
  (∏ i : Fin 10, (1 + err k i.castSucc)) * (1 + err k 10) ≤ 1 + 174 / 100 / 2 ^ 44 ∧
  1 - 174 / 100 / 2 ^ 44 ≤ (∏ i : Fin 10, (1 - err k i.castSucc)) * (1 - err k 10)
instance (k : ℕ) : Decidable (ScaleOk k) := by unfold ScaleOk; infer_instance

theorem ok320 : ScaleOk 320 := by decide +kernel
theorem ok384 : ScaleOk 384 := by decide +kernel
theorem ok480 : ScaleOk 480 := by decide +kernel
theorem scaleOk {k : ℕ} (h : Scale k) : ScaleOk k := by
  rcases h with rfl | rfl | rfl
  exacts [ok320, ok384, ok480]

end MoulinCores.CoinCheck
