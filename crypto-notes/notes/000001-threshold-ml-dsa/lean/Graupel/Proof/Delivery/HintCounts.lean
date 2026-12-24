import Graupel.Proof.Delivery.HintCountsMass
/-! # Graupel: the counts behind the bound on the hint

The laws of the sums of 1,535 and 1,536 scores are computed up to 333,000 by repeated squaring, and the three claims are
read off their digits. -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset
open scoped BigOperators

/-- A bound on 2 ^ 128 times the chance that a first sum is at most x and a second sum at most the first, by k bands of
width 500 below x. S and P add up the digits of the two laws. -/
def bands (S P : ℕ → ℕ) (ε ε' : ℕ) : ℕ → ℕ → ℕ
  | 0, x => (S (x + 1) + ε) * (P (x + 1) + ε')
  | k + 1, x => (S (x + 1) - S (x - 500 + 1) + ε) * (P (x + 1) + ε') + bands S P ε ε' k (x - 500)
theorem bands_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {g : Ω → ℕ} {L n n' N N' ε ε' : ℕ} (h : Holds up L n N ε)
    (h' : Holds g L n' N' ε') (k x : ℕ) (hx : x < L) :
    2 ^ 128 * ∑ j ∈ range (x + 1), mass up n j * cdf g n' j ≤ bands (total N) (total N') ε ε' k x := by
  have part {y x : ℕ} (hx : x < L) {A : ℕ} (hA : 2 ^ 64 * ∑ j ∈ Ico y (x + 1), mass up n j ≤ A) :
      2 ^ 128 * ∑ j ∈ Ico y (x + 1), mass up n j * cdf g n' j ≤ A * (total N' (x + 1) + ε' : ℕ) := by
    have top : ∑ j ∈ Ico y (x + 1), mass up n j * cdf g n' j ≤ (∑ j ∈ Ico y (x + 1), mass up n j) * cdf g n' x := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cdf_mono g n' (by have := mem_Ico.1 hj; omega))
        (mass_nonneg up n j)
    have pos : 0 ≤ cdf g n' x := by rw [cdf_eq]; exact sum_nonneg fun j _ => mass_nonneg g n' j
    refine le_trans ?_ (mul_le_mul hA (h'.cdf_le hx) (by positivity) (Nat.cast_nonneg _))
    linarith
  induction k generalizing x with
  | zero =>
    rw [bands, Nat.cast_mul, range_eq_Ico]
    exact part hx (by rw [← range_eq_Ico, ← cdf_eq]; exact h.cdf_le hx)
  | succ k ih =>
    have hy : x - 500 + 1 ≤ x + 1 := by omega
    rw [bands, Nat.cast_add, Nat.cast_mul, ← sum_range_add_sum_Ico _ hy, mul_add, add_comm]
    exact add_le_add (part hx (by rw [Nat.cast_add]; exact (h.total hx hy).2.2)) (ih _ (by omega))

def upOne : ℕ := ∑ p : Fin 1024, 2 ^ 54 * (2 ^ 129) ^ up p
def parOne : ℕ := ∑ j : Fin 512, 2 ^ 55 * (2 ^ 129) ^ par j
def upBits : List Bool := false :: List.replicate 9 true
def parBits : List Bool := true :: List.replicate 9 false
/-- The laws of 1,535 and 1,536 values of up, and of 1,536 values of par. -/
def upLess : ℕ := run 333001 upOne upBits upOne
def upAll : ℕ := times 333001 upLess upOne
def parAll : ℕ := run 333001 parOne parBits parOne
theorem holds_upOne : Holds up 333001 1 upOne 0 := holds_one (by decide +kernel) (by simp)
theorem holds_upLess : Holds up 333001 1535 upLess (slack 333001 upBits 0) := by
  have h := holds_upOne.run upBits holds_upOne
  rw [show count upBits 1 = 1535 by decide] at h
  unfold upLess
  exact h
theorem holds_upAll : Holds up 333001 1536 upAll (slack 333001 upBits 0 + 0 + 333001) := by
  have h := holds_upLess.times holds_upOne
  unfold upAll
  exact h
theorem holds_parAll : Holds par 333001 1536 parAll (slack 333001 parBits 0) := by
  have one : Holds par 333001 1 parOne 0 := holds_one (by decide +kernel) (by simp)
  have h := one.run parBits one
  rw [show count parBits 1 = 1536 by decide] at h
  unfold parAll
  exact h

theorem numbers : 698 * 2 ^ 64 ≤ 8192 * 10 ^ 4 * total upAll (level + 1) ∧
    bands (total upAll) (total parAll) (slack 333001 upBits 0 + 0 + 333001) (slack 333001 parBits 0) 40 level * 10 ^ 13 ≤
      828 * 2 ^ 128 ∧
    ∀ d < 123, (total upLess (level - ((122 - d) ^ 2 + 3) / 4 + 1) + slack 333001 upBits 0) * 10 ^ 12 ≤
      table.getD d 0 * 2 ^ 64 := by
  decide +kernel

theorem mass_level : Mass := by
  have h := holds_upAll.le_cdf (x := level) (by decide)
  have n : ((698 * 2 ^ 64 : ℕ) : ℝ) ≤ (8192 * 10 ^ 4 * total upAll (level + 1) : ℕ) := Nat.cast_le.2 numbers.1
  rw [Mass]
  generalize total upAll (level + 1) = a at h n
  push_cast at n
  linarith
theorem both_level : Both := by
  have h := bands_le holds_upAll holds_parAll 40 level (by decide)
  have n := (Nat.cast_le (α := ℝ)).2 numbers.2.1
  have e : both level = ∑ j ∈ range (level + 1), mass up 1536 j * cdf par 1536 j := expect_le_mul up 1536 level _
  rw [Both, e]
  generalize bands _ _ _ _ 40 level = a at h n
  push_cast at n
  linarith
theorem envelope : Envelope := fun d hd => by
  have h := holds_upLess.cdf_le (x := level - ((122 - d) ^ 2 + 3) / 4) (lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  have n := (Nat.cast_le (α := ℝ)).2 (numbers.2.2 d (by omega))
  rw [slope]
  generalize total upLess _ + _ = a at h n
  generalize table.getD d 0 = t at n
  push_cast at n
  linarith
end Graupel.Luck.Hint
