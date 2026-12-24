import ShortLived.Proof.Packed
/-! # Numbers whose lanes of 24 bits are worked on side by side -/
namespace RimeTwin
open Finset Fips204.Pack
open Fips204 (joined_digit joined_lt)
variable {n : ℕ} {f g : ℕ → ℕ}

/-- Each of the first n values fits a lane. -/
def Fits (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ j < n, f j < 2 ^ 24
theorem Fits.bit (h : Fits n f) (z : ℕ) : (joined 24 f n).testBit z = (decide (z / 24 < n) && (f (z / 24)).testBit (z % 24)) := by
  by_cases c : z / 24 < n
  · rw [← joined_digit h c, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true c, decide_eq_true (Nat.mod_lt _ (by decide)),
      Bool.true_and, Bool.true_and, Nat.mod_add_div]
  · rw [decide_eq_false c, Bool.false_and]
    exact Nat.testBit_lt_two_pow ((joined_lt n h).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
theorem lanes_add : joined 24 f n + joined 24 g n = joined 24 (fun j => f j + g j) n := by
  simp only [joined, add_mul, sum_add_distrib]
theorem lanes_mul (c : ℕ) : c * joined 24 f n = joined 24 (fun j => c * f j) n := by simp only [joined, mul_sum, mul_assoc]
theorem lanes_sub (h : ∀ j < n, g j ≤ f j) : joined 24 f n - joined 24 g n = joined 24 (fun j => f j - g j) n :=
  Nat.sub_eq_of_eq_add (by rw [lanes_add]; exact joined_congr fun j hj => (Nat.sub_add_cancel (h j hj)).symm)
theorem lanes_and (hf : Fits n f) (hg : Fits n g) : joined 24 f n &&& joined 24 g n = joined 24 (fun j => f j &&& g j) n :=
  Nat.eq_of_testBit_eq fun z => by
    rw [Nat.testBit_and, hf.bit, hg.bit, Fits.bit fun j hj => Nat.and_le_left.trans_lt (hf j hj), Nat.testBit_and]
    cases decide (z / 24 < n) <;> rfl
theorem lanes_xor (hf : Fits n f) (hg : Fits n g) : joined 24 f n ^^^ joined 24 g n = joined 24 (fun j => f j ^^^ g j) n :=
  Nat.eq_of_testBit_eq fun z => by
    rw [Nat.testBit_xor, hf.bit, hg.bit, Fits.bit fun j hj => Nat.xor_lt_two_pow (hf j hj) (hg j hj), Nat.testBit_xor]
    cases decide (z / 24 < n) <;> rfl
theorem lanes_bit (hf : Fits n f) {t : ℕ} (ht : t < 24) :
    joined 24 f n >>> t &&& joined 24 (fun _ => 1) n = joined 24 (fun j => f j >>> t &&& 1) n :=
  Nat.eq_of_testBit_eq fun z => by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hf.bit, Fits.bit (f := fun _ => 1) fun _ _ => Nat.one_lt_two_pow (by decide),
      Fits.bit fun j _ => Nat.and_le_right.trans_lt (by decide), Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases c : z % 24 = 0
    · rw [show (t + z) / 24 = z / 24 by omega, show (t + z) % 24 = t + z % 24 by omega]
      cases decide (z / 24 < n) <;> rfl
    · rw [show Nat.testBit 1 (z % 24) = false from Nat.testBit_one_eq_true_iff_self_eq_zero.not.2 c |> Bool.eq_false_iff.2]
      simp
/-- The product of two numbers holds the sums over pairs of lanes. -/
theorem lanes_prod {m : ℕ} : joined 24 f n * joined 24 g m =
    joined 24 (fun P => ∑ k ∈ range n, if k ≤ P ∧ P - k < m then f k * g (P - k) else 0) (n + m) := by
  rw [joined, joined, joined, sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := range (n + m))]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i + k) (fun P _ => P - k) (fun i hi => ?_) (fun P hP => ?_) (fun i _ => by omega)
    (fun P hP => ?_) fun i _ => ?_
  · have := mem_range.1 hi; simp only [mem_filter, mem_range]; omega
  · simp only [mem_filter, mem_range] at hP ⊢; omega
  · simp only [mem_filter, mem_range] at hP; omega
  · rw [Nat.add_sub_cancel, mul_add, pow_add]; ring
theorem lanes_sum {ι : Type} (s : Finset ι) (F : ι → ℕ → ℕ) : ∑ i ∈ s, joined 24 (F i) n = joined 24 (fun j => ∑ i ∈ s, F i j) n := by
  simp only [joined, sum_mul]; exact sum_comm
/-- Rows of 1,024 lanes, one after the other. -/
theorem lanes_rows (F : ℕ → ℕ → ℕ) (a : ℕ) :
    joined 24576 (fun i => joined 24 (F i) 1024) a = joined 24 (fun l => F (l / 1024) (l % 1024)) (1024 * a) := by
  induction a with
  | zero => simp [joined]
  | succ a ih =>
    rw [joined_succ, ih, Nat.mul_succ, joined_add, mul_comm (joined 24 (F a) 1024), show 24 * (1024 * a) = 24576 * a by omega]
    rw [joined_congr (v := fun j => F ((1024 * a + j) / 1024) ((1024 * a + j) % 1024)) (w := F a) fun j hj => by
      rw [show (1024 * a + j) / 1024 = a by omega, show (1024 * a + j) % 1024 = j by omega]]
end RimeTwin
