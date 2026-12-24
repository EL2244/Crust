import Ml87.Glaze.Joined.Statement.Relation
-- A copy of `Glaze.Joined.Proof.Relation.Ranges` at the constants of ML-DSA-87.
/-! # Ranges by weighted bits -/
noncomputable section
namespace Glaze.Game.Joined.Relation
open Finset

theorem weight_eq (R : ℤ) (i : ℕ) : bitWeight R i = (R / 2 ^ i + 1) / 2 := by
  rw [bitWeight, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by positivity)]
theorem half_eq (R : ℤ) (i : ℕ) : R / 2 ^ (i + 1) = R / 2 ^ i / 2 := by
  rw [pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
theorem sum_mem {R : ℤ} (h : 0 ≤ R) {b : ℕ → ℤ} (n : ℕ) (hb : ∀ i < n, b i = 0 ∨ b i = 1) :
    0 ≤ ∑ i ∈ range n, bitWeight R i * b i ∧ ∑ i ∈ range n, bitWeight R i * b i ≤ R - R / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun i hi => hb i (by omega)
    have p : 0 ≤ R / 2 ^ n := Int.ediv_nonneg h (by positivity)
    rw [sum_range_succ, weight_eq, half_eq]
    generalize R / 2 ^ n = q at *
    rcases hb n (by omega) with e | e <;> rw [e] <;> omega
theorem remains_mem {R x : ℤ} (a : 0 ≤ x) (b : x ≤ R) (n : ℕ) : (0 ≤ remains R x n ∧ remains R x n ≤ R / 2 ^ n) ∧
    x = remains R x n + ∑ i ∈ range n, bitWeight R i * (bitOf R x i).toNat := by
  induction n with
  | zero => simp [remains, a, b]
  | succ n ih =>
    have := weight_eq R n
    rw [sum_range_succ, remains, half_eq, show bitOf R x n = decide (0 < bitWeight R n ∧ bitWeight R n ≤ remains R x n) from rfl]
    generalize R / 2 ^ n = q at *
    split_ifs with h
    · rw [decide_eq_true h, Bool.toNat_true]; omega
    · rw [decide_eq_false h, Bool.toNat_false]; omega
theorem sum_bits {n : ℕ} {R x : ℤ} (h : R < 2 ^ n) (a : 0 ≤ x) (b : x ≤ R) : x = ∑ i ∈ range n, bitWeight R i * (bitOf R x i).toNat := by
  have := remains_mem a b n
  rw [Int.ediv_eq_zero_of_lt (a.trans b) h] at this
  omega
theorem ranges : Ranges := fun n R x h h' => by
  refine ⟨⟨?_, fun a => ⟨_, sum_bits h' a.1 a.2⟩⟩, sum_bits h', fun i hi => ?_⟩
  · rintro ⟨β, rfl⟩
    simpa only [Int.ediv_eq_zero_of_lt h h', sub_zero] using sum_mem h (b := fun i => (β i).toNat) n fun i _ => by cases β i <;> simp
  · rw [weight_eq, Int.ediv_eq_zero_of_lt h (h'.trans_le (pow_le_pow_right₀ one_le_two hi))]; rfl

/-! ## The same on residues -/
/-- The weighted sum of `n` entries from `first` on. -/
def weigh (β : ℕ → Score) (first n : ℕ) (R : ℤ) : Score := ∑ i ∈ range n, bitWeight R i * β (first + i)
theorem weigh_mem {β : ℕ → Score} (first n : ℕ) {R : ℤ} (h : 0 ≤ R) (hb : ∀ i < n, β (first + i) = 0 ∨ β (first + i) = 1) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ R ∧ weigh β first n R = x := by
  have := sum_mem h (b := fun i => if β (first + i) = 0 then 0 else 1) n fun i _ => by split_ifs <;> simp
  have p : 0 ≤ R / 2 ^ n := Int.ediv_nonneg h (by positivity)
  refine ⟨_, this.1, by omega, ?_⟩
  rw [weigh, Int.cast_sum]
  exact sum_congr rfl fun i hi => by rcases hb i (mem_range.1 hi) with e | e <;> simp [e]
theorem weigh_bits {β : ℕ → Score} {first n : ℕ} {R x : ℤ} (h : R < 2 ^ n) (a : 0 ≤ x) (b : x ≤ R)
    (hb : ∀ i < n, β (first + i) = (bitOf R x i).toNat) : weigh β first n R = x := by
  rw [weigh, sum_congr rfl fun i hi => by rw [hb i (mem_range.1 hi)]]
  conv_rhs => rw [sum_bits h a b]
  push_cast; rfl

end Glaze.Game.Joined.Relation
