import Complete.Below
/-! Facts on the lower tail of a binomial law. -/
namespace MlDsa.Complete
variable {e : Rat}

theorem mix_le (h0 : 0 ≤ e) (h1 : e ≤ 1) {a b c d : Rat} (h : a ≤ c) (h' : b ≤ d) : (1 - e) * a + e * b ≤ (1 - e) * c + e * d := by
  have x := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - e by grind)
  have y := Rat.mul_le_mul_of_nonneg_left h' h0
  grind
variable (h0 : 0 ≤ e) (h1 : e ≤ 1)
include h0 h1
theorem below_range : ∀ k n, 0 ≤ below e k n ∧ below e k n ≤ 1
  | 0, _ => by simp [below]
  | _ + 1, 0 => by simp [below]
  | k + 1, n + 1 => by
    have a := below_range (k + 1) n
    have b := below_range k n
    have x := mix_le h0 h1 a.1 b.1
    have y := mix_le h0 h1 a.2 b.2
    rw [below]; grind
theorem below_nonneg (k n : Nat) : 0 ≤ below e k n := (below_range h0 h1 k n).1
theorem below_mono : ∀ k n, below e k n ≤ below e (k + 1) n
  | 0, n => by rw [below]; exact below_nonneg h0 h1 _ _
  | _ + 1, 0 => by simp [below]
  | k + 1, n + 1 => by rw [below, below]; exact mix_le h0 h1 (below_mono (k + 1) n) (below_mono k n)
theorem below_succ : ∀ k n, below e k (n + 1) ≤ below e k n
  | 0, _ => by simp [below]
  | k + 1, n => by
    have := mix_le h0 h1 (Rat.le_refl (a := below e (k + 1) n)) (below_mono h0 h1 k n)
    rw [below]; grind
theorem below_anti (k : Nat) {n m : Nat} (h : n ≤ m) : below e k m ≤ below e k n := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans (below_succ h0 h1 _ _) ih
theorem below_add (k n a : Nat) :
    below e (k + 1) (n + a) ≤ (1 - e) ^ a * below e (k + 1) n + (1 - (1 - e) ^ a) * below e k n := by
  induction a with
  | zero => simp [Rat.pow_zero]
  | succ a ih =>
    have := mix_le h0 h1 ih (below_anti h0 h1 k (Nat.le_add_right n a))
    rw [← Nat.add_assoc, below, Rat.pow_succ]; grind
end MlDsa.Complete
