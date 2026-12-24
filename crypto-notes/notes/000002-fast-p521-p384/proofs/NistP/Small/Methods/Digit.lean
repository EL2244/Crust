import NistP.Small.Ideal
import NistP.SmallBase.Math.WindowSum
/-! # What DIGITS gives for one window -/
namespace NistP.Small
open NistP.SmallBase

theorem digitAt_window (h : Chain) (τ : 1 ≤ h.teeth) {bits u m j w lo : ℕ} (e : ∀ i < h.teeth, w.testBit (lo + i) = u.testBit (h.place bits m j + i)) :
    digitAt 1 lo (lo + h.teeth - 1) w 0 = h.digit bits u m j := by
  have bit (i) (hi : i < h.teeth) : (u / 2 ^ h.place bits m j).testBit i = w.testBit (lo + i) := by rw [Nat.testBit_div_two_pow, e i hi, add_comm]
  have ix : ∀ t a, a + t ≤ h.teeth → Shape.index ⟨1, 0, 0, 0, 0⟩ w 0 (lo + a) t = (near h.teeth).index (u / 2 ^ h.place bits m j) 0 a t := fun t => by
    induction t with
    | zero => exact fun _ _ => rfl
    | succ t ih => intro a l; simp only [Shape.index, add_assoc, ih (a + 1) (by omega), near, one_mul, add_zero, bit a (by omega)]
  have := ix (h.teeth - 1) 0 (by omega)
  simp only [digitAt, Chain.digit, Shape.mark, show (near h.teeth).first 0 = 0 by simp [near, Shape.first], show (near h.teeth).first (0 + 1) = h.teeth by simp [near, Shape.first],
    show lo + h.teeth - 1 = lo + (h.teeth - 1) by omega, Nat.add_sub_cancel_left, Nat.sub_zero, ← this, show (near h.teeth).columns = 1 from rfl, one_mul, add_zero, zero_add, bit (h.teeth - 1) (by omega)]

/-- From the words that begin with the one in which the window begins -/
theorem digitAt_words (h : Chain) (τ : 1 ≤ h.teeth) {bits u m j len : ℕ} (l : h.place bits m j % 64 + h.teeth ≤ len) :
    digitAt 1 (h.place bits m j % 64) (h.place bits m j % 64 + h.teeth - 1) (u / 2 ^ (64 * (h.place bits m j / 64)) % 2 ^ len) 0 = h.digit bits u m j :=
  digitAt_window h τ fun i hi => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and]; congr 1; omega

end NistP.Small
