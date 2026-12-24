import MoulinMajority.Counted.ForgeryNumbers
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Forgery.Numbers
open MoulinMajority
open MoulinMajority.Counted (Caps Prices room priced)

def share (c : ℕ → ℕ) (m d : ℕ) : ℕ := c (8 + d) + 2 ^ 40 * c (16 + d) + (2 ^ m + 1) * c (32 + d) + (2 ^ 40 + 2 ^ m + 1) *
  if d = 0 then (c 40 + c 42 * 2 ^ 30) * 2 ^ 30 else if d = 4 then c 41 * (2 ^ 30 / 1088 + 1) else 0
variable {G : Setup} {x : Caps} {y : Prices} {m : ℕ}
theorem spent_le (p : Within G x m) (y : Prices) (c : ℕ → ℕ) : spent x y c G ≤
    share c m 0 + share c m 1 * y.σ + share c m 2 * y.κ + share c m 3 * y.γ + share c m 4 * y.g + share c m 5 * y.ζ := by
  obtain ⟨h1, h2, h3⟩ := p
  have a : spent x y c G ≤ priced y c 8 + 2 ^ 40 * priced y c 16 + (2 ^ m + 1) * priced y c 32 + (2 ^ 40 + 2 ^ m + 1) *
      ((c 40 + c 42 * 2 ^ 30) * 2 ^ 30) + (2 ^ 40 + 2 ^ m + 1) * (c 41 * y.g * (2 ^ 30 / 1088 + 1)) := by unfold spent ownSteps; gcongr
  refine a.trans (le_of_eq ?_)
  simp only [priced, share, if_true, if_false, Nat.reduceEqDiff, Nat.reduceAdd, one_ne_zero, OfNat.ofNat_ne_zero]
  ring
theorem spent_free (p : Within G x m) (y : Prices) (c : ℕ → ℕ) {a b d e f g : ℕ}
    (h : share c m 0 ≤ 2 ^ m * a ∧ share c m 1 ≤ 2 ^ m * b ∧ share c m 2 ≤ 2 ^ m * d ∧ share c m 3 ≤ 2 ^ m * e ∧
      share c m 4 ≤ 2 ^ m * f ∧ share c m 5 ≤ 2 ^ m * g) :
    spent x y c G ≤ 2 ^ m * (a + b * y.σ + d * y.κ + e * y.γ + f * y.g + g * y.ζ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine (spent_le p y c).trans ?_
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  gcongr
theorem spent_dear {e : ℕ} (p : Within G x m) (d : Priced e y) (c : ℕ → ℕ) : spent x y c G ≤ share c m 0 + share c m 1 * 2 ^ 20 +
    share c m 2 * (2 ^ e / 2) + share c m 3 * 2 ^ 24 + share c m 4 * 2 ^ e + share c m 5 * 2 ^ 24 := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine (spent_le p y c).trans ?_
  gcongr
theorem units_split (c : ℕ → ℕ) (a g j ℓ p : ℕ) : units c a g j ℓ p = units c a 0 j ℓ p + (units c a 1 j ℓ p - units c a 0 j ℓ p) * g := by
  have e (g : ℕ) : units c a g j ℓ p = units c a 0 j ℓ p + ((if 2 < j ∧ 9 < p then 2 else 1) *
      (c (57 + 16 * j) + c (58 + 16 * j) * ((ℓ + c (59 + 16 * j)) / 1088)) + c (62 + 16 * j) * (p - 1)) * g := by
    simp only [units]; ring
  rw [e 1, e g, Nat.mul_one, Nat.add_sub_cancel_left]
theorem call_of {c : ℕ → ℕ} {a a' j ℓ p u u' n : ℕ} (h : units c a 0 j ℓ p = u ∧ units c a 1 j ℓ p - u = n ∧
    units c a' 0 j ℓ p = u' ∧ units c a' 1 j ℓ p - u' = n) (g : ℕ) :
    units c a g j ℓ p = u + n * g ∧ units c a' g j ℓ p = u' + n * g := by
  obtain ⟨rfl, h1, rfl, h2⟩ := h
  exact ⟨by rw [units_split, h1], by rw [units_split, h2]⟩
theorem rows : Rows := by
  refine ⟨fun G x y m hm p i hi => spent_free p y _ ?_,
    fun G x y m hm p r hr d => ⟨(spent_dear p d _).trans ?_, fun i hi => (spent_dear p d _).trans ?_⟩, fun x m hm h i hi => ?_,
    by decide +kernel, ?_, ?_, ?_⟩
  · clear p; revert i; revert m; decide +kernel
  · clear p d; revert r; revert m; decide +kernel
  · clear p d; revert i; revert r; revert m; decide +kernel
  · have key (c : ℕ → ℕ) : upkeep x c ≤ c 4 + c 5 * (2 ^ m + 1) + 2 ^ m * c 6 := by unfold upkeep room; gcongr
    refine (key _).trans_lt ?_
    clear key h; revert i; revert m; decide +kernel
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact call_of (by decide +kernel)
end MoulinMajority.Counted.Forgery.Numbers
