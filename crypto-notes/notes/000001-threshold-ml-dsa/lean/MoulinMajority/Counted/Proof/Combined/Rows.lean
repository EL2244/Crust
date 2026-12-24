import MoulinMajority.Counted.CombinedNumbers
open MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Numbers
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Combined.Numbers
open MoulinMajority
open MoulinMajority.Counted (Caps priced)
open MoulinMajority.Counted.Cheaters (Prices)

def share (c : ℕ → ℕ) (m d : ℕ) : ℕ := c (8 + d) + 2 ^ 40 * c (16 + d) + (2 ^ m + 1) * c (32 + d) +
  if d = 0 then (2 ^ 40 + 2 ^ m + 1) * ((c 40 + c 42 * 2 ^ 33) * 2 ^ 33) + (2 ^ m + 1) * (c 43 * 2 ^ 40)
  else if d = 4 then (2 ^ 40 + 2 ^ m + 1) * (c 41 * (2 ^ 33 / 1088 + 1)) else 0
def searched (c : ℕ → ℕ) (m : ℕ) : ℕ := (2 ^ m + 1) * (c 44 + c 45 * 2 ^ 33)
variable {G : Setup} {x : Caps} {y : Cheaters.Prices} {m : ℕ}
theorem spent_le (p : Within G x m) (y : Cheaters.Prices) (c : ℕ → ℕ) : spent x y c G ≤ share c m 0 + share c m 1 * y.σ + share c m 2 * y.κ +
    share c m 3 * y.γ + share c m 4 * y.g + share c m 5 * y.ζ + searched c m * y.ψ := by
  obtain ⟨h1, h2, h3⟩ := p
  have a : spent x y c G ≤ priced y.toPrices c 8 + 2 ^ 40 * priced y.toPrices c 16 + (2 ^ m + 1) * priced y.toPrices c 32 +
      (2 ^ 40 + 2 ^ m + 1) * ((c 40 + c 42 * 2 ^ 33) * 2 ^ 33) + (2 ^ m + 1) * (c 43 * 2 ^ 40 + (c 44 + c 45 * 2 ^ 33) * y.ψ) +
      (2 ^ 40 + 2 ^ m + 1) * (c 41 * y.g * (2 ^ 33 / 1088 + 1)) := by unfold spent Cheaters.ownSteps Counted.ownSteps; gcongr
  refine a.trans (le_of_eq ?_)
  simp only [priced, share, searched, if_true, if_false, Nat.reduceEqDiff, Nat.reduceAdd, one_ne_zero, OfNat.ofNat_ne_zero]
  ring
theorem spent_free (p : Within G x m) (y : Cheaters.Prices) (c : ℕ → ℕ) {a b d e f g h : ℕ}
    (l : share c m 0 ≤ 2 ^ m * a ∧ share c m 1 ≤ 2 ^ m * b ∧ share c m 2 ≤ 2 ^ m * d ∧ share c m 3 ≤ 2 ^ m * e ∧
      share c m 4 ≤ 2 ^ m * f ∧ share c m 5 ≤ 2 ^ m * g ∧ searched c m ≤ 2 ^ m * h) :
    spent x y c G ≤ 2 ^ m * (a + b * y.σ + d * y.κ + e * y.γ + f * y.g + g * y.ζ + h * y.ψ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := l
  refine (spent_le p y c).trans ?_
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  gcongr
theorem spent_dear {e : ℕ} (p : Within G x m) (d : Priced e y) (c : ℕ → ℕ) : spent x y c G ≤ share c m 0 + share c m 1 * 2 ^ 20 +
    share c m 2 * (2 ^ e / 2) + share c m 3 * 2 ^ 24 + share c m 4 * 2 ^ e + share c m 5 * 2 ^ 24 + searched c m * 2 ^ 24 := by
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, d6⟩ := d
  refine (spent_le p y c).trans ?_
  gcongr
theorem high (i j : ℕ) (h : 48 ≤ j) : c i j = Forgery.Numbers.c i j + if j % 16 = 0 ∨ j % 16 = 3 then 14 else 0 := if_neg (by omega)
theorem rows : Rows := by
  refine ⟨fun G x y m hm p i hi => spent_free p y _ ?_,
    fun G x y m hm p r hr d => ⟨(spent_dear p d _).trans ?_, fun i hi => (spent_dear p d _).trans ?_⟩, fun x m hm h i hi => ?_,
    by decide +kernel, fun i j ℓ a g p y => ?_⟩
  · clear p; revert i; revert m; decide +kernel
  · clear p d; revert r; revert m; decide +kernel
  · clear p d; revert i; revert r; revert m; decide +kernel
  · have key (c : ℕ → ℕ) : upkeep x c ≤ c 4 + c 5 * (2 ^ m + 1) + 2 ^ m * c 6 := by unfold upkeep room; gcongr
    refine (key _).trans_lt ?_
    clear key h; revert i; revert m; decide +kernel
  · have e (n : ℕ) (h : 48 ≤ n) : c i (n + 16 * j) = Forgery.Numbers.c i (n + 16 * j) + if n % 16 = 0 ∨ n % 16 = 3 then 14 else 0 := by
      rw [high _ _ (by omega), Nat.add_mul_mod_self_left]
    simp (disch := omega) only [steps, units, e, Nat.reduceMod, Nat.reduceEqDiff, true_or, or_true, or_self, if_true, if_false,
      Nat.add_zero]
    exact ⟨by omega, by omega⟩
end MoulinMajority.Counted.Combined.Numbers
