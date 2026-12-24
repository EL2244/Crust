import Graupel.Adaptive.Keygen.Sessions
import Graupel.Adaptive.Keygen.Proof.Made.Faults
import Graupel.Adaptive.Keygen.Proof.Whole.Couples
import Graupel.Adaptive.Keygen.Proof.Whole.Guesses
import Graupel.Adaptive.Keygen.Proof.Whole.Join
import Graupel.Adaptive.Keygen.Proof.Whole.KeyTop
import Graupel.Adaptive.Keygen.Proof.Whole.Runs
/-! # Many key generations on real messages with keys from a KEM, under adaptive corruption: the theorems -/
namespace Graupel.Adaptive.Keygen.Joined
theorem hides : SessionsKeyed.Hides := RoundsKeyed.Sessions.hides
theorem keyed_costs : SessionsKeyed.Costs := RoundsKeyed.Sessions.costs
theorem makes : Entire.Makes := Entire.makes_of Entire.unmade_eq Entire.couples Made.faults Entire.runs Entire.guesses Entire.tallies
theorem costs : Entire.Costs := Entire.costs
theorem unforgeable : Entire.Holds Net.plain := Entire.holds_of makes hides keyed_costs Sessions.unforgeable
theorem from_standard : Entire.FromStandard := Entire.fromStandard_of makes hides keyed_costs Sessions.from_standard
theorem reads : Entire.Reads :=
  fun T N J loads E F c n Q K₀ _ _ κ A qH q qF qK M m' l l' u ε φ ψ x h1 h2 ε0 blind right card same a b kem keys total => by
  have := unforgeable T N J loads E F c n Q K₀ κ A qH q qF qK M m' l l' u ε h1 h2 ε0 blind right
  subst same
  have p : (0 : ℝ) < 1 - qK / 2 ^ 256 := by
    rw [card] at l'
    have : (qK : ℝ) < 2 ^ 256 := by exact_mod_cast l'
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  simp only [Entire.kemTerms, card, Nat.cast_pow, Nat.cast_ofNat, add_div] at this
  have a' := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * n by positivity)
  have b' := mul_le_mul_of_nonneg_left b (sq_nonneg ((N : ℝ) ^ 2 * n))
  have k' := div_le_div_of_nonneg_right kem p.le
  unfold Entire.size
  dsimp only
  linarith
theorem figures : Entire.Figures := Entire.figures Sessions.figures
end Graupel.Adaptive.Keygen.Joined
