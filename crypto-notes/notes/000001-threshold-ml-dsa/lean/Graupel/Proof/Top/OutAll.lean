import Graupel.Proof.Top.OutCoins
/-! # Graupel: from the real game to the game with fresh coins -/
namespace Graupel
open Graupel.Out
theorem outer (mo : Moment) : Outer mo := fun _ F T N C A _ _ _ => by
  have real := (forge_le F T N mo C A).trans (real_le F T N mo C A)
  have swap : (prf F true).chance (fun _ => (toPrf F T N mo C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N mo C).run A ()) + advPrf F T N C A mo :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N mo C A
  have hash := hashes F T N mo C A
  have coins := coins_le F C T N mo A
  have last := checked_le F T N mo C A
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel
