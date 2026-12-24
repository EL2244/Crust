import Graupel.Flat.Proof.Outer.Coins
import Graupel.Flat.Proof.Outer.Mu
/-! # Flat Graupel: from the real game to the strict game with random functions -/
namespace Graupel.Flat
open Graupel.Flat.Outside
theorem outer : Outer := fun _ F T N C A _ _ _ => by
  have real := (forge_le F T N C A).trans (real_le F T N C A)
  have swap : (prf F true).chance (fun _ => (toPrf F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C).run A ()) + advPrf F T N C A :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N C A
  have hash := hashes F T N C A
  have coins := coins_le F C T N A
  have last := checked_le F T N C A
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
theorem mus : Mus := fun _ F T N C A _ _ _ qH M h => by
  rw [ideal_eq, ideal_eq]
  exact mus_le F T N C A qH M (fun i => (h i).1) fun i => (h i).2
end Graupel.Flat
