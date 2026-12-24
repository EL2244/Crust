import LowerBounds.Generic.Count.Proof.Guess
import LowerBounds.Generic.Count.Witness.Mark
/-! # The claims on the verifier that counts -/
namespace LowerBounds.Generic.Count.Main
open Finset Common
open scoped BigOperators

theorem sum_bound : SumBound := sumBound
theorem guess_bound : GuessBound := guessBound
theorem reduction_asks : Asks := asks
theorem guess_asks : GuessAsks := fun Γ N Q s₀ B _ hB pk => fun i => asks Γ N Q s₀ B i (hB i) pk
theorem stock : Stock := by
  intro H e L N T s₀ B h
  have pr : ∀ p : Game Prop, (World.plain H e).Pr p = Env.closed.Pr p := fun _ => rfl
  have euf : ∀ F, (World.plain H e).euf65 false L F =
      SigScheme.euf (Q := Empty) (R := fun _ => Unit) ((World.plain H e).mldsa false Stock.key L 55) Env.closed F :=
    fun _ => rfl
  exact (pr _).trans_le ((guessBound ((World.plain H e).mldsa false Stock.key L 55) N T s₀ B h).trans_eq
    (congrArg (((N - #B.corrupt : ℕ) : ℝ) * ·) (euf (guess _ s₀ B h)).symm))
/-- At the standard's own algorithms. -/
theorem standard : Standard := fun X b N T s₀ B h => guessBound (Fips204.Fixed.standardAt X b false) N T s₀ B h
/-- Witnesses: the factor `N - f` is reached by the reduction that guesses, and on a toy scheme one more honest request
breaks the bound for the written reductions. -/
theorem factor_reached : Env.closed.Pr (game mark 1 (1 - #first.corrupt) first) = 1 ∧
    mark.euf Env.closed (guess mark false first first_nonempty) = 1 / 2 := Count.factor_reached
theorem count_needed : Env.closed.Pr (game mark 1 (1 - #echo.corrupt + 1) echo) = 1 ∧
    ∑ i ∈ echo.corruptᶜ, mark.euf Env.closed (toStock mark false echo i) = 0 := Count.count_needed

end LowerBounds.Generic.Count.Main
