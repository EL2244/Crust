import Rime.Proof.Shake.RowsSpec
import Rime.Reasons.Statement.Shake.Identity
/-! # The hedged forger as a quantum program, for the game that shows secrets

The forger sends each call of either function to its game by one call and reads no data at a call. No row in the usual
model is given. -/
open Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
namespace Shown
/-- The hedged forger of key i, with marker above it and strip below it, has a row in the form Solver of
Common.Hops.Statement.Solver, with one call for a call. -/
def Row : Prop := Always fun ρ W₀ VK σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) ld, Bound.Fit C' ld → ∀ use i d,
  Hop.Solver ((Shown.marker (code w) S).comp ((forger (code w) S use i).comp (strip (code w).L VK d))) Sum.isLeft Sum.isLeft
    (fun A => (strip (code w).L VK d).run ((forger (code w) S use i).run ((Shown.marker (code w) S).run A))) (fun _ => ((), (), ()))
    (fun _ => True) 1 (ρ.n * (c + 3) + 3 + 3 * (720 * Rows.labour (marked W₀ lab σ) + ρ.n * c)) False
end Shown
end Rime.Shake.Identity
