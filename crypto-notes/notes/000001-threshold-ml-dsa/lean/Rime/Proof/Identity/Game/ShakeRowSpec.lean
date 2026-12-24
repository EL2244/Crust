import Rime.Proof.Identity.Game.ShakeSpec
import Rime.Proof.Shake.RowsSpec
open Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
def Row : Prop := Always fun ρ W₀ VK σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) ld, Bound.Fit C' ld → ∀ use i d,
  Hop.Solver ((marker (code w) S).comp ((forger (code w) S use i).comp (strip (code w).L VK d))) Sum.isLeft Sum.isLeft
    (fun A => (strip (code w).L VK d).run ((forger (code w) S use i).run ((marker (code w) S).run A))) (fun _ => ((), (), ()))
    (fun _ => True) 1 (ρ.n * (c + 3) + 3 + 3 * (720 * Rows.labour (marked W₀ lab σ) + ρ.n * c)) False
end Rime.Shake.Identity
