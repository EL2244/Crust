import MoulinHelped.Proof.Game.Run.GaussMoulinHelped
import MoulinHelped.Proof.Game.Run.Table
namespace MoulinHelped.Run
open Finset Real Shared.Games

theorem drawGa_eq (s : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : drawGa s d i = drawGaWith gaTab s d i := drawGa_with gaTab c_eq s d i
end MoulinHelped.Run
