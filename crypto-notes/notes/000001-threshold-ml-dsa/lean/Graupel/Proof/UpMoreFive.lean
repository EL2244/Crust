import Graupel.Proof.SignBase
import Graupel.Statement.Reductions.Ciphertexts
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Common (Game)
open Graupel.Proof.Sign (Engine Top Caps Output Yields forgesOf)
open scoped ENNReal
variable {E : Engine}

theorem top_countable : ∀ z : Sign.Top, Countable (z.Ans E)
  | .inl (.inl z) => inferInstanceAs (Countable z.Ans)
  | .inl (.inr (.tau _)) => inferInstanceAs (Countable Dig)
  | .inl (.inr (.name ..)) => inferInstanceAs (Countable Seed)
  | .inl (.inr (.gen _)) => inferInstanceAs (Countable Streams)
  | .inr (.a _) => inferInstanceAs (Countable Mat)
  | .inr (.main _) => inferInstanceAs (Countable E.main.R)
  | .inr (.sub _) => inferInstanceAs (Countable E.sub.R)

end Graupel.Proof.Up.Sums
