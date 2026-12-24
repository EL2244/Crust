import Graupel.Proof.UpJoinSend
noncomputable section
namespace Graupel.Proof.Up.Ground
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top Caps raised)
open Graupel (Streams)
open scoped ENNReal
variable {E : Engine} {S : Setup E}

def drawnAt (S : Setup E) (x : Moment) : List Draws :=
  cells S x (.noise .response (5 * 256)) ++ (cells S x (.noise .lock (lockPlaces #x.set)) ++ cells S x .sd)
end Graupel.Proof.Up.Ground
