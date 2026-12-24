import Graupel.Statement.Circuit.LastStage
noncomputable section
namespace Graupel.Proof.Noise.Splits
open Classical Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel (RQ)
open Graupel.RingOk (X)
open Graupel (junk)

def Applicable : Prop := ∀ G n c, ∃ c', Applies G n 6 c c'

end Graupel.Proof.Noise.Splits
