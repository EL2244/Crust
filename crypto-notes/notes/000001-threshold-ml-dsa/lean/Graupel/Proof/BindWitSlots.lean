import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range
open Common (unif)
open scoped ENNReal

def mkQ : RingOk →+* RQ := Ideal.Quotient.mk _

end Graupel.Proof.Bind
