import Moulin.Proof.Majority.Roster.FourPlan
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.Committees.Births
open Classical Finset Shared.Games Common MoulinUnaided.Box
open Moulin.Engine.Maj (veils)
open Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Setup}

variable (last : Unit → State G → X Bool)
def all (a : Unit) (z : State G) : X Bool := last a (z.but [])
end MoulinUnaided.Whole.Committees.Births
