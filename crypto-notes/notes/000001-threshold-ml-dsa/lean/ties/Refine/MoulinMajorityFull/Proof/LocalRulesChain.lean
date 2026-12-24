import Refine.MoulinMajorityFull.Proof.LocalRulesReplay
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {α : Type}

def begin (X : Tables) (p : Prog Query Query.Ans α) (h : Host) : Upto α × Line := upto X p (Line.start [] (some h))
def resume (X : Tables) (k : Got → Prog Query Query.Ans α) (r : Got) (h : Host) (a : Option (Option Bytes) := none) :
    Upto α × Line := upto X (k r) { Line.start [] (some h) with left := a }

end Refine.MoulinMajorityFull
