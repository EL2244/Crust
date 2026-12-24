import Model.SK.Top
import Model.SK.Good
import Model.SK.NoHit
import Model.SB.Prob
import Model.SK.Guards
namespace E2E.RO
open Skel E2E E2E.Fig
variable {K : Kem1}

def Final (K : Kem1) (simR : SimR K) (simS : SimS K) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  Forges K simR H N κ a ∧ Calls K simR simS H ∧ KemCalls K
theorem given {simR : SimR K} {simS : SimS K} (h : Hops2 K simR simS) {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) :
    Final K simR simS H N κ a := ⟨forges h hH T, calls h.ref h.refS H, kemCalls K⟩

end E2E.RO
