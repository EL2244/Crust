import Model.SK.Top
import Model.SK.Good
import Model.SK.NoHit
import Model.SB.Prob
import Model.SK.Guards
namespace E2E.RO
open Skel E2E E2E.Fig
variable {K : Kem1}

def Final (K : Kem1) (simR : SimR K) (simS : SimS K) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  (∀ m : Prem, Both2 K simR simS m.holds (fun _ => True) H N κ a) ∧ Both2 K simR simS (fun _ _ => True) NoHit H N κ a ∧
    Calls K simR simS H ∧ KemCalls K
theorem given {simR : SimR K} {simS : SimS K} (hD : StmtDraw K) (hB : StmtBox K) (hR : StmtRef K simR) (hS : StmtRefS K simS)
    {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) : Final K simR simS H N κ a :=
  have h : Hops2 K simR simS := ⟨hD, hB, hopGood K, hopRL K, hR, hS⟩
  ⟨fun m => both2 h (fun cd U cap c named _ A _ => m.gives h cd U cap c named A) hH T,
   both2 h (fun cd U cap c named _ A o fin => nohit_borne cd U cap c.np c.nk c.cm named A fin o) hH T, calls hR hS H, kemCalls K⟩

end E2E.RO
