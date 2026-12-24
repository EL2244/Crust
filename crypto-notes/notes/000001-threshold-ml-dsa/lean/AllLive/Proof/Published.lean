import AllLive.Statement.Published
import AllLive.Proof.Sessions.Cheap
import Common.Ladder.Pruned
/-! # The step to the published form of SelfTargetMSIS -/
namespace AllLive.Proof
open Common

theorem published : Published := fun G S A q M hc hN =>
  (Ladder.pruned (fun a t => (Inner.toTarget G.C G.qs S).run ((outer G).run A) (a, t)) _
    fun a t => ((cheap G S A q M hc hN).1 (a, t)).2).1
end AllLive.Proof
